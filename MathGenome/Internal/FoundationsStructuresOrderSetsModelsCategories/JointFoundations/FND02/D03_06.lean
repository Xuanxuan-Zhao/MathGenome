import Mathlib.ModelTheory.Ultraproducts
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.D03_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallGround
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MADensity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAIteration
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.FragmentTransfer
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAContinuum
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MAForcing
universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Iterations JointFoundations.FND02.Core.ForcingSyntax
open JointFoundations.FND02.Core.MACodes JointFoundations.FND02.Core.MAIteration
open Specs.JointFoundations.FND02

namespace JointFoundations.FND02.D03_06

private def uniformCodes (C : Atomic.Codes) (N : Names.Codes) :=
  ∃ s : L.Sentence, ∀ {A : Type w} [Nonempty A] (E : A → A → Prop),
    (Core.satisfies E s default ↔ laws E N ∧ ∀ a b, ∃ z, kuratowski E a b z) ∧
    (modelsZF E → laws E N ∧ evaluations E N ∧
      (∀ U, Core.transSet E U → ∀ [Nonempty (Elem E U)],
        Core.satisfies (inner E U) s default → absolute E N U) ∧
      ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R)

private theorem assembleUniform
    (ma : MAForcing.ground_type.{w}) (cont : MAContinuum.forced_type.{w}) :
    ∃ ψ, MAForcing.expresses.{w} ψ ∧
    ∃ C N, uniformCodes.{w} C N ∧
    ∀ {A : Type w} [Nonempty A] (E : A → A → Prop), modelsZF E →
      satisfies E choiceAx default → satisfies E GCH default →
      ∃ o l k, Ground E C N o l k ∧
      ∃ φ, MAIteration.correct.{w} φ ∧
      ∃ f r z v X L Q S T F, Construction E C N φ o l k f r z v X L Q S T F ∧
      ∃ P R B t c, stage E F k P R B ∧ isPreorder E P R ∧ ccc E P R ∧
        greatest E P R t ∧ check E N t l c ∧
        forces E C P R Set.univ Empty.elim (parse MAContinuum.continuum) Fin.elim0 t ∧
        forces E C P R Set.univ ![c] (parse ψ) Fin.elim0 t := by
  obtain ⟨ψ,hψ,hm⟩ := ma
  obtain ⟨φ,hφ,make⟩ := JointFoundations.FND02.MAIteration.construction.{w}
  obtain ⟨C,_,_,hc⟩ := atomicForcing.{w}
  obtain ⟨N,s,hn⟩ := names.{w}
  refine ⟨ψ,hψ,C,N,?_,?_⟩
  · refine ⟨s,?_⟩
    intro A _ E
    refine ⟨(hn E).1,?_⟩
    intro H
    obtain ⟨l,ev,abs⟩ := (hn E).2 H
    refine ⟨l,ev,abs,?_⟩
    intro P R pre
    obtain ⟨m,_,e⟩ := (hc E H P R).2.2 pre
    exact ⟨(hc E H P R).2.1,m,e⟩
  intro A _ E H ac gch
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨_,l,k,hl,hk,_⟩ := firstUncountables E H ac o ho
  have gr : Ground E C N o l k := by
    refine ⟨H,ac,gch,ho,hl,hk,?_,((hn E).2 H).1⟩
    intro P R pre
    obtain ⟨m,_,e⟩ := (hc E H P R).2.2 pre
    exact ⟨(hc E H P R).2.1,m,e⟩
  obtain ⟨f,r,z,v,X,L,Q,S,T,F,d,cc⟩ := make E C N o l k gr
  obtain ⟨ord,inp,sys,fac,_⟩ := d.system
  obtain ⟨P,R,B,st⟩ := sys.full k (.inr rfl)
  have res := JointFoundations.FND02.Iterations.verification E H ac C gr.valid false k Q S T F ord inp sys fac
  obtain ⟨t,c,gt,rt,ck,mt⟩ := hm E C N o l k gr φ hφ f r z v X L Q S T F d P R B st
  obtain ⟨s,_,rs,ct⟩ := cont E C N o l k gr φ hφ f r z v X L Q S T F d P R B st
  have eq := (existsRestriction E H T k).unique rs rt
  subst s
  exact ⟨o,l,k,gr,φ,hφ,f,r,z,v,X,L,Q,S,T,F,d,P,R,B,t,c,st,
    (res.pre k P R B st).1,cc k P R B st,gt,ck,ct,mt⟩

theorem top_conditional
    (ma : MAForcing.ground_type.{w}) (cont : MAContinuum.forced_type.{w}) :
    Specs.JointFoundations.FND02.D03_06.top_type.{w} := by
  obtain ⟨ψ,hψ,C,N,codes,make⟩ := assembleUniform ma cont
  obtain ⟨_,h⟩ := codes
  exact ⟨ψ,hψ,N,fun E H => ((h E).2 H).1,fun E H ac gch => ⟨C,make E H ac gch⟩⟩

open Codes Codes.Grid Core.Truth
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private voidEq nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

section
variable {A : Type w} [Nonempty A] {E : A → A → Prop}

private theorem omegaReal {α : Type} (v : α → A) (i : α) :
    Core.satisfies E (omegaSet i) v ↔ Omega.leastInductive E (v i) :=
  Core.Absolute.omegaReal v i

private theorem initialReal {α : Type} (v : α → A) (i : α) :
    Core.satisfies E (initialOrdinal i) v ↔ isInitial E (v i) :=
  (sizeRealize E v i i).2.2.1

private def powerData (E : A → A → Prop) (o c : A) :=
  ∃ d, (∃ b, (∃ z, Omega.voidSet E z ∧ Omega.nextSet E z b) ∧ Omega.nextSet E b d) ∧
    isInitial E d ∧ isInitial E o ∧
    ∃ s, (∀ f, E f s ↔ graphOn E f o ∧
      ∀ x, E x o → ∃ y, E y d ∧ graphValue E f x y) ∧ isCardOf E s c

private theorem powerReal {α : Type} (v : α → A) (i j : α) :
    Core.satisfies E (twoPower i j) v ↔ powerData E (v i) (v j) := by
  have graph {β : Type} (s : β → A) (x y : β) :
      Core.satisfies E (functionGraph x y) s ↔ graphOn E (s x) (s y) :=
    (graphFormulas E s x y x).2.2.1
  have card {β : Type} (s : β → A) (x y : β) :
      Core.satisfies E (cardinalOf x y) s ↔ isCardOf E (s x) (s y) :=
    (sizeRealize E s x y).2.1
  simp only [Core.twoPower,Core.numeral,Core.cardinalPow,Core.functionSet,Core.ball,Core.bex,sat_ex,sat_inf,
    sat_empty,Compiler.sat_succ,initialReal,sat_all,sat_iff,memClause,graph,sat_imp,
    sat_eval,card,Option.elim,powerData,and_assoc]

private theorem omegaUnique (H : modelsZF E) {a b : A}
    (ha : Omega.leastInductive E a) (hb : Omega.leastInductive E b) : a = b :=
  extSet H fun x => ⟨ha.2 b hb.1 x,hb.2 a ha.1 x⟩

private theorem powerUnique (H : modelsZF E) {o c k : A}
    (h : powerData E o c) (g : powerData E o k) : c = k := by
  obtain ⟨d,⟨b,⟨z,hz,hb⟩,hd⟩,_,_,s,hs,hc⟩ := h
  obtain ⟨d',⟨b',⟨z',hz',hb'⟩,hd'⟩,_,_,s',hs',hk⟩ := g
  cases voidEq H hz hz'
  cases nextEq H hb hb'
  cases nextEq H hd hd'
  cases extSet H (fun f => (hs f).trans (hs' f).symm)
  exact (cardinalComparison E H s s c k hc hk).2.mp
    (cantorBernstein E H s s (inclusionInjection H fun _ h => h)
      (inclusionInjection H fun _ h => h))

private theorem consequences (H : modelsZF E) {a b : A} (ha : Omega.leastInductive E a)
    (hb : isSuccessorCardinal E a b) (ma : MAAt E b)
    (hc : Core.satisfies E MAContinuum.continuum Empty.elim) :
    MA E ∧ ¬ Core.satisfies E CH Empty.elim := by
  have one {α : Type} (v : α → A) (i : α) :
      Core.satisfies E (omegaOne i) v ↔ ∃ o, Omega.leastInductive E o ∧
        isSuccessorCardinal E o (v i) := (successorRealize E v i i).2.1
  have two {α : Type} (v : α → A) (i : α) :
      Core.satisfies E (omegaTwo i) v ↔ ∃ l, (∃ o, Omega.leastInductive E o ∧
        isSuccessorCardinal E o l) ∧ isSuccessorCardinal E l (v i) :=
    (successorRealize E v i i).2.2
  simp only [MAContinuum.continuum,sat_ex,sat_inf,omegaReal,two,powerReal,Option.elim] at hc
  obtain ⟨o,ho,c,⟨l,⟨w,hw,hl⟩,sc⟩,pw⟩ := hc
  cases omegaUnique H ha ho
  cases omegaUnique H ha hw
  cases successorUnique H hb hl
  constructor
  · refine ⟨a,c,(omegaReal ..).mpr ha,(powerReal ..).mpr pw,?_⟩
    intro k hk ik
    have init : isInitial E k := (initialReal ..).mp ik
    have sub : setIncl E k b := by
      rcases (ordinalComparison E H k b init.1 hb.2.1.1).1 with h|h|h
      · exact hb.2.1.1.1 _ h
      · exact fun _ hx => h ▸ hx
      · exact (sc.2.2.2 k hk ⟨init,h⟩).elim
    refine ⟨ik,?_⟩
    rintro P R t pos cc F denseF ⟨f,g,r,i⟩
    exact ma.2 P R t pos cc F denseF ⟨f,g,fun x y h => sub y (r x y h),i⟩
  simp only [Core.CH,sat_ex,sat_inf,omegaReal,one,powerReal,Option.elim]
  rintro ⟨o,ho,l,⟨w,hw,hl⟩,pl⟩
  cases omegaUnique H ha ho
  cases omegaUnique H ha hw
  cases successorUnique H hb hl
  exact (ordinalComparison E H b c hb.2.1.1 sc.2.1.1).2.1 sc.2.2.1 |>.1 (powerUnique H pl pw)
end

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

private theorem preorderZF {M W : ZFSet.{u}} [Nonempty ↥M] [Nonempty ↥W]
    {N : Names.Codes} (law : laws (M := ZFSet.{u}) Vmem N)
    (tr : transSet Vmem M) (H : modelsZF (inner Vmem M))
    {P R t : ↥M} (pre : isPreorder (inner Vmem M) P R)
    (gt : greatest (inner Vmem M) P R t)
    {G : ZFSet.{u}} (gen : isGeneric Vmem M P.val R.val G)
    (ext : TwoStep.extension N M P G W) : modelsZF (inner Vmem W) := by
  let E := inner Vmem M
  obtain ⟨Q,S,f,j,top,_⟩ := JointFoundations.FND02.Reduction.quotientOrder E H P R t pre gt
  obtain ⟨a,ha⟩ := (j.fn.1.1 t).mp gt.1
  have pos := (JointFoundations.FND02.ExternalGround.groundPoset M tr Q S a).mp (top a ha)
  obtain ⟨c,d,transport⟩ := JointFoundations.FND02.Reduction.transport.{u+1}
  obtain ⟨m,inv⟩ := transport E H P R Q S f pre j
  obtain ⟨_,D,ld,h⟩ := JointFoundations.FND02.Reduction.actual.{u}
  obtain ⟨_,_,_,_,transfer⟩ := h CH
  obtain ⟨K,gk,_,_,_,same,_⟩ := transfer M tr H P R t Q S f pre gt j c d m inv G gen
  have ds := Preservation.changeExt law ld ext
  have dk : Preservation.Ext D M Q.val K W := fun z => (ds z).trans (same z)
  obtain ⟨U,lu,full,_⟩ := extensionTheorem.{u}
  exact ((full M tr H).2 Q S a.val K pos gk W (Preservation.changeExt ld lu dk)).1

theorem actual_conditional (ma : MAForcing.actual_type.{u})
    (cont : MAContinuum.actual_type.{u}) : Specs.JointFoundations.FND02.D03_06.actual_type.{u} := by
  intro N law M _ tr E C o l k gr φ hφ f r z v X L Q S T F d P R B st G gen
  obtain ⟨W,e,a,b,ea,eb,ha,hb,hma⟩ :=
    ma N law M tr C o l k gr φ hφ f r z v X L Q S T F d P R B st G gen
  obtain ⟨U,g,hc⟩ :=
    cont N law M tr C o l k gr φ hφ f r z v X L Q S T F d P R B st G gen
  have eq : W = U := ZFSet.ext fun y => (e y).trans (g y).symm
  subst U
  have : Nonempty ↥W := ⟨a⟩
  obtain ⟨ord,inp,sys,fac,_⟩ := d.system
  have res := JointFoundations.FND02.Iterations.verification E gr.zf gr.ac C gr.valid false k Q S T F ord inp sys fac
  obtain ⟨pre,t,gt,_⟩ := res.pre k P R B st
  have H := preorderZF law tr gr.zf pre gt gen e
  exact ⟨W,e,hc,a,b,ea,eb,ha,hb,hma,consequences H ha hb hma hc⟩

private def maSentence (ψ : Form (Fin 1)) : L.Sentence :=
  exist (omegaSet none ⊓ exist (twoPower (some none) none ⊓
    ball none ((initialOrdinal none).imp
      (FirstOrder.Language.Formula.relabel (fun _ => none) ψ))))

private theorem maSentenceReal {ψ : Form (Fin 1)} (hψ : MAForcing.expresses.{w} ψ)
    {A : Type w} [Nonempty A] (E : A → A → Prop) :
    Core.satisfies E (maSentence ψ) default ↔ MA E := by
  have one {α : Type} (v : α → A) (i : α) :
      Core.satisfies E (FirstOrder.Language.Formula.relabel (fun _ => i) ψ) v ↔
      MAAt E (v i) := by
    let _ := Core.interpret E
    refine FirstOrder.Language.Formula.realize_relabel.trans ?_
    have e : v ∘ (fun _ : Fin 1 => i) = ![v i] := by
      funext j
      exact Fin.cases rfl (fun k => Fin.elim0 k) j
    rw [e]
    exact hψ E _
  simp only [maSentence,Core.MA,Core.ball,sat_ex,sat_inf,sat_all,sat_imp,memClause,one,
    omegaReal,powerReal,initialReal,Option.elim]
  constructor
  · rintro ⟨o,h,c,p,m⟩
    exact ⟨o,c,h,p,m⟩
  · rintro ⟨o,c,h,p,m⟩
    exact ⟨o,h,c,p,m⟩

private theorem conDown {S T : L.Theory} (h : S ⊆ T) (c : Core.Con T) : Core.Con S :=
  (con_iff_satisfiable S).mpr (((con_iff_satisfiable T).mp c).mono h)

private theorem conGround (c : Core.Con ZFC) : Core.Con (insert GCH ZFC) := by
  obtain ⟨_,_,h⟩ := conConstructible
  exact conDown (Set.subset_insert ..) (h (conDown (Set.subset_insert ..) c))

private theorem fromFragments {ψ : Form (Fin 1)} (hψ : MAForcing.expresses.{0} ψ)
    (produce : ∀ Φ : Finset L.Sentence,
      (Φ : L.Theory) ⊆ insert (maSentence ψ) (insert CH.not ZFC) →
      Core.entails (insert GCH ZFC) (Core.fragmentSentence Φ)) :
    Specs.JointFoundations.FND02.D03_06.consistency_type :=
  ⟨maSentence ψ, fun E => maSentenceReal hψ E,
    fun c => fragmentTransfer _ _ (conGround c) produce⟩


section
open Filter FirstOrder.Language Core.Hull

private def smallFormula : Form (Option Empty) :=
  exist (omegaSet none ⊓ (injectionF (some none) none ⊓
    (Core.transitiveSet (some none) ⊓ exist (Core.mem none (some (some none))))))

private theorem smallReal {A : Type} [Nonempty A] (E : A → A → Prop) (U : A) :
    Core.satisfies E smallFormula (fun i => i.elim U default) ↔
    ∃ o, Omega.leastInductive E o ∧ injectsInto E U o ∧
      Omega.transSet E U ∧ ∃ x, E x U := by
  simp only [smallFormula,sat_ex,sat_inf,omegaReal,injectionSpec,Core.transitiveSet,
    Core.ball,Core.subset,sat_all,sat_imp,memClause,Option.elim]
  rfl

/-- Each coordinate reflects only a finite list in the given ambient
structure. In the ultrapower the resulting single internal set satisfies
every standard sentence on the list of requirements. -/
private theorem reflectUltrapower {A : Type} [Nonempty A] (E : A → A → Prop)
    (H : ∀ σ ∈ ZFC, Core.satisfies E σ default)
    (T : L.Theory) (hT : ∀ σ ∈ T, Core.satisfies E σ default) :
    ∃ (B : Type) (ne : Nonempty B) (J : B → B → Prop), letI := ne
      (∀ σ : L.Sentence, Core.satisfies J σ default ↔ Core.satisfies E σ default) ∧
      ∃ o U, Omega.leastInductive J o ∧ injectsInto J U o ∧ Omega.transSet J U ∧
        ∃ h : Nonempty (Elem J U), letI := h
          ∀ σ ∈ T, Core.satisfies (inner J U) σ default := by
  classical
  let I := Finset T
  have coord (i : I) : ∃ a, Core.satisfies E smallFormula (fun j => j.elim a default) ∧
      ∀ σ : T, σ ∈ i → Core.inside E {x | E x a} σ.val default := by
    obtain ⟨o,a,ho,ne,tr,small,real⟩ := smallGround E H (i.toList.map Subtype.val) (by
      intro σ p
      obtain ⟨τ,_,rfl⟩ := List.mem_map.mp p
      exact .inr (hT _ τ.property))
    have ex : ∃ x, E x a := by
      by_contra h
      exact ne fun x hx => h ⟨x,hx⟩
    exact ⟨a,(smallReal E a).mpr ⟨o,ho,small,tr,ex⟩,fun σ h =>
      real σ.val (List.mem_map.mpr ⟨σ,Finset.mem_toList.mpr h,rfl⟩)⟩
  choose a ha ht using coord
  let D := Ultrafilter.of (atTop : Filter I)
  let M : I → Type := fun _ => A
  let _ := Core.interpret E
  let B := (D : Filter I).Product M
  have neB : Nonempty B := inferInstance
  obtain ⟨J,hJ⟩ := Core.Absolute.asMembership (inferInstance : L.Structure B)
  let U : B := (a : (D : Filter I).Product M)
  have transfer (p : Form (Option Empty)) :
      Core.satisfies J p (fun j => j.elim U default) ↔
      ∀ᶠ i in D, Core.satisfies E p (fun j => j.elim (a i) default) := by
    unfold Core.satisfies
    rw [← hJ]
    have k := Ultraproduct.realize_formula_cast (M := M) (u := D) p
      (fun j => j.elim a Empty.elim)
    refine Iff.trans ?_ (k.trans ?_)
    · apply iff_of_eq
      congr 1
      funext j
      cases j with
      | none => rfl
      | some z => exact z.elim
    · apply Filter.eventually_congr
      exact Eventually.of_forall fun i => by
        apply iff_of_eq
        congr 1
        funext j
        cases j with
        | none => rfl
        | some z => exact z.elim
  obtain ⟨o,ho,sm,tr,x,hx⟩ := (smallReal J U).mp ((transfer smallFormula).mpr
    (Eventually.of_forall ha))
  refine ⟨B,neB,J,?_,o,U,ho,sm,tr,⟨⟨x,hx⟩⟩,?_⟩
  · intro σ
    unfold Core.satisfies
    rw [← hJ]
    refine (Ultraproduct.sentence_realize (M := M) (u := D) σ).trans ?_
    change (∀ᶠ _ : I in D, Core.satisfies E σ default) ↔ Core.satisfies E σ default
    exact eventually_const
  intro σ hσ
  have guard {X : Type} [Nonempty X] (R : X → X → Prop) (b : X) :
      Core.inside R {x | R x b} σ default ↔
      Core.satisfies R (Core.translate (Core.mem none (some none)) some σ)
        (fun i => i.elim b default) := by
    have h := setInterpretation R b σ default
    rw [show Subtype.val ∘ (default : Empty → {x | R x b}) = (default : Empty → X)
      from Subsingleton.elim _ _] at h
    exact h
  apply (guard J U).mpr
  apply (transfer _).mpr
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  exact eventually_atTop.2 ⟨{⟨σ,hσ⟩},fun i hi =>
    (guard E (a i)).mp (ht i ⟨σ,hσ⟩ (hi (Finset.mem_singleton_self _)))⟩

end

/-- MAAt already asserts initiality. It suffices to locate its parameter above ω. -/
private def aboveOmega (ψ : Form (Fin 1)) : L.Sentence :=
  exist (exist (omegaSet none ⊓ Core.mem none (some none)) ⊓ FirstOrder.Language.Formula.relabel (fun _ => none) ψ)

private theorem aboveOmegaReal {ψ : Form (Fin 1)} (hψ : MAForcing.expresses.{0} ψ)
    {A : Type} [Nonempty A] (E : A → A → Prop) :
    Core.satisfies E (aboveOmega ψ) default ↔
    ∃ b, (∃ a, Omega.leastInductive E a ∧ E a b) ∧ MAAt E b := by
  rw [aboveOmega, sat_ex]
  apply exists_congr
  intro b
  rw [sat_inf]
  refine and_congr ?_ ?_
  · simp only [sat_ex,sat_inf,omegaReal,memClause,Option.elim]
  let _ := Core.interpret E
  refine FirstOrder.Language.Formula.realize_relabel.trans ?_
  change Core.satisfies E ψ (fun _ => b) ↔ _
  have eq : (fun _ : Fin 1 => b) = ![b] := by
    funext i
    exact Fin.cases rfl (fun k => Fin.elim0 k) i
  rw [eq]
  exact hψ E b

private def rawTheory (ψ : Form (Fin 1)) : L.Theory :=
  insert (aboveOmega ψ) (insert MAContinuum.continuum ZFC)

set_option maxHeartbeats 800000 in
private theorem rawEntails {ψ : Form (Fin 1)} (hψ : MAForcing.expresses.{0} ψ)
    (σ : L.Sentence) (hs : σ ∈ insert (maSentence ψ) (insert CH.not ZFC)) :
    Core.entails (rawTheory ψ) σ := by
  apply FirstOrder.Language.Theory.models_sentence_iff.mpr
  intro A
  obtain ⟨E,he⟩ := Core.Absolute.asMembership A.struc
  have h (τ : L.Sentence) (p : τ ∈ rawTheory ψ) : Core.satisfies E τ default := by
    unfold Core.satisfies
    rw [← he]
    exact entailsAt (M := A) _ _ default (FirstOrder.Language.Theory.models_sentence_of_mem p)
  have H : modelsZF E := fun τ p => h τ (.inr (.inr (.inr p)))
  obtain ⟨b,⟨a,ha,hb⟩,m⟩ := (aboveOmegaReal hψ E).mp (h _ (.inl rfl))
  have hc := h MAContinuum.continuum (.inr (.inl rfl))
  have ev : (default : Empty → A) = Empty.elim := Subsingleton.elim _ _
  rw [ev] at hc
  obtain ⟨_,l,_,hl,_⟩ := firstUncountables E H (h _ (.inr (.inr (.inl rfl)))) a ha
  have ib : isInitial E b := (initialReal ..).mp m.1
  have sub : setIncl E l b := by
    rcases (ordinalComparison E H l b hl.2.1.1 ib.1).1 with u|u|u
    · exact ib.1.1 _ u
    · exact fun _ hx => u ▸ hx
    · exact (hl.2.2.2 b u ⟨ib,hb⟩).elim
  have ml : MAAt E l := by
    refine ⟨(initialReal ..).mpr hl.2.1,?_⟩
    rintro P R t pos cc F den ⟨f,g,r,i⟩
    exact m.2 P R t pos cc F den ⟨f,g,fun x y p => sub y (r x y p),i⟩
  obtain ⟨ma,nch⟩ := consequences H ha hl ml hc
  rw [he]
  change Core.satisfies E σ default
  rcases hs with rfl | rfl | hz
  · exact (maSentenceReal hψ E).mpr ma
  · rw [ev, sat_not]
    exact nch
  · exact h _ (.inr (.inr hz))

/-- Extract a finite support for the cardinal argument *before* reflecting.
This avoids invoking full ZF in a reflected generic extension. -/
private theorem finiteExtension {ψ : Form (Fin 1)} (hψ : MAForcing.expresses.{0} ψ)
    (Φ : Finset L.Sentence) (hΦ : (Φ : L.Theory) ⊆ insert (maSentence ψ) (insert CH.not ZFC)) :
    ∃ Δ : Finset L.Sentence, (Δ : L.Theory) ⊆ ZFC ∧
    ∀ {A : Type} [Nonempty A] (E : A → A → Prop),
      (∀ σ ∈ Δ, Core.satisfies E σ default) →
      Core.satisfies E MAContinuum.continuum default →
      ∀ a b, Omega.leastInductive E a → E a b → MAAt E b →
      ∀ σ ∈ Φ, Core.satisfies E σ default := by
  classical
  obtain ⟨S,hs,h⟩ := finite_consequences (rawTheory ψ) Φ.toList
    (fun σ p => rawEntails hψ σ (hΦ (Finset.mem_toList.mp p)))
  refine ⟨S.filter (· ∈ ZFC),fun _ p => (Finset.mem_filter.mp p).2,?_⟩
  intro A _ E hz hc a b ha hb hm σ hσ
  let _ := Core.interpret E
  have model : FirstOrder.Language.Theory.Model A (S : L.Theory) := by
    constructor
    intro τ p
    rcases hs p with rfl | rfl | q
    · exact (aboveOmegaReal hψ E).mpr ⟨b,⟨a,ha,hb⟩,hm⟩
    · exact hc
    · exact hz _ (Finset.mem_filter.mpr ⟨p,q⟩)
  exact entailsAt (M := A) _ _ default (h σ (Finset.mem_toList.mpr hσ))

open CoverProof NameProof
open DecisionProof
open private posF posReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private chainF chainReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
open private useOne oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

section
open Arithmetic Core.ClassRec Core.Reduction
open private uniform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_02
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private inductionOn checkFacts unfoldName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

variable {A : Type w} [Nonempty A] {E : A → A → Prop} {P R Q S f : A}

/-- A choice of representatives sends an antichain of classes to an
antichain of conditions. The section and its range belong to the ground. -/
theorem quotientCcc (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    (j : Core.Reduction.Projection E P R Q S f) (cc : ccc E P R) : ccc E Q S := by
  intro B ant
  obtain ⟨g,fn,sec⟩ := uniform H ac B P (fun b p => graphValue E f p b)
    (Core.eval (some (some (0 : Fin 1))) none (some none)) (fun _ => f)
    (fun b p => realEval ..) (by
      intro b hb
      obtain ⟨p,hp⟩ := (j.onto b).mp (ant.1 b hb)
      exact ⟨p,(j.fn.1.1 p).mpr ⟨b,hp⟩,hp⟩)
  obtain ⟨D,hd,_⟩ := existsRange E H g
  have sub : Omega.incl E D P := by
    intro p hp
    obtain ⟨b,h⟩ := (hd p).mp hp
    exact (sec b p h).1
  have ad : antichain E P R D := by
    refine ⟨sub,?_⟩
    rintro p q hp hq ne ⟨r,hr,rp,rq⟩
    obtain ⟨a,ha⟩ := (hd p).mp hp
    obtain ⟨b,hb⟩ := (hd q).mp hq
    obtain ⟨c,hc⟩ := (j.fn.1.1 r).mp hr
    have ma := (fn.1.1 a).mpr ⟨p,ha⟩
    apply ant.2 a b ma ((fn.1.1 b).mpr ⟨q,hb⟩) (by
      rintro rfl
      exact ne ((fn.1.2 _ ma).unique ha hb))
    exact ⟨c,(j.onto c).mpr ⟨r,hc⟩,(j.order hc (sec _ _ ha).2).mp rp,
      (j.order hc (sec _ _ hb).2).mp rq⟩
  obtain ⟨o,ho,h⟩ := cc D ad
  refine ⟨o,ho,injectionTrans H (b := D) ⟨g,fn,fun b p l => (hd p).mpr ⟨b,l⟩,?_⟩ h⟩
  intro a b p ha hb
  exact (j.fn.1.2 p (sec _ _ ha).1).unique (sec _ _ ha).2 (sec _ _ hb).2

/-- Translating a check name through the projection replaces the label
at every node by the image of the old top. -/
theorem projectCheck (H : modelsZF E) {N : Names.Codes} (law : laws E N)
    {c : Core.ClassRec.Rel 1} (j : Core.Reduction.Projection E P R Q S f)
    (push : translates E P Q (graphValue E f) (trName E c f))
    {t a : A} (fa : graphValue E f t a) (x : A) :
    ∀ y z, check E N t x y → check E N a x z → trName E c f y z := by
  have ht := (j.fn.1.1 t).mpr ⟨a,fa⟩
  refine inductionOn H (fun x => ∀ y z, check E N t x y → check E N a x z → trName E c f y z)
    (univ (univ ((useOne N.checkF (some (some (some (0 : Fin 3)))) (some (some none))
      (some none)).imp ((useOne N.checkF (some (some (some 1))) (some (some none)) none).imp
        (useOne c (some (some (some 2))) (some none) none))))) ![t,a,f] ?_ ?_ x
  · intro b
    let _ := Core.interpret E
    simp only [point,Core.satisfies,univClause,FirstOrder.Language.Formula.realize_imp,
      oneReal,Option.elim]
    rfl
  intro b ih y z hy hz
  obtain ⟨v,hv,_⟩ := push.1 y
  have ny := (law.1 P y).mp (checkFacts H law P t P ht ht b y hy).1
  obtain ⟨nv,m⟩ := push.2 y v ny hv
  suffices v = z by exact this ▸ hv
  apply extSet H
  intro i
  constructor
  · intro hi
    obtain ⟨u,_,q,_,ku⟩ := (unfoldName H Q v).mp nv i hi
    obtain ⟨s,p,⟨d,hd,kd⟩,su,pq⟩ := (m u q).mp ⟨i,hi,ku⟩
    obtain ⟨w,hw,r,hr,kr⟩ := ((law.2.2.1 t).2 b y hy d).mp hd
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ kd kr).mp rfl
    obtain ⟨l,hl,_⟩ := (law.2.2.1 a).1 w
    have eq := (push.1 s).unique su (ih w (.inl hw) s l hr hl)
    have ea := (j.fn.1.2 _ ht).unique pq fa
    exact ((law.2.2.1 a).2 b z hz i).mpr ⟨w,hw,l,hl,eq ▸ ea ▸ ku⟩
  · intro hi
    obtain ⟨w,hw,l,hl,kl⟩ := ((law.2.2.1 a).2 b z hz i).mp hi
    obtain ⟨s,hs,_⟩ := (law.2.2.1 t).1 w
    obtain ⟨d,kd,_⟩ := pairExists E H s t
    have hd := ((law.2.2.1 t).2 b y hy d).mpr ⟨w,hw,s,hs,kd⟩
    obtain ⟨e,he,ke⟩ := (m l a).mpr ⟨s,t,⟨d,hd,kd⟩,ih w (.inl hw) s l hs hl,fa⟩
    exact (pairExists E H l a).unique ke kl ▸ he
end

private def joint {A : Type} [Nonempty A] (E : A → A → Prop)
    (C : Atomic.Codes) (N : Names.Codes) (ψ : Form (Fin 1)) :=
  ∃ P R t l c, isForcing E P R t ∧ ccc E P R ∧
    (∃ a, Omega.leastInductive E a ∧ isSuccessorCardinal E a l) ∧
    check E N t l c ∧
    forces E C P R Set.univ Empty.elim (parse MAContinuum.continuum) Fin.elim0 t ∧
    forces E C P R Set.univ ![c] (parse ψ) Fin.elim0 t

open private checkFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
private theorem jointPoset {A : Type} [Nonempty A] {E : A → A → Prop}
    {C : Atomic.Codes} {N : Names.Codes} {ψ : Form (Fin 1)}
    {o l k : A} (gr : Ground E C N o l k) {P R t c : A}
    (pre : isPreorder E P R) (cc : ccc E P R) (gt : greatest E P R t)
    (ck : check E N t l c)
    (ct : forces E C P R Set.univ Empty.elim (parse MAContinuum.continuum) Fin.elim0 t)
    (mt : forces E C P R Set.univ ![c] (parse ψ) Fin.elim0 t) :
    joint E C N ψ := by
  obtain ⟨Q,S,f,j,top,_⟩ := JointFoundations.FND02.Reduction.quotientOrder E gr.zf P R t pre gt
  obtain ⟨a,fa⟩ := (j.fn.1.1 t).mp gt.1
  obtain ⟨b,cb,_⟩ := (gr.names.2.2.1 a).1 l
  obtain ⟨d,_,transport⟩ := JointFoundations.FND02.Reduction.transport.{0}
  obtain ⟨m,h⟩ := transport E gr.zf P R Q S f pre j
  have inv := @h C (gr.valid P R pre).1 (gr.valid Q S j.pos.1).1
  refine ⟨Q,S,a,l,b,top a fa,quotientCcc gr.zf gr.ac j cc,⟨o,gr.omega,gr.first⟩,cb,
    (inv MAContinuum.continuum Empty.elim Empty.elim (fun i => i.elim) t a fa).mp ct,
    (inv ψ ![c] ![b] ?_ t a fa).mp mt⟩
  intro i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact ⟨(gr.names.1 P c).mp (checkFacts gr.zf gr.names P t P gt.1 gt.1 l c ck).1,
    projectCheck gr.zf gr.names j m.1 fa l c b ck cb⟩

private theorem forceCode {α β : Type} (C : Atomic.Codes) (σ : Form α)
    (P R t : β) (v : α → β) :
    ∃ f : Form β, ∀ {A : Type} [Nonempty A] (E : A → A → Prop) (s : β → A),
      Core.satisfies E f s ↔ forces E C (s P) (s R) Set.univ (s ∘ v)
        (parse σ) Fin.elim0 (s t) := by
  obtain ⟨f,h⟩ := forcingFormula.{0} C (parse σ) P R t (Core.eq none none) v Fin.elim0
  refine ⟨f,?_⟩
  intro A _ E s
  have e : {x | Core.satisfies E (Core.eq none none) (fun i => i.elim x s)} = Set.univ :=
    Set.eq_univ_of_forall fun _ => rfl
  rw [h E s, e, show s ∘ (Fin.elim0 : Fin 0 → β) = Fin.elim0 from Subsingleton.elim _ _]

/-- One sentence, including both forcing predicates, so that reflection
cannot select two unrelated partial orders or different top conditions. -/
private theorem jointCode (C : Atomic.Codes) (N : Names.Codes) (ψ : Form (Fin 1)) :
    ∃ σ : L.Sentence, ∀ {A : Type} [Nonempty A] (E : A → A → Prop),
      Core.satisfies E σ default ↔ joint E C N ψ := by
  let β := Option (Option (Option (Option (Option Empty))))
  let P : β := some (some (some (some none)))
  let R : β := some (some (some none))
  let t : β := some (some none)
  let l : β := some none
  let c : β := none
  obtain ⟨f,hf⟩ := forceCode C MAContinuum.continuum P R t Empty.elim
  obtain ⟨g,hg⟩ := forceCode C ψ P R t (fun _ => c)
  refine ⟨exist (exist (exist (exist (exist (posF P R t ⊓ (chainF P R ⊓
    (omegaOne l ⊓ (useOne N.checkF t l c ⊓ (f ⊓ g))))))))),?_⟩
  intro A _ E
  unfold joint
  simp only [sat_ex]
  iterate 5
    apply exists_congr
    intro
  simp only [sat_inf]
  refine and_congr (posReal ..) (and_congr (chainReal ..)
    (and_congr ((successorRealize E _ l l).2.1)
      (and_congr (oneReal ..) (and_congr ?_ ?_))))
  · refine (hf E _).trans ?_
    apply iff_of_eq
    congr 1
    exact Subsingleton.elim _ _
  · refine (hg E _).trans ?_
    apply iff_of_eq
    congr 1
    funext i
    exact Fin.cases rfl (fun k => Fin.elim0 k) i


section
open FirstOrder.Language
open private relationOf dcReal realPair from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02

open private cut indBy realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private eqReal memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {A : Type w} [Nonempty A] {E : A → A → Prop}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₆" x:max => some (some (some (some (some (some x)))))

private def denseFormula {α : Type} (P R D : α) :=
  Core.subset D P ⊓ ball P (bex (some D) (Core.eval (some (some R)) v0 v1))

private theorem denseMeaning {α : Type} (P R D : α) (v : α → A) :
    @Formula.Realize L A (Core.interpret E) α (denseFormula P R D) v ↔
      dense E (v P) (v R) (v D) := by
  let _ := Core.interpret E
  simp only [denseFormula,Core.subset,Core.ball,Core.bex,Formula.realize_inf,univClause,
    existClause,Formula.realize_imp,memReal,realEval,Option.elim]
  rfl

private def stepRelation (E : A → A → Prop) (P R f x y : A) :=
  ∃ i p j q, kuratowski E i p x ∧ kuratowski E j q y ∧
    Omega.nextSet E i j ∧ E q P ∧ stronger E R q p ∧
    ∀ D, graphValue E f D i → dense E P R D → E q D

private theorem stepGraph (H : modelsZF E) (P R f X : A) :
    ∃ T, (∀ z, E z T → ∃ x, E x X ∧ ∃ y, E y X ∧ kuratowski E x y z) ∧
      ∀ x y, graphValue E T x y ↔ E x X ∧ E y X ∧ stepRelation E P R f x y := by
  let d : Form (Option (Option (Fin 3))) := exist (exist (exist (exist
    (Core.pair v3 v2 v5 ⊓ (Core.pair v1 v0 v4 ⊓ (Core.successor v3 v1 ⊓
      (Core.mem v0 (↑₆ 0) ⊓ (Core.eval (↑₆ 1) v0 v2 ⊓
        univ ((Core.eval (some (↑₆ 2)) v0 v4).imp
          ((denseFormula (some (↑₆ 0)) (some (↑₆ 1)) v0).imp (Core.mem v1 v0)))))))))))
  apply relationOf H X X _ d ![P,R,f]
  intro x y
  let _ := Core.interpret E
  simp only [instanceRel,Core.satisfies,d,existClause,univClause,Formula.realize_inf,
    Formula.realize_imp,realPair,Core.successor,Formula.realize_iff,Formula.realize_sup,eqReal,realEval,memReal,denseMeaning,Option.elim]
  rfl

private def node (E : A → A → Prop) (g i p : A) :=
  ∃ x, graphValue E g i x ∧ kuratowski E i p x

private def nodeFormula {α : Type} (g i p : α) :=
  exist (Core.eval (some g) (some i) v0 ⊓ Core.pair (some i) (some p) v0)

private theorem nodeMeaning {α : Type} (g i p : α) (v : α → A) :
    @Formula.Realize L A (Core.interpret E) α (nodeFormula g i p) v ↔
      node E (v g) (v i) (v p) := by
  let _ := Core.interpret E
  simp only [nodeFormula,existClause,Formula.realize_inf,realPair,realEval,Option.elim,node]

private theorem pathInduction (H : modelsZF E) {o P R g : A} (ho : Omega.leastInductive E o)
    (pre : isPreorder E P R)
    (start : ∀ z, Omega.voidSet E z → ∃ p, E p P ∧ node E g z p)
    (next : ∀ i j p, E i o → Omega.nextSet E i j → node E g i p →
      ∃ q, E q P ∧ node E g j q ∧ stronger E R q p) :
    ∀ i, E i o → ∃ p, E p P ∧ node E g i p ∧
      ∀ j, E j i → ∃ q, E q P ∧ node E g j q ∧ stronger E R p q := by
  refine indBy H ho _ (bex (some (0 : Fin 3)) (nodeFormula (some (some 1)) v1 v0 ⊓
    ball v1 (bex (↑₃ 0) (nodeFormula (↑₄ 1) v1 v0 ⊓ Core.eval (↑₄ 2) v2 v0)))) ![P,g,R] ?_ ?_ ?_
  · intro x
    let _ := Core.interpret E
    simp only [Core.satisfies,Core.bex,Core.ball,existClause,univClause,Formula.realize_inf,
      Formula.realize_imp,nodeMeaning,realEval,memReal,Option.elim]
    rfl
  · intro z hz
    obtain ⟨p,hp,np⟩ := start z hz
    exact ⟨p,hp,np,fun j hj => (hz j hj).elim⟩
  rintro i j hi s ⟨p,hp,np,h⟩
  obtain ⟨q,hq,nq,qp⟩ := next i j p hi s np
  refine ⟨q,hq,nq,?_⟩
  intro k hk
  rcases (s k).mp hk with a|rfl
  · obtain ⟨r,hr,nr,pr⟩ := h k a
    exact ⟨r,hr,nr,pre.2.2.2 q p r hq hp hr qp pr⟩
  exact ⟨p,hp,np,qp⟩

/-- Rasiowa–Sikorski inside an arbitrary model of ZFC. The injection
numbers the potential dense sets. At an unused index the current
condition is allowed to stay fixed. -/
theorem internalGeneric (H : modelsZF E) (ac : Core.satisfies E choiceAx default)
    {o U P R t : A} (ho : Omega.leastInductive E o) (small : injectsInto E U o)
    (pre : isPreorder E P R) (ht : E t P) :
    ∃ G, isGeneric E U P R G ∧ E t G := by
  obtain ⟨f,fn,ran,inj⟩ := small
  obtain ⟨X,hX,_⟩ := existsProduct E H o P
  obtain ⟨T,rel,step⟩ := stepGraph H P R f X
  have serial : ∀ x, E x X → ∃ y, E y X ∧ graphValue E T x y := by
    intro x hx
    obtain ⟨i,hi,p,hp,k⟩ := (hX x).mp hx
    obtain ⟨j,hj,s⟩ := ho.1.2 i hi
    have ex : ∃ q, E q P ∧ stronger E R q p ∧
        ∀ D, graphValue E f D i → dense E P R D → E q D := by
      by_cases h : ∃ D, graphValue E f D i ∧ dense E P R D
      · obtain ⟨D,u,d⟩ := h
        obtain ⟨q,hq,qp⟩ := d.2 p hp
        exact ⟨q,d.1 q hq,qp,fun B v _ => inj D B i u v ▸ hq⟩
      exact ⟨p,hp,pre.2.2.1 p hp,fun D u d => (h ⟨D,u,d⟩).elim⟩
    obtain ⟨q,hq,qp,a⟩ := ex
    obtain ⟨y,l,_⟩ := pairExists E H j q
    have hy := (hX y).mpr ⟨j,hj,q,hq,l⟩
    exact ⟨y,hy,(step x y).mpr ⟨hx,hy,i,p,j,q,k,l,s,hq,qp,a⟩⟩
  obtain ⟨z,hz,vz⟩ := ho.1.1
  obtain ⟨a,ka,_⟩ := pairExists E H z t
  have ha := (hX a).mpr ⟨z,hz,t,ht,ka⟩
  obtain ⟨g,hg,⟨b,_,vb,gb⟩,path⟩ :=
    dcReal.mp (acImpliesDC E H ac) o ho X T ⟨⟨a,ha⟩,rel,serial⟩ a ha
  cases voidEq H vz vb
  have nt : node E g z t := ⟨a,gb,ka⟩
  have advance (i p) (hi : E i o) (np : node E g i p) :
      ∃ j, E j o ∧ Omega.nextSet E i j ∧ ∃ q, E q P ∧ node E g j q ∧
        stronger E R q p ∧ ∀ D, graphValue E f D i → dense E P R D → E q D := by
    obtain ⟨j,hj,s,x,_,y,_,gx,gy,xy⟩ := path i hi
    obtain ⟨_,_,u,r,v,q,kr,kq,sv,hq,h⟩ := (step x y).mp xy
    obtain ⟨w,gw,kw⟩ := np
    cases (hg.1.2 i hi).unique gx gw
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ kw kr).mp rfl
    cases nextEq H s sv
    exact ⟨j,hj,s,q,hq,⟨y,gy,kq⟩,h⟩
  have seq := pathInduction (g := g) H ho pre (by
    intro u vu
    cases voidEq H vz vu
    exact ⟨t,ht,nt⟩) (by
      intro i j p hi s np
      obtain ⟨l,_,sl,q,hq,nq,qp,_⟩ := advance i p hi np
      cases nextEq H s sl
      exact ⟨q,hq,nq,qp⟩)
  obtain ⟨G,hG⟩ := cut H P (fun x => ∃ i, E i o ∧ ∃ p, E p P ∧
      node E g i p ∧ stronger E R p x)
    (bex (some (0 : Fin 4)) (bex (some (some 1)) (nodeFormula (↑₃ 2) v1 v0 ⊓
      Core.eval (↑₃ 3) v0 v2))) ![o,P,g,R] (by
        intro x
        let _ := Core.interpret E
        simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,
          nodeMeaning,realEval,memReal,Option.elim]
        rfl)
  have hit (i p) (hi : E i o) (hp : E p P) (np : node E g i p) :=
    (hG p).mpr ⟨hp,i,hi,p,hp,np,pre.2.2.1 p hp⟩
  have up (x) (hx : E x G) (y) (hy : E y P) (xy : stronger E R x y) : E y G := by
    obtain ⟨mx,i,hi,p,hp,np,px⟩ := (hG x).mp hx
    exact (hG y).mpr ⟨hy,i,hi,p,hp,np,pre.2.2.2 p x y hp mx hy px xy⟩
  have below (j) (hj : E j o) :
      ∃ q, E q G ∧ ∀ i, E i j → ∀ p, node E g i p → stronger E R q p := by
    obtain ⟨q,hq,nq,h⟩ := seq j hj
    refine ⟨q,hit j q hj hq nq,?_⟩
    rintro i hi p ⟨x,gx,kx⟩
    obtain ⟨r,_,⟨y,gy,ky⟩,qr⟩ := h i hi
    cases (hg.1.2 i ((omegaOrder E H o ho).1 j hj i hi)).unique gx gy
    cases ((pairEquality E H _ _ _ _ _ _ kx ky).mp rfl).2
    exact qr
  have tg := hit z t hz ht nt
  refine ⟨G,⟨⟨fun x h => ((hG x).mp h).1,⟨t,tg⟩,up,?_⟩,?_⟩,tg⟩
  · intro x hx y hy
    obtain ⟨mx,i,hi,p,hp,np,px⟩ := (hG x).mp hx
    obtain ⟨my,j,hj,q,hq,nq,qy⟩ := (hG y).mp hy
    have both : ∃ k, E k o ∧ E i k ∧ E j k := by
      rcases (omegaOrder E H o ho).2 i hi |>.2.2.2.1 j hj with h|h|h
      · obtain ⟨k,hk,s⟩ := ho.1.2 i hi
        exact ⟨k,hk,(s i).mpr (.inr rfl),(s j).mpr (.inl h)⟩
      · obtain ⟨k,hk,s⟩ := ho.1.2 i hi
        exact ⟨k,hk,(s i).mpr (.inr rfl),(s j).mpr (.inr h)⟩
      · obtain ⟨k,hk,s⟩ := ho.1.2 j hj
        exact ⟨k,hk,(s i).mpr (.inl h),(s j).mpr (.inr rfl)⟩
    obtain ⟨k,hk,ik,jk⟩ := both
    obtain ⟨r,hr,h⟩ := below k hk
    have mr := ((hG r).mp hr).1
    exact ⟨r,hr,pre.2.2.2 r p x mr hp mx (h i ik p np) px,
      pre.2.2.2 r q y mr hq my (h j jk q nq) qy⟩
  intro D hd d
  obtain ⟨i,fi⟩ := (fn.1.1 D).mp hd
  have hi := ran D i fi
  obtain ⟨p,_,np,_⟩ := seq i hi
  obtain ⟨j,hj,_,q,hq,nq,_,meet⟩ := advance i p hi np
  exact ⟨q,hit j q hj hq nq,meet D fi d⟩
end

open private graphDown graphUp pairUp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

private theorem forcingUp {A : Type} {E : A → A → Prop} {U : A} (tr : Omega.transSet E U)
    {P R t : Elem E U} (pos : isForcing (inner E U) P R t) :
    isForcing E P.val R.val t.val := by
  let c (x : A) (hx : E x P.val) : Elem E U := ⟨x,tr _ P.property _ hx⟩
  have down {x y : Elem E U} (h : stronger E R.val x.val y.val) :
      stronger (inner E U) R x y := by
    obtain ⟨_,_,k⟩ := graphDown tr (x := R) h
    exact k
  obtain ⟨⟨⟨ne,rel,refl,trans⟩,anti⟩,ht,top⟩ := pos
  refine ⟨⟨⟨⟨t.val,ht⟩,?_,fun x hx => graphUp tr (refl (c x hx) hx),?_⟩,?_⟩,
    ht,fun x hx => graphUp tr (top (c x hx) hx)⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,k⟩ := rel ⟨z,tr _ R.property _ hz⟩ hz
    exact ⟨x.val,hx,y.val,hy,pairUp tr k⟩
  · intro x y z hx hy hz xy yz
    exact graphUp tr (trans (c x hx) (c y hy) (c z hz) hx hy hz (down xy) (down yz))
  intro x y hx hy xy yx
  exact congrArg Subtype.val (anti (c x hx) (c y hy) hx hy (down xy) (down yx))

open HierarchyProof
open private closedApp closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

private def valuationImage {A : Type} [Nonempty A] (E : A → A → Prop)
    (N : Names.Codes) (U P G W : A) :=
  ∀ y, E y W ↔ ∃ x, E x U ∧ name E N P x ∧ val E N G x y

open private coords from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

private theorem imageTransitive {A : Type} [Nonempty A] {E : A → A → Prop}
    {N : Names.Codes} {U P G W : A} (H : modelsZF E) (law : laws E N)
    (tr : Omega.transSet E U) (image : valuationImage E N U P G W) :
    Omega.transSet E W := by
  intro y hy b hb
  obtain ⟨x,hx,nx,vx⟩ := (image y).mp hy
  obtain ⟨s,⟨p,_,z,hz,k⟩,vs⟩ := ((law.2.2.2.2.1 G).2 x y vx b).mp hb
  obtain ⟨r,nr,q,_,l⟩ := (law.2.1 P x).mp nx z hz
  have e := ((pairEquality E H _ _ _ _ _ _ k l).mp rfl).1
  exact (image b).mpr ⟨s,(coords tr (tr x hx z hz) k).1,e.symm ▸ nr,vs⟩

private theorem internalExtension {A : Type} [Nonempty A] {E : A → A → Prop}
    {N : Names.Codes} {U : A} [Nonempty (Elem E U)]
    (H : modelsZF E) (law : laws E N) (ev : evaluations E N)
    (ground : laws (inner E U) N) (abs : absolute E N U)
    {P R t : Elem E U} {G : A} (pos : isForcing E P.val R.val t.val)
    (gen : isGeneric E U P.val R.val G) :
    ∃ W, valuationImage E N U P.val G W ∧ Omega.incl E U W ∧ E G W := by
  obtain ⟨D,hd⟩ := cut H U (name E N P.val) (closedApp N.nameF (some (0 : Fin 1)) none)
    (fun _ => P.val) (fun _ => closedReal ..)
  obtain ⟨f,⟨_,hf⟩,_⟩ := exactGraph E H N.valF (fun _ => G) D
    (fun x _ => (law.2.2.2.2.1 G).1 x)
  obtain ⟨W,hw,_⟩ := existsRange E H f
  have image : valuationImage E N U P.val G W := by
    intro y
    rw [hw]
    exact exists_congr fun x => (hf x y).trans ((and_congr_left' (hd x)).trans and_assoc)
  obtain ⟨checks,genericVal⟩ := ev.2.2.1 P.val R.val t.val G pos gen.1
  refine ⟨W,image,?_,?_⟩
  · intro x hx
    obtain ⟨c,hc,_⟩ := (ground.2.2.1 t).1 ⟨x,hx⟩
    have ck := (abs.2.1 t ⟨x,hx⟩ c).mp hc
    exact (image x).mpr ⟨c.val,c.property,ev.1 _ _ pos.2.1 _ _ ck,checks _ _ ck⟩
  obtain ⟨c,hc,_⟩ := (ground.2.2.2.1 t).1 P
  have cg := (abs.2.2.1 t P c).mp hc
  exact (image G).mpr ⟨c.val,c.property,ev.2.1 _ _ pos.2.1 _ cg,genericVal _ cg⟩

section
open FirstOrder.Language TruthProof AtomicProof
open private hit hitE hitM hitS from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private inductionOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open Core.ClassRec
variable {A : Type} [Nonempty A] {E : A → A → Prop} {N : Names.Codes}
  {C : Atomic.Codes} {U G : A} [Nonempty (Elem E U)]
local notation "I" => inner E U
local notation "K" => (Set.ofPred (fun p : Elem E U => E (Subtype.val p) G))
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

omit [Nonempty A] [Nonempty (Elem E U)] in
private theorem genericDown (tr : Omega.transSet E U) (P R : Elem E U)
    (gen : isGeneric E U P.val R.val G) : genericOver I P R K := by
  obtain ⟨⟨sub,⟨a,ha⟩,up,dir⟩,meet⟩ := gen
  let mk (p : A) (hp : E p G) : Elem E U := ⟨p,tr _ P.property _ (sub _ hp)⟩
  have down {x y : Elem E U} (h : stronger E R.val x.val y.val) :
      stronger I R x y := by
    obtain ⟨_,_,k⟩ := graphDown tr (x := R) h
    exact k
  refine ⟨⟨fun p hp => sub _ hp,⟨mk a ha,ha⟩,fun p hp q hq l =>
    up _ hp _ hq (graphUp tr l),?_⟩,?_⟩
  · intro p hp q hq
    obtain ⟨r,hr,rp,rq⟩ := dir _ hp _ hq
    exact ⟨mk r hr,hr,down rp,down rq⟩
  intro D d
  have de : dense E P.val R.val D.val := by
    refine ⟨fun x h => d.1 ⟨x,tr _ D.property _ h⟩ h,?_⟩
    intro q hq
    obtain ⟨p,hp,l⟩ := d.2 ⟨q,tr _ P.property _ hq⟩ hq
    exact ⟨p.val,hp,graphUp tr l⟩
  obtain ⟨p,hp,hd⟩ := meet _ D.property de
  exact ⟨mk p hp,hp,hd⟩

/-- A test in the ground is relativized before quantifying over the
ambient generic. This makes the induction predicate definable in E. -/
private def seenF {α : Type} (T : Atomic.Test) (u g p r x y : α) :=
  bex u (Core.mem v0 (↑₁ g) ⊓
    Core.translate (Core.mem v0 (↑₂ u)) ![↑₁ p,↑₁ r,↑₁ x,↑₁ y,v0] T)

private theorem seenReal {α : Type} (T : Atomic.Test) (u g p r x y : α)
    (v : α → A) (hu : v u = U) (hg : v g = G) (P R X Y : Elem E U)
    (hp : v p = P.val) (hr : v r = R.val) (hx : v x = X.val) (hy : v y = Y.val) :
    Core.satisfies E (seenF T u g p r x y) v ↔ hit I P R K T X Y := by
  simp only [seenF,Core.bex,sat_ex,sat_inf,memClause,Option.elim,hu,hg]
  have test (b : Elem E U) := interpretation E {z | E z U}
    (Core.mem v0 (↑₂ u)) ![↑₁ p,↑₁ r,↑₁ x,↑₁ y,v0] T ![P,R,X,Y,b]
    (fun i => i.elim b.val v) (by
      intro i
      fin_cases i
      · exact hp
      · exact hr
      · exact hx
      · exact hy
      · rfl) (by intro a; change E a (v u) ↔ E a U; rw [hu])
  constructor
  · rintro ⟨b,hb,bg,h⟩
    exact ⟨⟨b,hb⟩,bg,(test ⟨b,hb⟩).mpr h⟩
  rintro ⟨b,bg,h⟩
  exact ⟨b.val,b.property,bg,(test b).mp h⟩

private def sameF {α : Type} (N : Names.Codes) (g x y : α) :=
  exist (useOne N.valF (↑₁ g) (↑₁ x) v0 ⊓ useOne N.valF (↑₁ g) (↑₁ y) v0)

private theorem sameReal {α : Type} (l : laws E N) (g x y : α) (v : α → A)
    {a b : A} (ha : val E N (v g) (v x) a) (hb : val E N (v g) (v y) b) :
    Core.satisfies E (sameF N g x y) v ↔ a = b := by
  rw [sameF,sat_ex]
  let _ := Core.interpret E
  simp only [Core.satisfies,Formula.realize_inf,oneReal,Option.elim]
  have t := (l.2.2.2.2.1 (v g)).1
  exact ⟨fun ⟨c,h,k⟩ => ((t _).unique ha h).trans ((t _).unique k hb),
    fun e => ⟨a,ha,e.symm ▸ hb⟩⟩

private theorem atomInduction (tr : Omega.transSet E U) (H : modelsZF E) (l : laws E N)
    (P R : Elem E U) (T : Atomic.Test) (V : Elem E U → A)
    (hv : ∀ x, val E N G x.val (V x))
    (step : ∀ x : Elem E U, (∀ t s, graphValue I x t s → name E N P.val t.val →
      ∀ y : Elem E U, name E N P.val y.val → (V t = V y ↔ hit I P R K T t y)) →
      name E N P.val x.val → ∀ y : Elem E U, name E N P.val y.val →
        (V x = V y ↔ hit I P R K T x y)) :
    ∀ x : Elem E U, name E N P.val x.val → ∀ y : Elem E U, name E N P.val y.val →
      (V x = V y ↔ hit I P R K T x y) := by
  let D (x : A) := ∀ hx : E x U, name E N P.val x → ∀ y : Elem E U,
    name E N P.val y.val → (V ⟨x,hx⟩ = V y ↔ hit I P R K T ⟨x,hx⟩ y)
  let f : Dom 4 := (Core.mem v0 (↑₁ 0)).imp ((closedApp N.nameF (↑₁ 2) v0).imp
    (ball (↑₁ 0) ((closedApp N.nameF (↑₂ 2) v0).imp
      ((sameF N (↑₂ 1) v1 v0).iff (seenF T (↑₂ 0) (↑₂ 1) (↑₂ 2) (↑₂ 3) v1 v0)))))
  have code (x) : point E f ![U,G,P.val,R.val] x ↔ D x := by
    let v : Option (Fin 4) → A := fun i => i.elim x ![U,G,P.val,R.val]
    have nm {β : Type} (i j : β) (w : β → A) :
        Core.satisfies E (closedApp N.nameF i j) w ↔ name E N (w i) (w j) :=
      closedReal .. 
    change Core.satisfies E f v ↔ _
    simp only [f,Core.ball,sat_imp,memClause,nm,sat_all,sat_iff,Option.elim]
    refine forall_congr' fun hx => imp_congr_right fun _ => ?_
    have eq (y : Elem E U) :=
      iff_congr (sameReal l (↑₂ (1 : Fin 4)) v1 v0 (fun i => i.elim y.val v)
        (hv ⟨x,hx⟩) (hv y))
        (seenReal T (↑₂ 0) (↑₂ 1) (↑₂ 2) (↑₂ 3) v1 v0 (fun i => i.elim y.val v)
          (U := U) (G := G) rfl rfl P R ⟨x,hx⟩ y rfl rfl rfl rfl)
    exact ⟨fun h y ny => (eq y).mp (h y.val y.property ny),
      fun h y hy ny => (eq ⟨y,hy⟩).mpr (h ⟨y,hy⟩ ny)⟩
  intro x
  refine inductionOn H D f ![U,G,P.val,R.val] code ?_ x.val x.property
  intro a ih ha
  apply step ⟨a,ha⟩
  intro t s h
  exact ih t.val (.inr ⟨s.val,graphUp tr h⟩) t.property

open private facts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth

private theorem atomicBridge (H : modelsZF E) (Z : modelsZF I)
    (tr : Omega.transSet E U) (l : laws E N) (P R : Elem E U)
    (pre : isPreorder I P R) (clauses : Atomic.clauses I C P R)
    (gen : genericOver I P R K)
    (x y : Elem E U) (a b : A) (nx : name E N P.val x.val) (ny : name E N P.val y.val)
    (vx : val E N G x.val a) (vy : val E N G y.val b) :
    (a = b ↔ hit I P R K C.equal x y) ∧ (E a b ↔ hit I P R K C.member x y) := by
  have data : facts I C P R := ⟨clauses,conditionSet Z _ P R,conditionSet Z _ P R⟩
  let n (s : Elem E U) := name E N P.val s.val
  have child {s i p : Elem E U} (ns : n s) (k : graphValue I s i p) : n i ∧ I p P := by
    obtain ⟨z,hz,e⟩ := graphUp tr k
    obtain ⟨j,hj,q,hq,e'⟩ := (l.2.1 _ _).mp ns z hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ e e').mp rfl
    exact ⟨hj,hq⟩
  have vt := l.2.2.2.2.1 G
  choose V hv using fun i : Elem E U => (vt.1 i.val).exists
  have read (s : Elem E U) (z : A) : E z (V s) ↔
      ∃ i p, graphValue I s i p ∧ E p.val G ∧ z = V i := by
    rw [vt.2 _ _ (hv s)]
    constructor
    · rintro ⟨i,⟨p,pg,k⟩,hi⟩
      obtain ⟨u,v,h⟩ := graphDown tr (x := s) k
      exact ⟨⟨i,u⟩,⟨p,v⟩,h,pg,(vt.1 i).unique hi (hv ⟨i,u⟩)⟩
    rintro ⟨i,p,k,pg,rfl⟩
    exact ⟨i.val,⟨p.val,pg,graphUp tr k⟩,hv i⟩
  let goodEq (i j : Elem E U) := V i = V j ↔ hit I P R K C.equal i j
  have member (i j : Elem E U) (nj : n j)
      (ih : ∀ t p, graphValue I j t p → goodEq i t) :
      E (V i) (V j) ↔ hit I P R K C.member i j := by
    rw [read,hitM data pre.2.2 gen i j (fun _ _ k => (child nj k).2)]
    exact exists_congr fun t => exists_congr fun p =>
      and_congr_right fun k => and_congr_right' (ih t p k)
  have inc (i j : Elem E U) (ni : n i) (nj : n j)
      (ih : ∀ s p, graphValue I i s p → ∀ t q, graphValue I j t q → goodEq s t) :
      Omega.incl E (V i) (V j) ↔ hit I P R K C.inclusion i j := by
    rw [hitS data pre.2.2 gen i j (fun _ _ k => (child ni k).2)]
    constructor
    · intro sub s p h pg
      exact (member s j nj (ih s p h)).mp (sub _ ((read i _).mpr ⟨s,p,h,pg,rfl⟩))
    intro h z hz
    obtain ⟨s,p,k,pg,rfl⟩ := (read i z).mp hz
    exact (member s j nj (ih s p k)).mpr (h s p k pg)
  have he := hitE clauses pre.2.2 gen
  have flip (i j) (h : goodEq i j) : goodEq j i := by
    unfold goodEq at *
    rw [eq_comm,h,he,he j i,and_comm]
  have allEq : ∀ i, n i → ∀ j, n j → goodEq i j := by
    apply atomInduction tr H l P R C.equal V hv
    intro i ih ni j nj
    have pair (s p) (hs : graphValue I i s p) (t q) (ht : graphValue I j t q) :=
      ih s p hs (child ni hs).1 t (child nj ht).1
    rw [he,← inc i j ni nj pair,← inc j i nj ni (fun t q ht s p hs =>
      flip s t (pair s p hs t q ht))]
    exact ⟨fun e => by rw [e]; exact ⟨fun _ h => h,fun _ h => h⟩,
      fun h => extSet H fun z => ⟨h.1 z,h.2 z⟩⟩
  rw [(vt.1 _).unique vx (hv x),(vt.1 _).unique vy (hv y)]
  exact ⟨allEq x nx y ny,member x y ny (fun _ _ k => allEq x nx _ (child ny k).1)⟩

variable {W : A} {α : Type} {n : ℕ}
local notation "J" => inner E W

private def reads (E : A → A → Prop) (N : Names.Codes) (P G : A)
    {U W : A} (v : α → Elem E U) (w : α → Elem E W) :=
  ∀ i, name E N P (v i).val ∧ val E N G (v i).val (w i).val

private theorem internalForcingTruth (H : modelsZF E) (Z : modelsZF I)
    (tr : Omega.transSet E U) (l : laws E N) (law : laws I N) (abs : absolute E N U)
    {P R t : Elem E U} (pos : isForcing I P R t) (valid : Core.Mixing.valid I C P R)
    (gen : isGeneric E U P.val R.val G) (img : valuationImage E N U P.val G W)
    (v : α → Elem E U) (w : α → Elem E W) (vw : reads E N P.val G v w)
    (φ : Tree α n) (b : Fin n → Elem E U) (c : Fin n → Elem E W)
    (bc : reads E N P.val G b c) :
    ForcingSyntax.truth J w φ c ↔ ∃ p ∈ K, forces I C P R Set.univ v φ b p := by
  have g := genericDown tr P R gen
  have pre := pos.1.1
  have good := fun {k} (r : Tree α k) (d : Fin k → Elem E U) =>
    forcingLaws I P R pre C valid.2.1 valid.2.2 Set.univ v r d
  let D : ClassCode (Elem E U) := ⟨0,Core.eq none none,Fin.elim0⟩
  have un : classSet I D = Set.univ := Set.eq_univ_of_forall fun _ => rfl
  have sets (k) (r : Tree α k) (d : Fin k → Elem E U) := forcingSets I Z P R C D v r d
  simp only [un] at sets
  have atoms {k} (i j : α ⊕ Fin k) (d : Fin k → Elem E U) (e : Fin k → Elem E W)
      (de : reads E N P.val G d e) := by
    have h : reads E N P.val G (Sum.elim v d) (Sum.elim w e) := by
      rintro (a|a)
      · exact vw a
      · exact de a
    exact atomicBridge H Z tr l P R pre valid.1 g (Sum.elim v d i) (Sum.elim v d j)
      (Sum.elim w e i).val (Sum.elim w e j).val (h i).1 (h j).1 (h i).2 (h j).2
  induction φ with
  | bot => exact ⟨False.elim,fun ⟨_,_,h⟩ => h⟩
  | equal i j => exact Subtype.ext_iff.trans (atoms i j b c bc).1
  | member i j => exact (atoms i j b c bc).2
  | neg r ih =>
    refine (not_congr (ih b c bc)).trans ?_
    constructor
    · intro h
      obtain ⟨p,hp,f⟩ := FormulaTruth.meet pre g (F := forces I C P R Set.univ v r b)
        (sets _ r b).2.1
      exact ⟨p,hp,f.resolve_left (fun a => h ⟨p,hp,a⟩)⟩
    rintro ⟨p,hp,k⟩ ⟨q,hq,h⟩
    obtain ⟨s,hs,sp,sq⟩ := g.1.2.2.2 p hp q hq
    exact k s (g.1.1 _ hs) sp ((good r b).1 q s (g.1.1 _ hq) (g.1.1 _ hs) sq h)
  | conj r s ir is =>
    refine (and_congr (ir b c bc) (is b c bc)).trans ?_
    constructor
    · rintro ⟨⟨p,hp,u⟩,q,hq,h⟩
      obtain ⟨z,hz,zp,zq⟩ := g.1.2.2.2 p hp q hq
      exact ⟨z,hz,(good r b).1 p z (g.1.1 _ hp) (g.1.1 _ hz) zp u,
        (good s b).1 q z (g.1.1 _ hq) (g.1.1 _ hz) zq h⟩
    rintro ⟨p,hp,h⟩
    exact ⟨⟨p,hp,h.1⟩,p,hp,h.2⟩
  | ex r ih =>
    have namesAgree (x : Elem E U) := (law.1 P x).symm.trans (abs.1 P x)
    have step (x : Elem E U) (y : Elem E W) (nx : name E N P.val x.val)
        (vy : val E N G x.val y.val) :=
      ih (Fin.snoc b x) (Fin.snoc c y) (by
        intro i
        cases i using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using And.intro nx vy
        | cast i => simpa only [Fin.snoc_castSucc] using bc i)
    rw [ForcingSyntax.truth]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,nx,vy⟩ := (img _).mp y.property
      let a : Elem E U := ⟨x,hx⟩
      obtain ⟨p,hp,h⟩ := (step a y nx vy).mp hy
      exact ⟨p,hp,fun q hq qp => ⟨q,hq,pre.2.2.1 q hq,a,(namesAgree a).mpr nx,
        Set.mem_univ _,(good r (Fin.snoc b a)).1 p q (g.1.1 _ hp) hq qp h⟩⟩
    rintro ⟨p,hp,dense⟩
    obtain ⟨B,hB⟩ := (sets _ .bot b).2.2 r
    have below : denseBelow I P R B p := by
      refine ⟨fun q h => ((hB q).mp h).1,g.1.1 _ hp,?_⟩
      intro q hq qp
      obtain ⟨s,hs,sq,hit⟩ := dense q hq qp
      exact ⟨s,(hB s).mpr ⟨hs,hit⟩,sq⟩
    obtain ⟨q,hq,mq,_⟩ := JointFoundations.FND02.Forcing.genericMeetsBelow I P R t p B K Z pos g hp below
    obtain ⟨_,x,hx,_,fx⟩ := (hB q).mp mq
    have nx := (namesAgree x).mp hx
    obtain ⟨y,vy,_⟩ := (l.2.2.2.2.1 G).1 x.val
    let a : Elem E W := ⟨y,(img y).mpr ⟨_,x.property,nx,vy⟩⟩
    exact ⟨a,(step x a nx vy).mpr ⟨q,hq,fx⟩⟩
end

private theorem omegaAcross {A : Type} [Nonempty A] {E : A → A → Prop}
    (H : modelsZF E) {U W : A} [Nonempty (Elem E U)]
    (Z : modelsZF (inner E U)) (tr : Omega.transSet E U) (tw : Omega.transSet E W)
    (sub : Omega.incl E U W) {a : Elem E U} (ha : Omega.leastInductive (inner E U) a) :
    Omega.leastInductive (inner E W) ⟨a.val,sub _ a.property⟩ := by
  have du : Core.Absolute.Down E {x | E x U} := fun x y h m => tr y m x h
  have dw : Core.Absolute.Down E {x | E x W} := fun x y h m => tw y m x h
  have h : Omega.leastInductive E a.val := Core.Absolute.omegaUp H du ha
    (fun n hn => ((omegaOrder _ Z a ha).2 n hn).2.2.1)
  constructor
  · obtain ⟨z,hz,vz⟩ := h.1.1
    refine ⟨⟨⟨z,tw _ (sub _ a.property) _ hz⟩,hz,fun x => vz x.val⟩,?_⟩
    intro x hx
    obtain ⟨y,hy,sy⟩ := h.1.2 x.val hx
    exact ⟨⟨y,tw _ (sub _ a.property) _ hy⟩,hy,fun b =>
      (sy b.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)⟩
  intro b hb x hx
  apply h.2 b.val _ x.val hx
  obtain ⟨⟨z,hz,vz⟩,next⟩ := hb
  refine ⟨⟨z.val,hz,Core.Absolute.voidUp dw vz⟩,?_⟩
  intro i hi
  obtain ⟨j,hj,s⟩ := next ⟨i,tw _ b.property _ hi⟩ hi
  exact ⟨j.val,hj,Core.Absolute.nextUp dw s⟩

namespace GenericModel
open FirstOrder.Language Core.ClassRec
open private separate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private realPair from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private two power unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {A : Type} [Nonempty A] {E : A → A → Prop} {U W G : A}
  [Nonempty (Elem E U)] [Nonempty (Elem E W)]
  {P R t : Elem E U} {C : Atomic.Codes} {N : Names.Codes}
local notation "M" => Elem E U
local notation "B" => Elem E W
local notation "I" => inner E U
local notation "J" => inner E W
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))

private structure Scene (E : A → A → Prop) (U W G : A) [Nonempty (Elem E U)]
    (P R t : Elem E U) (C : Atomic.Codes) (N : Names.Codes) : Prop where
  ambient : modelsZF E
  zf : modelsZF (inner E U)
  tr : Omega.transSet E U
  tw : Omega.transSet E W
  sub : Omega.incl E U W
  law : laws E N
  base : laws (inner E U) N
  abs : absolute E N U
  pos : isForcing (inner E U) P R t
  valid : Core.Mixing.valid (inner E U) C P R
  gen : isGeneric E U P.val R.val G
  img : valuationImage E N U P.val G W

variable (s : Scene E U W G P R t C N)
include s
omit [Nonempty B] in
private theorem lift (y : B) : ∃ x : M, name E N P.val x.val ∧ val E N G x.val y.val := by
  obtain ⟨x,hx,h⟩ := (s.img _).mp y.property
  exact ⟨⟨x,hx⟩,h⟩

omit [Nonempty B] in
private theorem named (x : M) : isName I P x ↔ name E N P.val x.val :=
  (s.base.1 P x).symm.trans (s.abs.1 P x)

private theorem realize {α : Type} (φ : Form α) (v : α → M) (w : α → B)
    (h : reads E N P.val G v w) :
    Core.satisfies J φ w ↔ ∃ p : M, E p.val G ∧ forces I C P R Set.univ v (parse φ) Fin.elim0 p :=
  (parseCorrect J φ w Fin.elim0).symm.trans
    (internalForcingTruth s.ambient s.zf s.tr s.law s.base s.abs s.pos s.valid s.gen s.img
      v w h (parse φ) Fin.elim0 Fin.elim0 (fun i => i.elim0))

omit [Nonempty B] in
private theorem children {x : M} {a : B} (h : val E N G x.val a.val) (y : B) :
    J y a ↔ ∃ i p : M, graphValue I x i p ∧ E p.val G ∧ val E N G i.val y.val := by
  refine ((s.law.2.2.2.2.1 G).2 _ _ h y.val).trans ?_
  constructor
  · rintro ⟨i,⟨p,hp,k⟩,v⟩
    obtain ⟨hi,mp,g⟩ := graphDown s.tr (x := x) k
    exact ⟨⟨i,hi⟩,⟨p,mp⟩,g,hp,v⟩
  rintro ⟨i,p,k,hp,v⟩
  exact ⟨i.val,⟨p.val,hp,graphUp s.tr k⟩,v⟩

omit [Nonempty B] in
private theorem bound (a : B) :
    ∃ d : M, (∀ i, I i d → name E N P.val i.val) ∧
      ∀ y : B, (J y a ∨ ∃ b, J b a ∧ J y b) →
        ∃ i : M, I i d ∧ val E N G i.val y.val := by
  obtain ⟨x,nx,hx⟩ := lift s a
  obtain ⟨d,xd,closed⟩ := (named s x).mpr nx
  have child {y i p} (hy : I y d) (k : graphValue I y i p) : I i d := by
    obtain ⟨z,hz,h⟩ := k
    obtain ⟨j,hj,q,_,e⟩ := closed y hy z hz
    exact ((pairEquality I s.zf _ _ _ _ _ _ h e).mp rfl).1.symm ▸ hj
  refine ⟨d,fun i hi => (named s i).mp ⟨d,hi,closed⟩,?_⟩
  rintro y (h|⟨b,hb,h⟩)
  · obtain ⟨i,p,k,_,v⟩ := (children s hx y).mp h
    exact ⟨i,child xd k,v⟩
  obtain ⟨i,p,k,_,v⟩ := (children s hx b).mp hb
  obtain ⟨j,q,l,_,u⟩ := (children s v y).mp h
  exact ⟨j,child (child xd k) l,u⟩

omit [Nonempty B] in
private theorem subsetName {d b r : M} (prod : isProduct I d P b)
    (nd : ∀ i, I i d → name E N P.val i.val) (sub : Omega.incl I r b) :
    name E N P.val r.val := by
  apply (s.abs.1 P r).mp
  apply (s.base.2.1 P r).mpr
  intro z hz
  obtain ⟨i,hi,p,hp,k⟩ := (prod z).mp (sub z hz)
  exact ⟨i,(s.abs.1 P i).mpr (nd i hi),p,hp,k⟩

/-- Cut the product of a set of names and the carrier by the forcing
formula. The resulting name supplies a subset of the product even when
the input formula has parameters from the extension. -/
private theorem comprehension {α : Type} (φ : Form (Option α)) (w : α → B)
    {d b : M} (prod : isProduct I d P b) (nd : ∀ i, I i d → name E N P.val i.val)
    (covers : ∀ y : B, Core.satisfies J φ (fun i => i.elim y w) →
      ∃ i : M, I i d ∧ val E N G i.val y.val) :
    ∃ r : M, Omega.incl I r b ∧ ∃ a : B, val E N G r.val a.val ∧
      ∀ y : B, J y a ↔ Core.satisfies J φ (fun i => i.elim y w) := by
  choose v hv using fun i => lift s (w i)
  let u : Option (Option α) → M := fun j => j.elim P (fun k => k.elim R v)
  let idx : Option α → Option (Option (Option (Option (Option α)))) :=
    fun i => i.elim v1 (fun j => some (some (some (some (some j)))))
  obtain ⟨f,hf⟩ := forceCode C φ v3 v4 v0 idx
  let F (i p : M) := forces I C P R Set.univ (fun j => j.elim i v) (parse φ) Fin.elim0 p
  obtain ⟨r,hr⟩ := separate s.zf b u (exist (exist (Core.pair v1 v0 v2 ⊓ f)))
    (fun z => ∃ i p, kuratowski I i p z ∧ F i p) (by
      intro z
      let _ := Core.interpret I
      simp only [Core.satisfies,existClause,Formula.realize_inf,realPair,Option.elim]
      refine exists_congr fun i => exists_congr fun p => and_congr_right' ?_
      refine (hf I _).trans ?_
      apply iff_of_eq
      unfold F
      congr 1
      funext j
      cases j <;> rfl)
  have sub : Omega.incl I r b := fun z hz => ((hr z).mp hz).1
  have nr := subsetName s prod nd sub
  obtain ⟨a,va,_⟩ := (s.law.2.2.2.2.1 G).1 r.val
  let m : B := ⟨a,(s.img _).mpr ⟨_,r.property,nr,va⟩⟩
  refine ⟨r,sub,m,va,?_⟩
  intro y
  have iff (i : M) (hi : I i d) (vi : val E N G i.val y.val) :
      Core.satisfies J φ (fun j => j.elim y w) ↔ ∃ p : M, E p.val G ∧ F i p :=
    realize s φ (fun j => j.elim i v) _ (by
      rintro (_|j)
      · exact ⟨nd i hi,vi⟩
      · exact hv j)
  rw [children s (x := r) (a := m) va]
  constructor
  · rintro ⟨i,p,⟨z,hz,k⟩,hp,vi⟩
    obtain ⟨mem,j,q,l,hit⟩ := (hr z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality I s.zf _ _ _ _ _ _ k l).mp rfl
    obtain ⟨u,hu,v,_,e⟩ := (prod z).mp mem
    exact (iff i (((pairEquality I s.zf _ _ _ _ _ _ k e).mp rfl).1.symm ▸ hu) vi).mpr ⟨p,hp,hit⟩
  intro h
  obtain ⟨i,hi,vi⟩ := covers y h
  obtain ⟨p,hp,k⟩ := (iff i hi vi).mp h
  obtain ⟨z,l,_⟩ := pairExists I s.zf i p
  exact ⟨i,p,⟨z,(hr z).mpr ⟨(prod z).mpr ⟨i,hi,p,s.gen.1.1 _ hp,l⟩,i,p,l,k⟩,l⟩,hp,vi⟩

private theorem formSet {α : Type} (φ : Form (Option α)) (w : α → B)
    (F : B → Prop) (spec : ∀ y, Core.satisfies J φ (fun i => i.elim y w) ↔ F y)
    (d : M) (nd : ∀ i, I i d → name E N P.val i.val)
    (cover : ∀ y, F y → ∃ i : M, I i d ∧ val E N G i.val y.val) :
    ∃ a, ∀ y, J y a ↔ F y := by
  obtain ⟨b,hb,_⟩ := existsProduct I s.zf d P
  obtain ⟨_,_,a,_,ha⟩ := comprehension s φ w hb nd (fun y h => cover y ((spec y).mp h))
  exact ⟨a,fun y => (ha y).trans (spec y)⟩

private theorem pairs : Core.satisfies J pairingAx default := by
  apply (pairingSemantics J).mpr
  intro a b
  obtain ⟨i,ni,vi⟩ := lift s a
  obtain ⟨j,nj,vj⟩ := lift s b
  obtain ⟨d,hd⟩ := two s.zf i j
  apply formSet s (Core.eq v0 (some (0 : Fin 2)) ⊔ Core.eq v0 (some 1)) ![a,b] _
    (fun y => by rw [sat_or,sat_eq,sat_eq]; exact Iff.rfl) d
  · intro x hx
    rcases (hd x).mp hx with rfl|rfl
    · exact ni
    · exact nj
  rintro y (rfl|rfl)
  · exact ⟨i,(hd i).mpr (.inl rfl),vi⟩
  exact ⟨j,(hd j).mpr (.inr rfl),vj⟩

private theorem unions : Core.satisfies J unionAx default := by
  apply (unionSemantics J).mpr
  intro a
  obtain ⟨d,nd,cover⟩ := bound s a
  exact formSet s (bex (some (0 : Fin 1)) (Core.mem v1 v0)) (fun _ => a) _
    (fun y => by simp only [Core.bex,sat_ex,sat_inf,memClause,Option.elim]) d nd
    (fun y h => cover y (.inr h))

private theorem sep {n} (φ : Dom n) : Core.satisfies J (Core.separation φ) default := by
  apply (separationSemantics J φ).mpr
  intro a v
  obtain ⟨d,nd,cover⟩ := bound s a
  refine formSet s (Core.mem v0 (some (0 : Fin (n+1))) ⊓
    Formula.relabel (Option.map Fin.succ) φ) (Fin.cons a v) _ ?_ d nd
    (fun y h => cover y (.inl h.1))
  intro y
  simp only [sat_inf,memClause,Option.elim,Fin.cons_zero]
  refine and_congr Iff.rfl ?_
  let _ := Core.interpret J
  refine Formula.realize_relabel.trans ?_
  unfold JointFoundations.FND02.satisfies Core.satisfies
  apply iff_of_eq
  congr 1
  funext j
  cases j <;> simp

private theorem powers : Core.satisfies J powerSetAx default := by
  apply (powerSetSemantics J).mpr
  intro a
  obtain ⟨d,nd,cover⟩ := bound s a
  obtain ⟨b,hb,_⟩ := existsProduct I s.zf d P
  obtain ⟨u,hu⟩ := power s.zf b
  refine formSet s (Core.subset v0 (some (0 : Fin 1))) (fun _ => a) _
    (fun y => by simp only [Core.subset,Core.ball,sat_all,sat_imp,memClause,Option.elim]) u
    (fun r hr => subsetName s hb nd ((hu r).mp hr)) ?_
  intro y hy
  obtain ⟨r,hr,m,vm,hm⟩ := comprehension s (Core.mem v0 (some (0 : Fin 1)))
    (fun _ => y) hb nd (fun z h => cover z (.inl (hy z ((memClause ..).mp h))))
  have e : m.val = y.val := by
    apply extSet s.ambient
    intro z
    constructor
    · intro h
      exact (memClause ..).mp ((hm ⟨z,s.tw _ m.property _ h⟩).mp h)
    intro h
    exact (hm ⟨z,s.tw _ y.property _ h⟩).mpr ((memClause ..).mpr h)
  exact ⟨r,(hu r).mpr hr,e ▸ vm⟩

open ReplacementProof
open private witness witnessReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ExtensionReplacement

private theorem repl {n} (φ : Rel n) : Core.satisfies J (Core.replacement φ) default := by
  apply (replacementSemantics J φ).mpr
  intro a w unique
  choose v hv using fun i => lift s (w i)
  obtain ⟨d,nd,cover⟩ := bound s a
  obtain ⟨b,hb,_⟩ := existsProduct I s.zf d P
  obtain ⟨f,hf⟩ := forceCode C φ (β := Params (Args₂ n)) v1 v2 v0 (fun j => some (some (some j)))
  let params : Fin (n+2) → M := Fin.cons P (Fin.cons R v)
  let D := witness f
  obtain ⟨m,hm⟩ := cut s.zf b (fun z => ∃ r, instanceRel I D params z r) (exist D) params
    (fun z => sat_ex ..)
  obtain ⟨u,hu⟩ := collectionScheme I s.zf D params m (fun z hz => ((hm z).mp hz).2)
  obtain ⟨e,he⟩ := cut s.zf u (name I N P) (closedApp N.nameF (some (0 : Fin 1)) v0)
    (fun _ => P) (fun _ => closedReal ..)
  apply formSet s (rangeTest φ) (Fin.cons a w) _ (rangeReal J φ w a)
    e (fun i hi => (s.abs.1 P i).mp ((he i).mp hi).2)
  rintro y ⟨x,hx,hxy⟩
  obtain ⟨i,hi,vi⟩ := cover x (.inl hx)
  have truth (r : M) (z : B) (nr : name E N P.val r.val) (vz : val E N G r.val z.val) :
      instanceRel J φ w x z ↔
        ∃ p : M, E p.val G ∧ Core.satisfies I f (slots P R p (assign v i r)) := by
    refine (realize s φ (assign v i r) (assign w x z) ?_).trans ?_
    · rintro (_|(_|j))
      · exact ⟨nr,vz⟩
      · exact ⟨nd i hi,vi⟩
      · exact hv j
    exact exists_congr fun p => and_congr_right' (hf I (slots P R p (assign v i r))).symm
  obtain ⟨r,nr,vr⟩ := lift s y
  obtain ⟨p,hp,force⟩ := (truth r y nr vr).mp hxy
  obtain ⟨z,k,_⟩ := pairExists I s.zf i p
  have zm := (hm z).mpr ⟨(hb z).mpr ⟨i,hi,p,s.gen.1.1 _ hp,k⟩,r,
    (witnessReal I f P R v z r).mpr ⟨i,p,k,(named s r).mpr nr,force⟩⟩
  obtain ⟨q,hq,h⟩ := hu z zm
  obtain ⟨j,l,kl,nq,fq⟩ := (witnessReal I f P R v z q).mp h
  obtain ⟨rfl,rfl⟩ := (pairEquality I s.zf _ _ _ _ _ _ k kl).mp rfl
  have nm := (named s q).mp nq
  obtain ⟨y',vy',_⟩ := (s.law.2.2.2.2.1 G).1 q.val
  let Y : B := ⟨y',(s.img _).mpr ⟨_,q.property,nm,vy'⟩⟩
  have eq : Y = y := (unique x hx).unique ((truth q Y nm vy').mpr ⟨p,hp,fq⟩) hxy
  exact ⟨q,(he q).mpr ⟨hq,(s.base.1 P q).mpr nq⟩,congrArg Subtype.val eq ▸ vy'⟩

private theorem extensionZF : modelsZF J := by
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists I s.zf
  have h := omegaAcross s.ambient s.zf s.tr s.tw s.sub ho
  intro σ hs
  rcases (memZF σ).mp hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨n,φ,rfl⟩|⟨n,φ,rfl⟩
  · apply (extensionalitySemantics J).mpr
    intro a b iff
    apply Subtype.ext
    apply extSet s.ambient
    intro x
    exact ⟨fun hx => (iff ⟨x,s.tw _ a.property _ hx⟩).mp hx,
      fun hx => (iff ⟨x,s.tw _ b.property _ hx⟩).mpr hx⟩
  · obtain ⟨z,_,hz⟩ := h.1.1
    exact (emptySetSemantics J).mpr ⟨z,hz⟩
  · exact pairs s
  · exact unions s
  · exact powers s
  · exact (infinitySemantics J).mpr ⟨_,h.1⟩
  · apply (foundationSemantics J).mpr
    rintro a ⟨x,hx⟩
    obtain ⟨y,hy,m⟩ := (foundationSemantics E).mp (s.ambient _ (by simp [memZF]))
      a.val ⟨x.val,hx⟩
    exact ⟨⟨y,s.tw _ a.property _ hy⟩,hy,fun i => m i.val⟩
  · exact sep s φ
  · exact repl s φ

open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

omit [Nonempty B] in
/-- For each set in the extension, enumerate a set of names covering
its elements by a ground ordinal. The graph remains a function on
the same ordinal after passage to the extension. -/
private theorem enumerate (ac : Core.satisfies I choiceAx default) (a : B) :
    ∃ k f : B, isOrdSet J k ∧ graphOn J f k ∧
      ∀ x, J x a → ∃ i r : B, graphValue J f i r ∧ val E N G r.val x.val := by
  obtain ⟨d,_,cover⟩ := bound s a
  obtain ⟨k,⟨⟨ok,bij,_⟩,_⟩,_⟩ := cardinalExists I s.zf ac d
  obtain ⟨dk,kd⟩ := sizeInjections s.zf bij
  obtain ⟨f,fn,onto,_⟩ := cantorBernstein I s.zf k d kd dk
  let j (x : M) : B := ⟨x.val,s.sub _ x.property⟩
  have du : Core.Absolute.Down E {x | E x U} := fun x y h m => s.tr y m x h
  have dw : Core.Absolute.Down E {x | E x W} := fun x y h m => s.tw y m x h
  have : Nonempty ↥{x | E x W} := ⟨j k⟩
  have : Nonempty ↥{x | E x U} := ⟨k⟩
  refine ⟨j k,j f,(Core.Absolute.ordIff s.ambient dw (j k)).mpr
      ((Core.Absolute.ordIff s.ambient du k).mp ok),
    (Core.Absolute.graphIff dw (j f) (j k)).mpr ((Core.Absolute.graphIff du f k).mp fn),?_⟩
  intro x hx
  obtain ⟨r,hr,v⟩ := cover x (.inl hx)
  obtain ⟨i,h⟩ := (onto r).mp hr
  exact ⟨j i,j r,(Core.Absolute.valueIff dw (j f) (j i) (j r)).mpr (graphUp s.tr h),v⟩

private theorem choice (ac : Core.satisfies I choiceAx default) (gw : E G W)
    (law : laws J N) (ab : absolute E N W) : Core.satisfies J choiceAx default := by
  have Z := extensionZF s
  apply (choiceSemantics J).mpr
  rintro X F ⟨fn,ne⟩
  obtain ⟨r,hr,_⟩ := existsRange J Z F
  obtain ⟨a,ha⟩ := unionSet Z r
  obtain ⟨k,f,ok,hf,cover⟩ := enumerate s ac a
  let g : B := ⟨G,gw⟩
  let hit (y i x : B) := J x y ∧ ∃ u, graphValue J f i u ∧ val J N g u x
  let sel (i x : B) := J i X ∧ ∃ y, graphValue J F i y ∧ ∃ j, hit y j x ∧
    ∀ l, J l j → ¬ ∃ z, hit y l z
  have spec (i x : B) : instanceRel J (Preservation.selectCode N) ![X,F,f,g] i x ↔
      sel i x := by
    let _ := Core.interpret J
    simp only [instanceRel,Core.satisfies,Preservation.selectCode,Preservation.hit,Core.ball,
      existClause,univClause,Formula.realize_inf,Formula.realize_imp,Formula.realize_not,
      memReal,realEval,oneReal,Option.elim]
    rfl
  have total (i) (hi : J i X) : ∃! x, sel i x := by
    obtain ⟨y,hy,uy⟩ := fn.1.2 i hi
    obtain ⟨x,hx⟩ := ne i hi y hy
    obtain ⟨j,u,hj,hv⟩ := cover x ((ha x).mpr ⟨y,(hr y).mpr ⟨i,hy⟩,hx⟩)
    obtain ⟨d,hd⟩ := cut Z k (fun l => ∃ z, hit y l z)
      (exist (Preservation.hit N (some (some (0 : Fin 3))) (some (some 1))
        (some (some 2)) v1 v0)) ![f,g,y] (by
          intro l
          let _ := Core.interpret J
          simp only [Core.satisfies,Preservation.hit,existClause,Formula.realize_inf,
            memReal,realEval,oneReal,Option.elim]
          rfl)
    have index {l z} (h : hit y l z) : J l k := by
      obtain ⟨_,q,hq,_⟩ := h
      exact (hf.1.1 l).mpr ⟨q,hq⟩
    have jx : hit y j x := ⟨hx,u,hj,(ab.2.2.2.1 g u x).mpr hv⟩
    obtain ⟨b,hb,min⟩ := ok.2.1 d (fun l h => ((hd l).mp h).1)
      ⟨j,(hd j).mpr ⟨index jx,x,jx⟩⟩
    obtain ⟨bk,z,hz⟩ := (hd b).mp hb
    refine ⟨z,⟨hi,y,hy,b,hz,?_⟩,?_⟩
    · rintro l lb ⟨q,hq⟩
      exact min l ((hd l).mpr ⟨index hq,q,hq⟩) lb
    rintro q ⟨_,y',hy',l,hq,least⟩
    cases uy _ hy'
    rcases ok.2.2.2.1 b bk l (index hq) with e|e|e
    · subst l
      obtain ⟨_,v,fv,vq⟩ := hq
      obtain ⟨_,w,fw,wz⟩ := hz
      cases (hf.1.2 _ bk).unique fv fw
      exact ((law.2.2.2.2.1 g).1 _).unique vq wz
    · exact (least b e ⟨z,hz⟩).elim
    exact (min l ((hd l).mpr ⟨index hq,q,hq⟩) e).elim
  obtain ⟨h,⟨graph,vals⟩,_⟩ := exactGraph J Z (Preservation.selectCode N) ![X,F,f,g] X
    (by simp only [spec]; exact total)
  refine ⟨h,graph,?_⟩
  intro i hi y hy
  obtain ⟨x,hx⟩ := (graph.1.1 i).mp hi
  obtain ⟨_,u,hu,_,⟨xu,_⟩,_⟩ := (spec i x).mp ((vals i x).mp hx).2
  exact ⟨x,(fn.1.2 _ hi).unique hu hy ▸ xu,hx⟩

/-- ZFC preservation needs ground choice and the valuation model.
Neither the chain condition nor cardinal arithmetic enters this step. -/
private theorem extensionZFC (codes : uniformCodes.{0} C N)
    (ac : Core.satisfies I choiceAx default) (gw : E G W) :
    ∀ σ ∈ ZFC, Core.satisfies J σ default := by
  obtain ⟨_,hs⟩ := codes
  have zw := extensionZF s
  intro σ hσ
  rcases (memZFC σ).mp hσ with rfl|h
  · have l := ((hs J).2 zw).1
    exact choice s ac gw l
      (((hs E).2 s.ambient).2.2.1 W s.tw
        ((hs J).1.mpr ⟨l,fun a b => (pairExists J zw a b).exists⟩))
  exact zw _ h

end GenericModel

/-- Transfer finite fragments using the constructed iteration in the reflected ground. -/
theorem consistency_conditional
    (ma : MAForcing.ground_type.{0}) (cont : MAContinuum.forced_type.{0}) :
    Specs.JointFoundations.FND02.D03_06.consistency_type := by
  obtain ⟨ψ,hψ,C,N,codes,make⟩ := assembleUniform ma cont
  apply fromFragments hψ
  intro Φ hΦ
  obtain ⟨Δ,hΔ,finish⟩ := finiteExtension hψ Φ hΦ
  apply FirstOrder.Language.Theory.models_sentence_iff.mpr
  intro M
  obtain ⟨D,hd⟩ := Core.Absolute.asMembership M.struc
  have h (σ : L.Sentence) (p : σ ∈ insert GCH ZFC) : Core.satisfies D σ default := by
    unfold Core.satisfies
    rw [← hd]
    exact entailsAt (M := M) _ _ default (FirstOrder.Language.Theory.models_sentence_of_mem p)
  obtain ⟨A,ne,E,agree,o,U,ho,small,tr,neU,ground⟩ :=
    reflectUltrapower D (fun σ p => h σ (.inr p)) (insert GCH ZFC) h
  rw [hd]
  apply (agree (Core.fragmentSentence Φ)).mp
  apply (fragmentSentence_iff E Φ).mpr
  have H (σ) (p : σ ∈ insert GCH ZFC) := (agree σ).mpr (h σ p)
  have Z : modelsZF E := fun τ p => H τ (.inr (.inr p))
  let I := inner E U
  have z : modelsZF I := fun τ p => ground τ (.inr (.inr p))
  obtain ⟨a,b,k,gr,φ,_,f,r,z₀,v,X,L,Q,S,T,F,_,P₀,R₀,B,t₀,c₀,_,pre,cc₀,gt,ck₀,ct₀,mt₀⟩ :=
    make I z (ground _ (.inr (.inl rfl))) (ground _ (.inl rfl))
  obtain ⟨P,R,t,l,c,pos,_,⟨i,hi,il⟩,ck,ct,mt⟩ := jointPoset gr pre cc₀ gt ck₀ ct₀ mt₀
  have ambientPos := forcingUp tr pos
  obtain ⟨G,gen,tg⟩ := internalGeneric Z (H _ (.inr (.inl rfl))) ho small
    ambientPos.1.1 ambientPos.2.1
  obtain ⟨s,hs⟩ := codes
  obtain ⟨law,ev,ab,_⟩ := (hs E).2 Z
  obtain ⟨lawU,_,_,ok⟩ := (hs I).2 z
  have abs := ab U tr ((hs I).1.mpr ⟨lawU,fun x y => (pairExists I z x y).exists⟩)
  obtain ⟨W,img,sub,gw⟩ := internalExtension Z law ev lawU abs ambientPos gen
  have : Nonempty (Elem E W) := ⟨⟨G,gw⟩⟩
  have tw := imageTransitive Z law tr img
  let j (x : Elem E U) : Elem E W := ⟨x.val,sub _ x.property⟩
  let J := inner E W
  have hv := ok P R pos.1.1
  have scene : GenericModel.Scene E U W G P R t C N :=
    ⟨Z,z,tr,tw,sub,law,lawU,abs,pos,hv,gen,img⟩
  have hz := GenericModel.extensionZFC scene ⟨s,hs⟩ (ground _ (.inr (.inl rfl))) gw
  have truthAt {α : Type} (p : Form α) (u : α → Elem E U) (w : α → Elem E W)
      (m : reads E N P.val G u w)
      (forced : forces I C P R Set.univ u (parse p) Fin.elim0 t) :
      Core.satisfies J p w :=
    (parseCorrect J p w Fin.elim0).mp
      ((internalForcingTruth Z z tr law lawU abs pos hv gen img u w m (parse p) Fin.elim0 Fin.elim0
        (fun e => Fin.elim0 e)).mpr ⟨t,tg,forced⟩)
  have hc := truthAt MAContinuum.continuum Empty.elim default (fun e => e.elim) ct
  have cl := (abs.2.1 t l c).mp ck
  have hm := truthAt ψ ![c] ![j l] (by
    intro d
    obtain rfl : d = 0 := Subsingleton.elim _ _
    exact ⟨ev.1 _ _ ambientPos.2.1 _ _ cl,
      (ev.2.2.1 _ _ _ _ ambientPos gen.1).1 _ _ cl⟩) mt
  exact ⟨W,⟨G,gw⟩,finish J (fun σ p => hz σ (hΔ p)) hc (j i) (j l)
    (omegaAcross Z z tr tw sub hi) il.2.2.1 ((hψ J (j l)).mp hm)⟩

end JointFoundations.FND02.D03_06

universe v8_closure_91ce376976f576c9_u0
theorem _root_.«JointFoundations».«FND02».«D03_06».«actual» : _root_.«Specs».«JointFoundations».«FND02».«D03_06».«actual_type».{v8_closure_91ce376976f576c9_u0} :=
  @_root_.«JointFoundations».«FND02».«D03_06».«actual_conditional».{v8_closure_91ce376976f576c9_u0} (@_root_.«JointFoundations».«FND02».«MAForcing».«actual».{v8_closure_91ce376976f576c9_u0}) (@_root_.«JointFoundations».«FND02».«MAContinuum».«actual».{v8_closure_91ce376976f576c9_u0})
theorem _root_.«JointFoundations».«FND02».«D03_06».«consistency» : _root_.«Specs».«JointFoundations».«FND02».«D03_06».«consistency_type» :=
  @_root_.«JointFoundations».«FND02».«D03_06».«consistency_conditional» (@_root_.«JointFoundations».«FND02».«MAForcing».«ground».{0}) (@_root_.«JointFoundations».«FND02».«MAContinuum».«forced».{0})
theorem _root_.«JointFoundations».«FND02».«D03_06».«top» : _root_.«Specs».«JointFoundations».«FND02».«D03_06».«top_type».{v8_closure_91ce376976f576c9_u0} :=
  @_root_.«JointFoundations».«FND02».«D03_06».«top_conditional».{v8_closure_91ce376976f576c9_u0} (@_root_.«JointFoundations».«FND02».«MAForcing».«ground».{v8_closure_91ce376976f576c9_u0}) (@_root_.«JointFoundations».«FND02».«MAContinuum».«forced».{v8_closure_91ce376976f576c9_u0})
