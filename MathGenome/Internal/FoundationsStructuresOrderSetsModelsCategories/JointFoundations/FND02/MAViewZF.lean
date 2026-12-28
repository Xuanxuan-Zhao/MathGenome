import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAViewZF
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ExtensionReplacement
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_03
import Batteries.Tactic.OpenPrivate

universe w
namespace JointFoundations.FND02.MAViewZF
open Core Core.Forcing Core.Names Core.ForcingSyntax Core.Atomic FormulaTruth TruthProof
variable {C : Atomic.Codes}
open FirstOrder FirstOrder.Language NameProof SyntaxProof AtomicProof
open Core.ClassRec HierarchyProof
open private pairReal unfoldName leastRank from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private power memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private separate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private conditionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing
open private hitS hitE facts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private TwoStep.Data.ctx from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.TwoStep
open private Mixing.Context.childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Mixing
open Specs.JointFoundations.FND02 (Params)
variable {A Y : Type w} [Nonempty A] [Nonempty Y] {E : A → A → Prop} {J : Y → Y → Prop}
  {v j : A → Y} {G : Set A} {N : Names.Codes} {U V t x y z : A} {α : Type}

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "up4" i:max => some (some (some (some i)))
set_option maxHeartbeats 1200000

theorem extensional (d : TwoStep.Data E C U V) (s : TwoStep.View E C U V G J v)
    (a b : Y) (h : ∀ y, J y a ↔ J y b) : a = b := by
  obtain ⟨x,nx,rfl⟩ := s.onto a
  obtain ⟨y,ny,rfl⟩ := s.onto b
  have fs : facts E C U V := ⟨d.V.1,conditionSet d.H _ U V,conditionSet d.H _ U V⟩
  have part {i k} (ni : isName E U i) (nk : isName E U k)
      (e : ∀ z, J z (v i) → J z (v k)) :=
    (hitS fs d.ord.2.2 s.gen i k (fun _ _ g =>
      (Mixing.Context.childName (TwoStep.Data.ctx d) ni g).2)).mpr
      (fun z p g pg => (s.memIff (Mixing.Context.childName (TwoStep.Data.ctx d) ni g).1 nk).mp
        (e _ ((s.eval i ni _).mpr ⟨p,pg,z,g,rfl⟩)))
  exact (s.eqIff nx ny).mpr ((hitE d.V.1 d.ord.2.2 s.gen x y).mpr
    ⟨part nx ny (fun z => (h z).mp),part ny nx (fun z => (h z).mpr)⟩)

private def envF (U V p : A) (a : α → A) : Params α → A :=
  fun i => i.elim p (fun j => j.elim U (fun k => k.elim V a))

private theorem formula (C : Atomic.Codes) (φ : Form α) :
    ∃ f : Form (Params α), ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) (U V p : A)
      (a : α → A), Core.satisfies E f (envF U V p a) ↔
        forces E C U V Set.univ a (parse φ) Fin.elim0 p := by
  obtain ⟨f,h⟩ := forcingFormula.{w} C (parse φ) (β := Params α)
    v1 v2 v0 ⊤ (fun i => some (some (some i))) Fin.elim0
  refine ⟨f,?_⟩
  intro A _ E U V p a
  have k := h E (envF U V p a)
  rw [Subsingleton.elim (envF U V p a ∘ (Fin.elim0 : Fin 0 → Params α))
    (Fin.elim0 : Fin 0 → A)] at k
  have un : {x | Core.satisfies E (⊤ : Form (Option (Params α)))
      (fun i => i.elim x (envF U V p a))} = Set.univ := by
    let _ := interpret E
    ext x
    simp [Core.satisfies]
  rw [un] at k
  exact k

private theorem realizes (s : TwoStep.View E C U V G J v) (φ : Form α)
    (a : α → A) (na : ∀ i, isName E U (a i)) :
    Core.satisfies J φ (v ∘ a) ↔ ∃ p ∈ G, forces E C U V Set.univ a (parse φ) Fin.elim0 p := by
  have h := s.sound a Fin.elim0 na (fun i => Fin.elim0 i) (parse φ)
  rw [Subsingleton.elim (v ∘ (Fin.elim0 : Fin 0 → A)) (Fin.elim0 : Fin 0 → Y)] at h
  exact (parseCorrect J φ (v ∘ a) Fin.elim0).symm.trans h

/-- Represent a definable part of the image of a ground set of names.
The output name lies inside a fixed product, independently of the parameters. -/
theorem selectImage (d : TwoStep.Data E C U V) (s : TwoStep.View E C U V G J v)
    {a b : A} (na : ∀ i, E i a → isName E U i) (prod : isProduct E a U b)
    (φ : Form (Option α)) (w : α → Y) :
    ∃ c, setIncl E c b ∧ isName E U c ∧ ∀ y, J y (v c) ↔
      (∃ i, E i a ∧ v i = y) ∧ Core.satisfies J φ (fun i => i.elim y w) := by
  choose u nu eu using fun i => s.onto (w i)
  obtain ⟨f,hf⟩ := formula.{w} C φ
  let e := fun x (i : Option α) => i.elim x u
  let F := fun x p => forces E C U V Set.univ (e x) (parse φ) Fin.elim0 p
  let g : Form (Option (Params (Option α))) := exist (exist (Core.pair v1 v0 v2 ⊓
    Formula.relabel (envF (up4 none) (some (up4 none)) v0 (fun i =>
      i.elim v1 (fun r => some (some (some (some (some (some (some r))))))))) f))
  let z := envF U V U (e U)
  let _ := interpret E
  obtain ⟨c,hc⟩ := separate d.H b z g (fun r => ∃ i p, kuratowski E i p r ∧ F i p) (by
    intro r
    simp only [g,Core.satisfies,existClause,Formula.realize_inf,pairReal,Formula.realize_relabel]
    refine exists_congr fun i => exists_congr fun p => and_congr_right' (Iff.trans ?_ (hf E U V p (e i)))
    unfold Core.satisfies
    apply iff_of_eq
    congr 1
    funext j
    rcases j with _|(_|(_|(_|j))) <;> rfl)
  have entries (i p) : graphValue E c i p ↔ E i a ∧ E p U ∧ F i p := by
    constructor
    · rintro ⟨r,hr,k⟩
      obtain ⟨hb,i',p',k',t⟩ := (hc r).mp hr
      obtain ⟨rfl,rfl⟩ := (pairEquality E d.H _ _ _ _ _ _ k k').mp rfl
      obtain ⟨j,hj,q,hq,k'⟩ := (prod r).mp hb
      obtain ⟨rfl,rfl⟩ := (pairEquality E d.H _ _ _ _ _ _ k k').mp rfl
      exact ⟨hj,hq,t⟩
    · rintro ⟨hi,hp,t⟩
      obtain ⟨r,k,_⟩ := pairExists E d.H i p
      exact ⟨r,(hc r).mpr ⟨(prod r).mpr ⟨i,hi,p,hp,k⟩,i,p,k,t⟩,k⟩
  have sub : setIncl E c b := fun r hr => ((hc r).mp hr).1
  have nc := (unfoldName d.H U c).mpr (by
    intro r hr
    obtain ⟨i,hi,p,hp,k⟩ := (prod r).mp (sub r hr)
    exact ⟨i,na i hi,p,hp,k⟩)
  have read (i) (hi : E i a) : Core.satisfies J φ (fun j => j.elim (v i) w) ↔ ∃ p ∈ G, F i p := by
    rw [show (fun j : Option α => j.elim (v i) w) = v ∘ e i from by
      funext j
      cases j with
      | none => rfl
      | some j => exact (eu j).symm]
    exact realizes s φ _ (by rintro (_|j); exact na i hi; exact nu j)
  refine ⟨c,sub,nc,fun y => (s.eval _ nc y).trans ?_⟩
  constructor
  · rintro ⟨p,pg,i,k,rfl⟩
    obtain ⟨hi,_,t⟩ := (entries i p).mp k
    exact ⟨⟨i,hi,rfl⟩,(read i hi).mpr ⟨p,pg,t⟩⟩
  · rintro ⟨⟨i,hi,rfl⟩,hy⟩
    obtain ⟨p,pg,t⟩ := (read i hi).mp hy
    exact ⟨p,pg,i,(entries i p).mpr ⟨hi,s.gen.1.1 _ pg,t⟩,rfl⟩


variable (d : TwoStep.Data E C U V) (s : TwoStep.View E C U V G J v)
include d s in
omit [Nonempty Y] in
private theorem closure (a : Y) :
    ∃ D, (∀ i, E i D → isName E U i) ∧
      (∃ i, E i D ∧ v i = a) ∧
      ∀ i, E i D → ∀ y, J y (v i) → ∃ z, E z D ∧ v z = y := by
  obtain ⟨x,⟨D,hx,h⟩,rfl⟩ := s.onto a
  have n := fun i hi => show isName E U i from ⟨D,hi,h⟩
  refine ⟨D,n,⟨x,hx,rfl⟩,?_⟩
  intro i hi y hy
  obtain ⟨p,_,z,⟨r,hr,k⟩,rfl⟩ := (s.eval i (n i hi) y).mp hy
  obtain ⟨z',hz,q,_,k'⟩ := h i hi r hr
  obtain ⟨rfl,_⟩ := (pairEquality E d.H _ _ _ _ _ _ k k').mp rfl
  exact ⟨z,hz,rfl⟩

include d s
private theorem bound {D : A} (n : ∀ i, E i D → isName E U i)
    (φ : Form (Option α)) (w : α → Y) (F : Y → Prop)
    (hf : ∀ y, Core.satisfies J φ (fun i => i.elim y w) ↔ F y)
    (hb : ∀ y, F y → ∃ i, E i D ∧ v i = y) :
    ∃ b, ∀ y, J y b ↔ F y := by
  obtain ⟨b,hb',_⟩ := existsProduct E d.H D U
  obtain ⟨c,_,_,hc⟩ := selectImage d s n hb' φ w
  exact ⟨v c,fun y => (hc y).trans ⟨fun h => (hf y).mp h.2,
    fun h => ⟨hb y h,(hf y).mpr h⟩⟩⟩

private theorem sep {m} (φ : Dom m) :
    Core.satisfies J (Core.separation φ) default := by
  apply (separationSemantics J φ).mpr
  intro a w
  obtain ⟨D,n,⟨i,hi,rfl⟩,cl⟩ := closure d s a
  apply bound d s n (Core.mem v0 v1 ⊓ Formula.relabel (Option.map some) φ)
    (fun j : Option (Fin m) => j.elim (v i) w) _ _ (fun y h => cl i hi y h.1)
  intro y
  let _ := interpret J
  simp only [Core.satisfies, Formula.realize_inf,memReal,Option.elim,Formula.realize_relabel]
  apply and_congr_right'
  apply iff_of_eq
  congr 1
  funext j
  cases j <;> rfl

private theorem unions (a : Y) : ∃ b, ∀ y, J y b ↔ ∃ x, J x a ∧ J y x := by
  obtain ⟨D,n,⟨i,hi,rfl⟩,cl⟩ := closure d s a
  apply bound d s n (Core.bex (some 0) (Core.mem v1 v0)) ![v i]
  · intro y
    let _ := interpret J
    simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,Option.elim]
    rfl
  · rintro y ⟨x,hx,hy⟩
    obtain ⟨z,hz,rfl⟩ := cl i hi x hx
    exact cl z hz y hy

private theorem powers (a : Y) : ∃ b, ∀ y, J y b ↔ ∀ x, J x y → J x a := by
  obtain ⟨D,n,⟨i,hi,rfl⟩,cl⟩ := closure d s a
  obtain ⟨b,hb,_⟩ := existsProduct E d.H D U
  obtain ⟨B,hB⟩ := power d.H b
  have nb (c) (hc : E c B) : isName E U c := by
    apply (unfoldName d.H U c).mpr
    intro r hr
    obtain ⟨z,hz,p,hp,k⟩ := (hb r).mp ((hB c).mp hc r hr)
    exact ⟨z,n z hz,p,hp,k⟩
  apply bound d s nb (Core.ball v0 (Core.mem v0 (some (some 0)))) ![v i]
  · intro y
    let _ := interpret J
    simp only [Core.satisfies,Core.ball,univClause,Formula.realize_imp,memReal,Option.elim]
    rfl
  intro y hy
  obtain ⟨c,hc,_,read⟩ := selectImage d s n hb (Core.mem v0 (some 0)) ![y]
  refine ⟨c,(hB c).mpr hc,extensional d s _ _ fun x => (read x).trans ?_⟩
  exact ⟨fun h => h.2,fun h => ⟨cl i hi x (hy x h),h⟩⟩

private theorem imageSet {D : A} (n : ∀ i, E i D → isName E U i) :
    ∃ b, ∀ y, J y b ↔ ∃ i, E i D ∧ v i = y := by
  obtain ⟨b,hb,_⟩ := existsProduct E d.H D U
  obtain ⟨c,_,_,hc⟩ := selectImage d s n (α := Empty) hb ⊤ Empty.elim
  refine ⟨v c,fun y => (hc y).trans ⟨And.left,fun h => ⟨h,?_⟩⟩⟩
  let _ := interpret J
  simp [Core.satisfies]

private theorem pairs (a b : Y) : ∃ c, twoSet J a b c := by
  obtain ⟨x,nx,rfl⟩ := s.onto a
  obtain ⟨y,ny,rfl⟩ := s.onto b
  obtain ⟨D,hD⟩ := (pairingSemantics E).mp (d.H _ (by simp [Core.ZF])) x y
  obtain ⟨c,hc⟩ := imageSet d s (D := D) (by
    intro i hi
    rcases (hD i).mp hi with rfl|rfl
    exact nx
    exact ny)
  refine ⟨c,fun z => (hc z).trans ?_⟩
  simp only [hD]
  grind

open ReplacementProof
open private witness witnessReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ExtensionReplacement
open private closedApp closedReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private nameCode nameReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

omit d s in
private theorem groundCollect (H : modelsZF E) {n} (φ : Rel n) : Collect E φ := by
  intro a w
  obtain ⟨D,hD⟩ := cut H a (fun x => ∃ y, instanceRel E φ w x y) (exist φ) w (by
    intro x
    let _ := interpret E
    simp only [Core.satisfies, existClause, instanceRel])
  obtain ⟨b,hb⟩ := collectionScheme E H φ w D (fun x hx => ((hD x).mp hx).2)
  exact ⟨b,fun x hx h => hb x ((hD x).mpr ⟨hx,h⟩)⟩

private theorem replace {m} (φ : Rel m) :
    Core.satisfies J (Core.replacement φ) default := by
  apply replaceOfCollect J φ (sep d s _)
  intro w a total
  obtain ⟨D,n,⟨i,hi,rfl⟩,cl⟩ := closure d s a
  obtain ⟨b,hb,_⟩ := existsProduct E d.H D U
  choose u nu eu using fun j => s.onto (w j)
  obtain ⟨f,hf⟩ := formula.{w} C φ
  obtain ⟨B,hB⟩ := groundCollect d.H (witness f) b (Fin.cons U (Fin.cons V u))
  obtain ⟨T,hT⟩ := separate d.H B ![U] (closedApp nameCode (some 0) v0) (isName E U) (by
    intro x
    let _ := interpret E
    simp only [Core.satisfies,closedReal,nameReal,Option.elim]
    rfl)
  obtain ⟨c,hc⟩ := imageSet d s (D := T) (fun x hx => ((hT x).mp hx).2)
  refine ⟨c,?_⟩
  intro x hx
  obtain ⟨z,hz,rfl⟩ := cl i hi x hx
  have read (r : A) (nr : isName E U r) :
      instanceRel J φ w (v z) (v r) ↔
        ∃ p ∈ G, Core.satisfies E f (slots U V p (assign u z r)) := by
    have na : ∀ j, isName E U (assign u z r j) := by
      rintro (_|(_|j))
      exact nr
      exact n z hz
      exact nu j
    have e : assign w (v z) (v r) = v ∘ assign u z r := by
      funext j
      rcases j with _|(_|j)
      exact rfl
      exact rfl
      exact (eu j).symm
    change Core.satisfies J φ (assign w (v z) (v r)) ↔ _
    rw [e, realizes s φ _ na]
    exact exists_congr fun p => and_congr_right' (hf E U V p _).symm
  obtain ⟨y,hy⟩ := total _ hx
  obtain ⟨r,nr,rfl⟩ := s.onto y
  obtain ⟨p,pg,hp⟩ := (read r nr).mp hy
  obtain ⟨q,k,_⟩ := pairExists E d.H z p
  obtain ⟨t,ht,kt⟩ := hB q ((hb q).mpr ⟨z,hz,p,s.gen.1.1 p pg,k⟩)
    ⟨r,(witnessReal E f U V u q r).mpr ⟨z,p,k,nr,hp⟩⟩
  obtain ⟨z',p',k',nt,ft⟩ := (witnessReal E f U V u q t).mp kt
  obtain ⟨rfl,rfl⟩ := (pairEquality E d.H _ _ _ _ _ _ k k').mp rfl
  exact ⟨v t,(hc _).mpr ⟨t,(hT t).mpr ⟨ht,nt⟩,rfl⟩,(read t nt).mpr ⟨p,pg,ft⟩⟩

open private atomAt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
open private child childReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicForcing

private def possible (E : A → A → Prop) (C : Atomic.Codes) (U V x p i : A) :=
  ∃ q, E q U ∧ stronger E V q p ∧ test E C.member U V i x q

private def possF (C : Atomic.Codes) (u r x p i : α) : Form α :=
  Core.bex u (Core.eval (some r) v0 (some p) ⊓
    Formula.relabel ![some u,some r,some i,some x,v0] C.member)

omit d s in
private theorem possReal (u r x p i : α) (a : α → A) :
    @Formula.Realize L A (interpret E) α (possF C u r x p i) a ↔
      possible E C (a u) (a r) (a x) (a p) (a i) := by
  let _ := interpret E
  simp only [possF,Core.bex,existClause,Formula.realize_inf,memReal,realEval,atomAt,Option.elim]
  rfl

private def minimalTest (E : A → A → Prop) (C : Atomic.Codes) (U V x D p : A) :=
  (¬ ∃ i, E i D ∧ possible E C U V x p i) ∨
    ∃ i, E i D ∧ test E C.member U V i x p ∧
      ¬ ∃ z, E z D ∧ subname E z i ∧ possible E C U V x p z

omit s in
private theorem minimalDense (x D : A) :
    ∃ B, dense E U V B ∧ ∀ p, E p B → minimalTest E C U V x D p := by
  let _ := interpret E
  let g : Form (Option (Fin 4)) :=
    (Core.bex (some 3) (possF C (some (some 0)) (some (some 1)) (some (some 2)) v1 v0)).not ⊔
    Core.bex (some 3) (Formula.relabel ![some (some 0),some (some 1),v0,some (some 2),v1] C.member ⊓
      (Core.bex (some (some 3)) (child v0 v1 ⊓ possF C (some (some (some 0)))
        (some (some (some 1))) (some (some (some 2))) v2 v0)).not)
  obtain ⟨B,hB⟩ := separate d.H U ![U,V,x,D] g (minimalTest E C U V x D) (by
    intro p
    simp only [g,Core.satisfies,Core.bex,existClause,Formula.realize_inf,Formula.realize_sup,
      Formula.realize_not,memReal,childReal,possReal,atomAt,Option.elim]
    rfl)
  refine ⟨B,⟨fun p hp => ((hB p).mp hp).1,?_⟩,fun p hp => ((hB p).mp hp).2⟩
  intro p hp
  by_cases h : ∃ i, E i D ∧ possible E C U V x p i
  · obtain ⟨T,hT⟩ := separate d.H D ![U,V,x,p]
      (possF C (some 0) (some 1) (some 2) (some 3) v0) (possible E C U V x p) (by
        intro i
        exact possReal _ _ _ _ _ _)
    obtain ⟨i,hi,minimal⟩ := leastRank d.H T (by
      obtain ⟨j,hj⟩ := h
      exact ⟨j,(hT j).mpr hj⟩)
    obtain ⟨id',q,hq,qp,forced⟩ := (hT i).mp hi
    refine ⟨q,(hB q).mpr ⟨hq,.inr ⟨i,id',forced,?_⟩⟩,qp⟩
    rintro ⟨z,hz,sub,r,hr,rq,f⟩
    exact minimal z ((hT z).mpr ⟨hz,r,hr,d.tr hr hq hp rq qp,f⟩) (.inr sub)
  exact ⟨p,(hB p).mpr ⟨hp,.inl h⟩,d.refl hp⟩

private theorem foundation (a : Y) (ha : ∃ y, J y a) :
    ∃ y, J y a ∧ ∀ z, J z y → ¬ J z a := by
  obtain ⟨x,⟨D,hx,h⟩,rfl⟩ := s.onto a
  have n := fun i hi => show isName E U i from ⟨D,hi,h⟩
  have sub (i) (hi : E i D) (y) (hy : J y (v i)) :
      ∃ z, E z D ∧ subname E z i ∧ v z = y := by
    obtain ⟨p,_,z,⟨r,hr,k⟩,rfl⟩ := (s.eval i (n i hi) y).mp hy
    obtain ⟨z',hz,q,_,k'⟩ := h i hi r hr
    obtain ⟨rfl,_⟩ := (pairEquality E d.H _ _ _ _ _ _ k k').mp rfl
    exact ⟨z,hz,⟨p,r,hr,k⟩,rfl⟩
  obtain ⟨B,dense',read⟩ := minimalDense d x D
  obtain ⟨p,pg,hp⟩ := s.gen.2 B dense'
  have pos (i) (hi : E i D) (m : J (v i) (v x)) : possible E C U V x p i := by
    obtain ⟨q,qg,f⟩ := (s.memIff (n i hi) (n x hx)).mp m
    obtain ⟨r,rg,rp,rq⟩ := s.gen.1.2.2.2 p pg q qg
    have hr := s.gen.1.1 r rg
    exact ⟨r,hr,rp,d.down (s.gen.1.1 q qg) hr rq f⟩
  rcases read p hp with no|⟨i,hi,f,minimal⟩
  · obtain ⟨y,hy⟩ := ha
    obtain ⟨z,hz,_,rfl⟩ := sub x hx y hy
    exact (no ⟨z,hz,pos z hz hy⟩).elim
  refine ⟨v i,(s.memIff (n i hi) (n x hx)).mpr ⟨p,pg,f⟩,?_⟩
  intro y hy m
  obtain ⟨z,hz,k,rfl⟩ := sub i hi y hy
  exact minimal ⟨z,hz,k,pos z hz m⟩

omit d s in
theorem extension : Specs.JointFoundations.FND02.MAViewZF.extension_type.{w} := by
  intro A Y _ _ _ E J C N o l k H U V t pre _top _cc G v j gen onto ev sound _inj emb _check
  have d : TwoStep.Data E C U V := ⟨H.zf,H.ac,pre,H.valid U V pre⟩
  have s : TwoStep.View E C U V G J v := ⟨gen,onto,ev,sound⟩
  have up (x y) (h : E x y) : J (j x) (j y) := (emb y _).mpr ⟨x,h,rfl⟩
  have emptyUp (x) (h : ∀ y, ¬ E y x) : ∀ y, ¬ J y (j x) := by
    intro y hy
    obtain ⟨z,hz,_⟩ := (emb x y).mp hy
    exact h z hz
  intro σ hσ
  rcases (memZF σ).mp hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨_,φ,rfl⟩|⟨_,φ,rfl⟩
  · exact (extensionalitySemantics J).mpr (extensional d s)
  · obtain ⟨x,hx⟩ := (emptySetSemantics E).mp (H.zf _ (by simp [Core.ZF]))
    exact (emptySetSemantics J).mpr ⟨j x,emptyUp x hx⟩
  · exact (pairingSemantics J).mpr (pairs d s)
  · exact (unionSemantics J).mpr (unions d s)
  · exact (powerSetSemantics J).mpr (powers d s)
  · obtain ⟨a,⟨e,he,empty⟩,succ⟩ := (infinitySemantics E).mp (H.zf _ (by simp [Core.ZF]))
    refine (infinitySemantics J).mpr ⟨j a,⟨j e,up _ _ he,emptyUp e empty⟩,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (emb a y).mp hy
    obtain ⟨b,hb,step⟩ := succ x hx
    refine ⟨j b,up _ _ hb,fun z => ?_⟩
    rw [emb,emb]
    simp only [step]
    grind
  · exact (foundationSemantics J).mpr (foundation d s)
  · exact sep d s φ
  · exact replace d s φ

end JointFoundations.FND02.MAViewZF
