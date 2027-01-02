import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvenImages
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalFixation
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalLiftTests
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ResponseTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09c5

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalEvenImages
open TypeRecords LiftData ResponseTree D01_09e1 D01_09c2 D01_09c5 PreExtender
open InternalIteration InternalOddRound InternalEvenRound
universe u
variable {M N : Type u} [Nonempty M] [Nonempty N] {W : World M} {P : Data M}
  {A c a n s T L R Γ q G c' o g u₀ κ r J w τ e C K y : M}

set_option maxHeartbeats 3000000
open private realOmegaSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.MeasurableSize

theorem stageFacts (h : assumptions W P A) (f : InternalIteration.Finite W.r P.ω c a) :
    InternalStages.Result W.r P.ω c a :=
  InternalStages.stages W.r (zfc h) _ (omega h) _ _ (.inl f.1) f.2

theorem endpoint (h : assumptions W P A) (f : InternalIteration.Finite W.r P.ω c a) :
    Node W.r P.ω c a := InternalFixation.nodeOfLe (zf h) f (.inr rfl)

theorem modelsAt (h : assumptions W P A) (f : InternalIteration.Finite W.r P.ω c a) :
    ModelsAt W P c a := by
  intro U _ rel
  rw [show U.r = fun x y => W.r x.val y.val from funext fun x => funext fun y => propext (rel x y)]
  exact ((stageFacts h f).models _ (endpoint h f)).2.2

theorem inclusion (h : assumptions W P A) (f : InternalIteration.Finite W.r P.ω c a)
    {U : World (Carrier W P c a)} [Nonempty (Carrier W P c a)] (rel : ∀ x y, U.r x y ↔ W.r x.val y.val) :
    TypeArchive.Inclusion U W (Function.Embedding.subtype _) := by
  refine ⟨fun _ p => modelsAt h f U rel _ (.inr p),zf h,?_⟩
  intro x z
  exact ⟨fun hz => ⟨⟨z,((stageFacts h f).models _ (endpoint h f)).2.1 _ _ hz x.property⟩,
    (rel _ _).mpr hz,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact (rel _ _).mp hy⟩

theorem fixFacts (h : assumptions W P A) (f : InternalIteration.Finite W.r P.ω c a)
    (b : Bounds W P c a) : InternalFixation.Result W.r P.ω c a P.δ P.θ := by
  have d := h.2.2.2.2.2.2.2.2.2
  exact InternalFixation.fixed W.r (zfc h) _ (omega h) _ _ f _ _ h.1
    (ord d.2.2.1) d.2.2.2.1 b

theorem omegaTheta (h : assumptions W P A) : W.r P.ω P.θ := by
  have d := h.2.2.2.2.2.2.2.2.2
  obtain ⟨v,hv,lt⟩ := d.1.2
  have vv := (realOmegaSet (E := W.r) () (fun _ => v)).mp hv
  have eq : P.ω = v := setExt (zf h) fun x =>
    ⟨(omega h).2 v vv.1 x,vv.2 _ (omega h).1 x⟩
  rw [eq]
  exact (ord d.2.2.1).1 _ d.2.2.2.2.1 _ lt

theorem rootLow (h : assumptions W P A) (f : InternalIteration.Finite W.r P.ω c a)
    (b : Bounds W P c a) {x : M} (small : inV W x P.θ ∨ x = P.θ)
    (i : M) (ni : Node W.r P.ω c i) : ImageAt W P c i x x := by
  have d := h.2.2.2.2.2.2.2.2.2
  obtain ⟨v,ov,sv,tv⟩ := nextOrd (zf h) d.2.2.1
  have sm : inV W x v := small.elim (inVMono (zf h) ov tv)
    (fun e => e.symm ▸ ordinalInV (zf h) ov tv)
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r (zf h) Fin.elim0
  obtain ⟨K,hK⟩ := (V.2.2.1 v (ord ov)).exists
  obtain ⟨z,hz⟩ := (V.1.1 x).exists
  exact (fixFacts h f b).root _ W.zero _ ni x z ⟨_,V.1,fun i j => drel r i j,hz⟩
    ((sv z).mp (((V.2.2.2.1 _ _ hK).2.2.2.2.2 x z hz).mp ((inVIff (zf h) V hK x).mp sm)))

theorem rootMap (h : assumptions W P A) (f : InternalIteration.Finite W.r P.ω c a)
    (b : Bounds W P c a) (U : World (Carrier W P c a)) [Nonempty (Carrier W P c a)]
    (rel : ∀ x y, U.r x y ↔ W.r x.val y.val) :
    ∃ j : M → Carrier W P c a, SetTheory.elementary W.r U.r j ∧
      (∀ x y, ImageAt W P c a x y.val ↔ j x = y) ∧
      (j P.δ).val = P.δ ∧ (j P.θ).val = P.θ ∧ (j P.ω).val = P.ω ∧
      setIncl W.r P.X (j P.X).val := by
  have st := stageFacts h f
  have na := endpoint h f
  have anc := InternalFixation.fromZero (zf h) f st W.zero na
  obtain ⟨w,j,el,mj⟩ := InternalFixation.rootElementary st W.zero anc
  have fix (x : M) (hx : ImageAt W P c a x x) : (j x).val = x :=
    ((st.evaluated _ na).total _ _ (.inr rfl) anc x (st.root _ W.zero x)).unique
      ((mj x _).mpr rfl) hx
  have d := h.2.2.2.2.2.2.2.2.2
  have low := fun x hx => fix x (rootLow h f b hx a na)
  refine ⟨j,?_,mj,fix _ ((fixFacts h f b).delta _ _ anc),low _ (.inr rfl),
    low _ (.inl (ordinalInV (zf h) d.2.2.1 (omegaTheta h))),?_⟩
  · rw [show U.r = fun x y => W.r x.val y.val from funext fun x => funext fun y => propext (rel x y)]
    exact el
  intro x hx
  obtain ⟨l,lt,sm,_⟩ := d.2.2.2.2.2.2
  have fx := low x (.inl (down (zf h) (inVMono (zf h) d.2.2.1 lt sm) hx))
  have mem : W.r (j x).val (j P.X).val :=
    (el (Core.mem (0 : Fin 2) 1) ![x,P.X]).mp hx
  rwa [fx] at mem


namespace Formulas
open D01_09c2.Uniform
variable {α : Type}

local macro "atoms" : tactic =>
  `(tactic| first
    | refine Uniform.mem _ _
    | refine Uniform.eq _ _
    | refine gv _ _ _
    | refine graph _ _
    | refine Uniform.ord _
    | refine level _ _
    | refine natural _
    | refine domain _
    | refine inaccessible _
    | refine vec _ _
    | refine get _ _ _
    | refine inj _ _ _
    | refine teq ?_ ?_
    | refine tmem ?_ ?_
    | refine Uniform.var _
    | refine numeral _
    | apply Uniform.tpair
    | apply U.all
    | apply U.ex
    | apply U.and
    | apply U.or
    | apply U.iff
    | apply U.neg
    | apply U.imp)

theorem slotTerm (n k p t v y : α) : U.{u} (fun W s =>
    Internal.term W false (Internal.free W (s n) (s k) (some (s p)) none) (s t) (s v) (s y)) := by
  unfold Internal.term Internal.derive Internal.free
  dsimp only [Option.elim, Bool.false_eq_true, ite_false, ite_true]
  repeat' atoms

theorem slotAtom (n k p t a b : α) : U.{u} (fun W s =>
    Internal.atom W (Internal.term W false (Internal.free W (s n) (s k) (some (s p)) none) (s t)) (s a) (s b)) := by
  unfold Internal.atom Internal.args
  repeat' first | refine slotTerm _ _ _ _ _ _ | atoms

theorem slotRename (n k p a b : α) : U.{u} (fun W s =>
    Internal.rename W (s n) (s k) (some (s p)) none (s a) (s b)) := by
  unfold Internal.rename Internal.derive
  dsimp only
  repeat' first | refine slotAtom _ _ _ _ _ _ | atoms

theorem slots (n m p k b d : α) : U.{u} (fun W s =>
    {c | W.r c (s d)} = Internal.slots W (s n) (s m) (s p) (s k) (s b)) := by
  simp only [Set.ext_iff,Internal.slots,Set.mem_setOf_eq]
  repeat' first | refine slotRename _ _ _ _ _ | atoms

theorem succ (n m : α) : U.{u} (fun W s => Internal.Succ W (s n) (s m)) := by
  unfold Internal.Succ
  repeat' atoms

theorem initial (n m p : α) : U.{u} (fun W s => initialSlots W (s n) (s m) (s p)) := by
  unfold initialSlots
  repeat' atoms

theorem uFlat (m k b l z : α) : U.{u} (fun W s => flat W (s m) (s k) (s b) (s l) (s z)) := by
  unfold flat
  repeat' first | refine slots _ _ _ _ _ _ | refine initial _ _ _ | refine succ _ _ | atoms

theorem uGraphVal (f i : α) {g : ∀ {M : Type u}, World M → (α → M) → M} (h : Uniform.T g) :
    U (fun W s => graphValue W.r (s f) (s i) (g W s)) := by
  have t : U.{u} (fun W s => ∃ x, x = g W s ∧ graphValue W.r (s f) (s i) x) := by
    apply U.ex
    exact (h some none).and (gv (some f) (some i) none)
  exact t.congr fun _ _ _ => by simp

theorem packed (J Q m k b : α) : U.{u} (fun W s =>
    graphValue W.r (s J) (s Q) (Internal.pack W (s m) (s k) (s b))) :=
  by unfold Internal.pack; refine uGraphVal _ _ ?_; repeat' atoms

theorem move {V : World N} {j : M → N} (Z : SetTheory.models W.r Core.ZFC)
    (Y : SetTheory.models V.r Core.ZFC) (el : SetTheory.elementary W.r V.r j)
    {n : ℕ} {B : Family.{u} (Fin n)} (h : U B) (s : Fin n → M) :
    B W s ↔ B V (j ∘ s) := by
  obtain ⟨φ,hφ⟩ := h
  exact (hφ W Z s).symm.trans ((el φ s).trans (hφ V Y _))
end Formulas

theorem across (h : assumptions W P A) (f : InternalIteration.Finite W.r P.ω C e)
    (anc : Ancestor W.r P.ω C a e)
    (same : ∀ x, InternalIteration.Domain W.r P.ω c a x ↔ InternalIteration.Domain W.r P.ω C a x)
    {U : World (Carrier W P c a)} {V : World (Carrier W P C e)}
    [Nonempty (Carrier W P c a)] [Nonempty (Carrier W P C e)]
    (ru : ∀ x y, U.r x y ↔ W.r x.val y.val) (rv : ∀ x y, V.r x y ↔ W.r x.val y.val) :
    ∃ j : Carrier W P c a → Carrier W P C e, SetTheory.elementary U.r V.r j ∧
      ∀ x y, Map W.r P.ω C a e x.val y.val ↔ j x = y := by
  obtain ⟨s,t,g,mg,el⟩ := (stageFacts h f).elementary _ _ anc
  let i : Carrier W P c a ≃ Carrier W P C a :=
    ⟨fun x => ⟨_,(same _).mp x.property⟩,fun x => ⟨_,(same _).mpr x.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  refine ⟨g ∘ i,?_,fun x y => mg (i x) y⟩
  rw [show U.r = fun x y => W.r x.val y.val from funext fun x => funext fun y => propext (ru x y),
      show V.r = fun x y => W.r x.val y.val from funext fun x => funext fun y => propext (rv x y)]
  let _ := Core.interpret (fun x y : Carrier W P c a => W.r x.val y.val)
  let _ := Core.interpret (fun x y : Carrier W P C a => W.r x.val y.val)
  let iso : FirstOrder.Language.Equiv JointFoundations.FND02.L (Carrier W P c a) (Carrier W P C a) :=
    { toEquiv := i
      map_fun' := fun f => nomatch f
      map_rel' := fun _ _ => Iff.rfl }
  intro n φ v
  exact (FirstOrder.Language.StrongHomClass.realize_formula iso φ (v := v)).symm.trans
    (el φ (i ∘ v))

theorem recompute (h : assumptions W P A) (pre : Prefix W P T L R Γ n s c a q G)
    (ext : Extension W P T L Γ n s c a q G c' o g u₀ κ r)
    (sw : Switch W P c' o L J u₀ κ r w τ)
    (oe : Next W.r o e) (same : InternalEvaluation.Same W.r c' C o)
    (fin : InternalIteration.Finite W.r P.ω C e) (bd : Bounds W P C e)
    (mq : Map W.r P.ω C a e q q) (mk : Map W.r P.ω C a e κ K)
    (mr : Map W.r P.ω C a e r y) : Recomputed W P C e Γ q K y w := by
  intro V _ rv H _ l m k z ek ez lm hw
  obtain ⟨t,d,pw⟩ := hw
  obtain ⟨i,v,t₀,pos,ask,_⟩ := ext.2.2.2.2.2.2
  obtain ⟨U,ne,ru,_,_,B,Q,I,l₀,m₀,b,k₀,z₀,im,eqQ,ei,il,lm₀,ek₀,gv,pu,fl,ez₀,_⟩ := ask
  obtain ⟨D,nd,rd,_,_,_,_,_,_,_,_,_,_,m₁,_,_,_,b₁,d₁,k₁,_,t₁,
    _,_,_,_,_,_,_,_,_,_,_,pu₁,pw₁,_⟩ := sw
  have fa := pre.2.2.2.1
  have fo := ext.2.2.2.1
  have zu := modelsAt h fa U ru
  have zv := modelsAt h fin V rv
  have iu := inclusion h fa ru
  have tu := InternalRecordTests.transfer iu
  have td := InternalRecordTests.transfer (inclusion h fo rd)
  have tv := InternalRecordTests.transfer (inclusion h fin rv)
  have eu : Internal.pack W m₀.val k₀.val b.val = Internal.pack W m₁.val k₁.val b₁.val :=
    (tu.pack _ _ _).symm.trans (pu.trans (pu₁.symm.trans (td.pack _ _ _)))
  have ew : Internal.pack W m₁.val t₁.val d₁.val = Internal.pack W m.val t.val d.val :=
    (td.pack _ _ _).symm.trans (pw₁.trans (pw.symm.trans (tv.pack _ _ _)))
  simp only [Internal.pack,pairEq] at eu ew
  have em := eu.2.1.trans ew.2.1
  have hi : W.r I.val P.ω := ei.symm ▸ pos.2.2.1
  have hm : W.r m₀.val P.ω := succNat h (succNat h hi ((InternalRecordTests.succ iu _ _).mp il))
    ((InternalRecordTests.succ iu _ _).mp lm₀)
  have sm : inV W m₀.val P.θ := ordinalInV (zf h) h.2.2.2.2.2.2.2.2.2.2.2.1
    ((ord h.2.2.2.2.2.2.2.2.2.2.2.1).1 _ (omegaTheta h) _ hm)
  have st := stageFacts h fin
  have mm := InternalFixation.between (zfc h) fin st W.zero (rootLow h fin bd (.inl sm)) mq.1
  have ao := (ext.1 a).mpr (.inr rfl)
  have no := InternalFixation.nodeOfLe (zf h) fin (.inl ((oe o).mpr (.inr rfl)))
  have stab := (st.stable o no c' (fun i hi x => (same i hi x).symm)).1
  have sa := ext.2.2.1.1 a (.inr rfl)
  have sb := stab.1 a (.inl ao)
  obtain ⟨j,el,mj⟩ := across h fin mq.1 (fun x => (sa.1 x).trans (sb.1 x).symm) ru rv
  have jm : j m₀ = m := (mj _ _).mp (by rw [← em]; exact mm)
  have jk : j k₀ = k := (mj _ _).mp (by rw [ek₀,ek]; exact mk)
  have jz : j z₀ = z := (mj _ _).mp (by rw [ez₀,ez]; exact mr)
  have jq : (j Q).val = q := by
    have mQ := (mj Q (j Q)).mpr rfl
    rw [eqQ] at mQ
    exact ((st.evaluated _ mq.1.2.1).total _ _ (.inr rfl) mq.1 q
      (eqQ ▸ (sb.1 Q.val).mpr ((sa.1 Q.val).mp Q.property))).unique mQ mq
  have im' := (sb.2.2 _ im.1.2.2.1).2 Γ B.val |>.mpr
    (((sa.2.2 _ im.1.2.2.1).2 Γ B.val).mp im)
  have image := ((st.evaluated _ mq.1.2.1).compose _ _ _ (.inr rfl) im'.1 mq.1 Γ (j B).val).mpr
    ⟨_,im',(mj B _).mpr rfl⟩
  have fg : graphValue V.r (j B) (j Q) (Internal.pack V (j m₀) (j k₀) (j b)) :=
    (Formulas.move zu zv el (Formulas.packed (0 : Fin 5) 1 2 3 4) ![B,Q,m₀,k₀,b]).mp gv
  have ff : flat V (j m₀) (j k₀) (j b) (j l₀) (j z₀) :=
    (Formulas.move zu zv el (Formulas.uFlat (0 : Fin 5) 1 2 3 4) ![m₀,k₀,b,l₀,z₀]).mp fl
  rw [jm,jk] at fg ff
  rw [jz,uniquePred (fun _ p => zv _ (.inr p)) ff.1 lm] at ff
  obtain ⟨f,_,_,ed,et,_⟩ := rootMap h fin bd V rv
  exact ⟨⟨f P.ω,f P.δ,f P.X,f P.Y,f P.γ,f P.δPlus,f P.S,f P.μ,f P.χ,f P.θ⟩,
    j B,j Q,j b,ed,et,image,jq,fg,ff⟩

section Uniqueness
open JointFoundations.FND02.Reflection
variable {H G₀ : {B // Hierarchy W B}}

def equivalentStage (W : World M) (H G : Stage M) : Prop :=
  (∀ n m p c d x, Internal.L W H n m p c d x ↔ Internal.L W G n m p c d x) ∧
  ∀ n d k x, Internal.D W H n d k x ↔ Internal.D W G n d k x

theorem holdsAgree {S B : Stage M} (h : equivalentStage W S B) {F : M → M → Prop}
    {a b} (ab : Internal.atom W F a b) :
    Internal.holds W S b ↔ Internal.holds W B b := by
  rcases ab with ⟨_,rfl⟩|⟨t,v,w,y,z,tag,_,_,_,rfl⟩|
    ⟨i,j,p,v,w,x,y,z,u,_,_,_,_,_,rfl⟩|⟨i,v,w,x,y,z,u,_,_,_,_,_,rfl⟩
  · simp [Internal.holds,zero_ne_pair]
  · rcases tag with rfl|rfl|rfl <;> simp [Internal.holds,pairEq,numEq]
  · simpa [Internal.holds,pairEq,numEq,Internal.L] using h.1 i j p y z u
  · simpa [Internal.holds,pairEq,numEq,Internal.D] using h.2 i y z u

theorem truthAgree {S B : Stage M} (h : equivalentStage W S B) (η n κ δ x c : M) :
    Internal.truth W S η n κ δ x c ↔ Internal.truth W B η n κ δ x c := by
  unfold Internal.truth Internal.derive
  dsimp only
  apply exists_congr
  intro g
  refine and_congr_right fun _ => forall_congr' fun s => forall_congr' fun a =>
    forall_congr' fun z => imp_congr_right fun _ => or_congr ?_ Iff.rfl
  apply exists_congr
  intro b
  exact and_congr_right fun ab => by rw [holdsAgree h ab]

theorem stageFormula {α : Type} (η : α) (φ ψ : TupleForm 3) :
    Uniform.U.{u} (fun W s => ∀ l d l' d',
      (letI : Nonempty _ := ⟨s η⟩
       Core.satisfies W.r φ ![s η,l,d] → Core.satisfies W.r ψ ![s η,l',d'] →
       equivalentStage W ⟨l,d⟩ ⟨l',d'⟩)) := by
  have sat {β : Type} (p : TupleForm 3) (i j k : β) :
      Uniform.U.{u} (fun W s => letI : Nonempty _ := ⟨s i⟩
                                Core.satisfies W.r p ![s i,s j,s k]) := by
    refine ⟨FirstOrder.Language.Formula.relabel ![i,j,k] p,?_⟩
    intro M _ W Z s
    let _ := Core.interpret W.r
    refine FirstOrder.Language.Formula.realize_relabel.trans ?_
    apply iff_of_eq
    change Core.satisfies W.r p _ = Core.satisfies W.r p _
    congr 1
    funext r
    fin_cases r <;> rfl
  unfold equivalentStage Internal.L Internal.D
  repeat' first | refine sat _ _ _ _ | refine Uniform.tmem ?_ ?_ | refine Uniform.var _
                | apply Uniform.tpair | apply Uniform.U.all | apply Uniform.U.imp
                | apply Uniform.U.iff | apply Uniform.U.and

theorem stageUnique (Z : SetTheory.models W.r Core.ZFC) (h : Defined W H) (g : Defined W G₀) :
    ∀ η, IsOrdinal W.r η → equivalentStage W (H.val η) (G₀.val η) := by
  have F : modelsZF W.r := fun _ p => Z _ (.inr p)
  refine setInduction F ?_ ?_
  · obtain ⟨φ,hφ⟩ := h
    obtain ⟨ψ,hψ⟩ := g
    obtain ⟨p,hp⟩ := (Uniform.ord.{u} ()).imp (stageFormula () φ ψ)
    refine ⟨Unit,inferInstance,p,Sum.inl,?_⟩
    intro s
    refine (hp W Z s).trans (imp_congr_right fun o => ?_)
    constructor
    · exact fun k => k _ _ _ _ ((hφ _ o _ _).mpr ⟨rfl,rfl⟩) ((hψ _ o _ _).mpr ⟨rfl,rfl⟩)
    intro k l d l' d' hl hl'
    obtain ⟨rfl,rfl⟩ := (hφ _ o _ _).mp hl
    obtain ⟨rfl,rfl⟩ := (hψ _ o _ _).mp hl'
    exact k
  intro η ih o
  have ct (ν) (hv : W.r ν η) (n k δ x) :
      Internal.completeType W H.val ν n k δ x = Internal.completeType W G₀.val ν n k δ x :=
    Set.ext fun c => and_congr Iff.rfl (truthAgree (ih ν hv (asOrd.mpr (ordMember (ord o) hv))) _ _ _ _ _ _)
  constructor
  · intro n m p c d x
    rw [(H.property η o).1,(G₀.property η o).1]
    unfold Internal.LowerClause Internal.Realizes
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))))
    refine exists_congr fun ν => exists_congr fun τ => exists_congr fun b => exists_congr fun z => and_congr_right fun hv => ?_
    rw [ct ν hv]
  intro n d k x
  rw [(H.property η o).2,(G₀.property η o).2]
  unfold Internal.ElasticClause Internal.Realizes
  have cs (ν) (s : Internal.Succ W ν η) := ct ν ((s ν).mpr (.inr rfl))
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun ν => and_congr_right fun s => ?_)))
  simp only [cs ν s]
end Uniqueness

namespace Formulas
open FirstOrder.Language D01_09c2.Uniform
variable {α : Type}

abbrev Predicate (α : Type) := ∀ {M : Type u} [Nonempty M] (W : World M),
  {B // Hierarchy W B} → (α → M) → Prop

def E (P : Predicate.{u} α) : Prop :=
  ∃ φ : Form α, ∀ {M : Type u} [Nonempty M] (W : World M) (H : {B // Hierarchy W B}),
    SetTheory.models W.r Core.ZFC → Defined W H → ∀ s, Core.satisfies W.r φ s ↔ P W H s

variable {B D : Predicate.{u} α}
theorem lift {P : Family.{u} α} (h : U P) : E (fun W _ s => P W s) := by
  obtain ⟨φ,hφ⟩ := h
  exact ⟨φ,fun W _ Z _ => hφ W Z⟩

theorem E.and (a : E B) (b : E D) : E (fun W H s => B W H s ∧ D W H s) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  refine ⟨p ⊓ q,?_⟩
  intro M _ W H Z h s
  let _ := Core.interpret W.r
  exact Formula.realize_inf.trans (and_congr (hp W H Z h s) (hq W H Z h s))

theorem E.imp (a : E B) (b : E D) : E (fun W H s => B W H s → D W H s) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  refine ⟨p.imp q,?_⟩
  intro M _ W H Z h s
  let _ := Core.interpret W.r
  exact Formula.realize_imp.trans (imp_congr (hp W H Z h s) (hq W H Z h s))

theorem E.iff (a : E B) (b : E D) : E (fun W H s => B W H s ↔ D W H s) := by
  obtain ⟨p,hp⟩ := (a.imp b).and (b.imp a)
  exact ⟨p,fun W H Z h s => (hp W H Z h s).trans iff_iff_implies_and_implies.symm⟩

theorem E.neg (a : E B) : E (fun W H s => ¬ B W H s) := by
  obtain ⟨p,hp⟩ := a
  refine ⟨p.not,?_⟩
  intro M _ W H Z h s
  let _ := Core.interpret W.r
  exact Formula.realize_not.trans (not_congr (hp W H Z h s))

theorem E.or (a : E B) (b : E D) : E (fun W H s => B W H s ∨ D W H s) := by
  obtain ⟨p,hp⟩ := (a.neg.and b.neg).neg
  exact ⟨p,fun W H Z h s => (hp W H Z h s).trans (by tauto)⟩

variable {F : ∀ {M : Type u} [Nonempty M] (W : World M), {B // Hierarchy W B} → (α → M) → M → Prop}
theorem E.ex (a : E (fun W H (s : Option α → _) => F W H (s ∘ some) (s none))) :
    E (fun W H s => ∃ x, F W H s x) := by
  obtain ⟨p,hp⟩ := a
  refine ⟨Core.exist p,?_⟩
  intro M _ W H Z h s
  let _ := Core.interpret W.r
  exact (existClause _ _).trans (exists_congr fun x => hp W H Z h (fun i => i.elim x s))

theorem E.all (a : E (fun W H (s : Option α → _) => F W H (s ∘ some) (s none))) :
    E (fun W H s => ∀ x, F W H s x) := by
  obtain ⟨p,hp⟩ := a
  refine ⟨Core.univ p,?_⟩
  intro M _ W H Z h s
  let _ := Core.interpret W.r
  exact (univClause _ _).trans (forall_congr' fun x => hp W H Z h (fun i => i.elim x s))

theorem real (η δ n x k b : α) : E.{u} (fun W H s =>
    Internal.Realizes W H.val (s η) (s δ) (s n) (s x) (s k) (s b)) := by
  obtain ⟨φ,hφ⟩ := D01_09c2.uniform.{u}
  have sat {β : Type} (i j k : β) : E.{u} (fun W _ s => Core.satisfies W.r φ ![s i,s j,s k]) := by
    refine ⟨Formula.relabel ![i,j,k] φ,?_⟩
    intro M _ W H Z h s
    let _ := Core.interpret W.r
    refine Formula.realize_relabel.trans ?_
    apply iff_of_eq
    change Core.satisfies W.r φ _ = Core.satisfies W.r φ _
    congr 1
    funext r
    fin_cases r <;> rfl
  have aux : E.{u} (fun W _ s => ∃ l d, Core.satisfies W.r φ ![s η,l,d] ∧
      Uniform.Real W l d (s η) (s δ) (s n) (s x) (s k) (s b)) := by
    apply E.ex
    apply E.ex
    apply E.and
    · exact sat _ _ _
    exact lift (uReal _ _ _ _ _ _ _ _)
  obtain ⟨p,hp⟩ := aux
  refine ⟨p,?_⟩
  intro M _ W H Z h s
  obtain ⟨A,ha,da⟩ := hφ W Z
  have agree (o : IsOrdinal W.r (s η)) :
      Internal.Realizes W A (s η) (s δ) (s n) (s x) (s k) (s b) ↔
      Internal.Realizes W H.val (s η) (s δ) (s n) (s x) (s k) (s b) := by
    have eq := stageUnique (G₀ := H) (H := ⟨A,ha⟩) Z ⟨φ,da⟩ h _ o
    unfold Internal.Realizes Internal.completeType
    simp only [truthAgree eq]
  refine (hp W H Z h s).trans ?_
  constructor
  · rintro ⟨l,d,hld,r⟩
    obtain ⟨rfl,rfl⟩ := (da _ r.2.2.1.1 _ _).mp hld
    exact (agree r.2.2.1.1).mp ((real_iff (A := A) (η := s η) (L := (A (s η)).lower)
      (D := (A (s η)).elastic) rfl).mp r)
  intro r
  exact ⟨_,_,(da _ r.2.2.1.1 _ _).mpr ⟨rfl,rfl⟩,(real_iff (A := A) (η := s η)
    (L := (A (s η)).lower) (D := (A (s η)).elastic) rfl).mpr ((agree r.2.2.1.1).mpr r)⟩

theorem E.move {V : World N} {j : M → N} {H : {B // Hierarchy W B}} {G : {B // Hierarchy V B}}
    (Z : SetTheory.models W.r Core.ZFC) (Y : SetTheory.models V.r Core.ZFC)
    (h : Defined W H) (g : Defined V G) (el : SetTheory.elementary W.r V.r j)
    {n : ℕ} {B : Predicate.{u} (Fin n)} (b : E B) (s : Fin n → M) :
    B W H s ↔ B V G (j ∘ s) := by
  obtain ⟨φ,hφ⟩ := b
  exact (hφ W H Z h s).symm.trans ((el φ s).trans (hφ V G Y g _))

local macro "basicE" : tactic =>
  `(tactic| first
    | refine lift (Uniform.mem _ _)
    | refine lift (Uniform.eq _ _)
    | refine lift (Uniform.gv _ _ _)
    | refine lift (Uniform.graph _ _)
    | refine lift (Uniform.ord _)
    | refine lift (Uniform.level _ _)
    | refine lift (Uniform.domain _)
    | refine lift (Uniform.natural _)
    | refine lift (Uniform.inaccessible _)
    | refine lift (Uniform.vec _ _)
    | refine lift (Uniform.inj _ _ _)
    | refine lift (Uniform.get _ _ _)
    | refine lift (Uniform.tupleOK _ _ _)
    | refine lift (Uniform.matching _ _ _ _)
    | refine lift (succ _ _)
    | refine lift (initial _ _ _)
    | refine lift (slots _ _ _ _ _ _)
    | refine real _ _ _ _ _ _
    | apply E.all
    | apply E.ex
    | apply E.and
    | apply E.or
    | apply E.iff
    | apply E.neg
    | apply E.imp)

theorem exceeds (d n m p t a k b : α) : E.{u} (fun W H s =>
    Internal.Exceeds W H (s d) (s n) (s m) (s p) (s t) (s a) (s k) (s b)) := by
  unfold Internal.Exceeds
  repeat' basicE

theorem tops (d b L J h j t : α) : E.{u} (fun W H s =>
    InternalTops W H (s d) (s b) (s L) (s J) (s h) (s j) (s t)) := by
  unfold InternalTops
  repeat' first | refine exceeds _ _ _ _ _ _ _ _ | basicE

theorem cardinal (a b : α) : E.{u} (fun W _ s => Core.measureCardinality W.r (s a) (s b)) := by
  refine ⟨Formula.relabel (fun i => if i then b else a) (Core.cardinalOf false true),?_⟩
  intro M _ W H Z h s
  let _ := Core.interpret W.r
  refine Formula.realize_relabel.trans ?_
  unfold Core.measureCardinality
  apply iff_of_eq
  change Core.satisfies W.r _ _ = Core.satisfies W.r _ _
  congr 1
  funext i
  cases i <;> rfl

theorem unary (p : Form Unit) (a : α) :
    E.{u} (fun W _ s => Core.satisfies W.r p (fun _ => s a)) := by
  refine ⟨Formula.relabel (fun _ => a) p,?_⟩
  intro M _ W H Z h s
  let _ := Core.interpret W.r
  exact Formula.realize_relabel

theorem large (a : α) : E.{u} (fun W _ s => Core.uncountableInitialOrdinal W.r (s a)) := by
  unfold Core.uncountableInitialOrdinal
  repeat' first | refine unary _ _ | basicE

theorem small (a b : α) : E.{u} (fun W _ s => Core.sizeBelow W.r (s a) (s b)) := by
  unfold Core.sizeBelow
  repeat' first | refine cardinal _ _ | basicE

theorem zfcForm : E.{u} (α := α) (fun W _ _ => SetTheory.models W.r Core.ZFC) := by
  obtain ⟨p,hp⟩ := Uniform.uTrue.{u} (α := α)
  exact ⟨p,fun W _ Z _ s => (hp W Z s).trans (iff_of_true trivial Z)⟩

theorem fromExpress {P : InternalFixation.Formula.Predicate.{u} α}
    (h : InternalFixation.Formula.Express P) : E (fun W _ s => P _ W.r s) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun W _ _ _ => hp _ W.r⟩

theorem getTerm (x : α) {f g : ∀ {M : Type u}, World M → (α → M) → M}
    (a : Uniform.T f) (b : Uniform.T g) :
    U (fun W s => Internal.Get W (s x) (f W s) (g W s)) := by
  have aux : U.{u} (fun W s => ∃ i, i = f W s ∧ ∃ y, y = g W s ∧ Internal.Get W (s x) i y) := by
    apply U.ex
    apply U.and
    · exact a some none
    apply U.ex
    exact (b (some ∘ some) none).and (Uniform.get (some (some x)) (some none) none)
  exact aux.congr fun _ _ _ => by simp

local macro "moreE" : tactic =>
  `(tactic| first
    | refine small _ _
    | refine cardinal _ _
    | refine large _
    | refine zfcForm
    | refine fromExpress (InternalFixation.Formula.pair _ _ _)
    | refine fromExpress (InternalFixation.Formula.incl _ _)
    | refine fromExpress (InternalFixation.Formula.ordinal _)
    | refine fromExpress (InternalFixation.Formula.omegaSet _)
    | refine fromExpress (InternalFixation.Formula.initial _)
    | refine lift (uFlat _ _ _ _ _)
    | refine lift (Uniform.legal _ _ _)
    | refine exceeds _ _ _ _ _ _ _ _
    | refine lift (uGraphVal _ _ ?_)
    | refine lift (getTerm _ ?_ ?_)
    | refine lift (Uniform.teq ?_ ?_)
    | refine lift (Uniform.tmem ?_ ?_)
    | refine Uniform.var _
    | refine numeral _
    | apply Uniform.tpair
    | basicE)

theorem efiniteSeq (X i f : α) : E.{u} (fun W _ s =>
    Omega.finiteSeq W.r (s X) (s i) (s f)) := by
  unfold Omega.finiteSeq
  repeat' first
    | moreE

theorem ecut (a b c : α) : E.{u} (fun W _ s =>
    Homogeneity.cut W.r (s a) (s b) (s c)) := by
  unfold Homogeneity.cut
  repeat' first
    | moreE

theorem enode (T n f g : α) : E.{u} (fun W _ s =>
    Homogeneity.node W.r (s T) (s n) (s f) (s g)) := by
  unfold Homogeneity.node
  repeat' first
    | moreE

theorem etree (o X g T : α) : E.{u} (fun W _ s =>
    Homogeneity.tree W.r (s o) (s X) (s g) (s T)) := by
  unfold Homogeneity.tree
  repeat' first
    | refine ecut _ _ _
    | moreE

theorem eprojects (o X g T x : α) : E.{u} (fun W _ s =>
    Homogeneity.projects W.r (s o) (s X) (s g) (s T) (s x)) := by
  unfold Homogeneity.projects
  repeat' first
    | refine efiniteSeq _ _ _
    | refine ecut _ _ _
    | refine enode _ _ _ _
    | moreE

theorem epushes (g n m U V : α) : E.{u} (fun W _ s =>
    Homogeneity.pushes W.r (s g) (s n) (s m) (s U) (s V)) := by
  unfold Homogeneity.pushes
  repeat' first
    | refine efiniteSeq _ _ _
    | refine ecut _ _ _
    | moreE

theorem esimultaneous (o g μ x : α) : E.{u} (fun W _ s =>
    Homogeneity.simultaneous W.r (s o) (s g) (s μ) (s x)) := by
  unfold Homogeneity.simultaneous
  repeat' first
    | refine efiniteSeq _ _ _
    | refine ecut _ _ _
    | moreE

theorem eparameters (o X g T a : α) : E.{u} (fun W _ s =>
    Homogeneity.parameters W.r (s o) (s X) (s g) (s T) (s a)) := by
  unfold Homogeneity.parameters
  repeat' first
    | refine etree _ _ _ _
    | moreE

theorem epowerUltrafilter (X a : α) : E.{u} (fun W _ s =>
    Core.powerUltrafilter W.r (s X) (s a)) := by
  unfold Core.powerUltrafilter Core.properPowerFilter Core.powerFilter Core.boolSubset
  repeat' first
    | moreE

theorem ekappaComplete (k X F : α) : E.{u} (fun W _ s =>
    Core.kappaComplete W.r (s k) (s X) (s F)) := by
  unfold Core.kappaComplete Core.boolSubset Core.intersectionIn
  repeat' first
    | moreE

theorem efilterData (o X g T a μ : α) : E.{u} (fun W _ s =>
    Homogeneity.filterData W.r (s o) (s X) (s g) (s T) (s a) (s μ)) := by
  unfold Homogeneity.filterData Homogeneity.word Homogeneity.sectionAt
  repeat' first
    | refine efiniteSeq _ _ _
    | refine ecut _ _ _
    | refine enode _ _ _ _
    | refine epushes _ _ _ _ _
    | refine epowerUltrafilter _ _
    | refine ekappaComplete _ _ _
    | moreE

theorem efilterSystem (o X g T a μ : α) : E.{u} (fun W _ s =>
    Homogeneity.filterSystem W.r (s o) (s X) (s g) (s T) (s a) (s μ)) := by
  unfold Homogeneity.filterSystem
  repeat' first
    | refine eparameters _ _ _ _ _
    | refine efilterData _ _ _ _ _ _
    | refine eprojects _ _ _ _ _
    | refine esimultaneous _ _ _ _
    | moreE

theorem esync (ω δ X Y γ Δ S μ χ θ n v t q : α) : E.{u} (fun W _ s =>
    sync W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ (s n) (s v) (s t) (s q)) := by
  unfold sync
  repeat' first
    | refine efiniteSeq _ _ _
    | moreE

theorem epresents (ω δ X Y γ Δ S μ χ θ A : α) : E.{u} (fun W _ s =>
    presents W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ (s A)) := by
  unfold presents projected
  repeat' first
    | refine esync _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine eprojects _ _ _ _ _
    | moreE

theorem ebounds (ω δ X Y γ Δ S μ χ θ : α) : E.{u} (fun W _ s =>
    LiftData.bounds W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ ) := by
  unfold LiftData.bounds
  repeat' first
    | moreE

def remainder (W : World M) (P : Data M) (A : M) : Prop :=
  inV W P.X P.δ ∧ (∃ a, W.r a P.X) ∧
  (Core.sizeBelow W.r P.X P.ω ∨ Core.measureCardinality W.r P.X P.ω) ∧
  (∀ z, W.r z P.Y ↔ ∃ a b, W.r a P.X ∧ W.r b P.ω ∧ z = W.pair a b) ∧
  W.r P.δ P.δPlus ∧ (∀ c, W.r P.δ c → W.r c P.δPlus → ¬ isInitial W.r c) ∧
  Homogeneity.filterSystem W.r P.ω P.Y P.γ P.S P.δPlus P.μ ∧
  presents W P A ∧ LiftData.bounds W P

theorem eremainder (ω δ X Y γ Δ S μ χ θ A : α) : E.{u} (fun W _ s =>
    remainder W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ (s A)) := by
  unfold remainder
  repeat' first
    | refine efilterSystem _ _ _ _ _ _
    | refine epresents _ _ _ _ _ _ _ _ _ _ _
    | refine ebounds _ _ _ _ _ _ _ _ _ _
    | moreE

theorem estart (ω δ X Y γ Δ S μ χ θ L h a b : α) : E.{u} (fun W H s =>
    start W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ H (s L) (s h) (s a) (s b)) := by
  have aux : E.{u} (fun W H s => ∃ i x, i = W.num 2 ∧
      x = W.pair (s S) (W.pair (s L) (W.num 0)) ∧
      Internal.Realizes W H.val (s h) (s δ) i x (s a) (s b)) := by
    repeat' moreE
  obtain ⟨p,hp⟩ := aux
  refine ⟨p,fun W H Z d s => (hp W H Z d s).trans ?_⟩
  constructor
  · rintro ⟨_,_,rfl,rfl,r⟩
    exact r
  exact fun r => ⟨_,_,rfl,rfl,r⟩

theorem elabels (n t : α) : E.{u} (fun W _ s =>
    Internal.labels W (s n) (s t)) := by
  unfold Internal.labels
  repeat' first
    | moreE

theorem eElastic (n b : α) : E.{u} (fun W _ s =>
    Internal.Elastic W (s n) (s b)) := by
  unfold Internal.Elastic
  repeat' first
    | refine elabels _ _
    | moreE

theorem eLower (n m p t d k b : α) : E.{u} (fun W _ s =>
    Internal.Lower W (s n) (s m) (s p) (s t) (s d) (s k) (s b)) := by
  unfold Internal.Lower Internal.pack
  repeat' first
    | refine elabels _ _
    | moreE

theorem ebareLower (m t d n k b : α) : E.{u} (fun W _ s =>
    bareLower W (s m) (s t) (s d) (s n) (s k) (s b)) := by
  unfold bareLower
  repeat' first
    | refine eLower _ _ _ _ _ _ _
    | moreE

theorem eadmissible (ω δ X Y γ Δ S μ χ θ n k b : α) : E.{u} (fun W _ s =>
    admissible W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ (s n) (s k) (s b)) := by
  unfold admissible Internal.Record
  repeat' first
    | moreE

theorem esectionMem (ω δ X Y γ Δ S μ χ θ k v t f : α) : E.{u} (fun W _ s =>
    sectionMem W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ (s k) (s v) (s t) (s f)) := by
  unfold sectionMem
  repeat' first
    | refine efiniteSeq _ _ _
    | refine esync _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine enode _ _ _ _
    | moreE

theorem edataSlots (S k f l d : α) : E.{u} (fun W _ s =>
    dataSlots W (s S) (s k) (s f) (s l) (s d)) := by
  unfold dataSlots
  repeat' first
    | moreE

theorem ewitness (ω δ X Y γ Δ S μ χ θ k f a b i : α) : E.{u} (fun W H s =>
    witness W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ H (s k) (s f) (s a) (s b) (s i)) := by
  unfold witness
  repeat' first
    | refine edataSlots _ _ _ _ _
    | moreE

theorem eheight (ω δ X Y γ Δ S μ χ θ k v t a b f i : α) : E.{u} (fun W H s =>
    height W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ H (s k) (s v) (s t) (s a) (s b) (s f) (s i)) := by
  unfold height
  repeat' first
    | refine esectionMem _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine ewitness _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | moreE

theorem esupported (ω δ X Y γ Δ S μ χ θ k v t a b : α) : E.{u} (fun W H s =>
    supported W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ H (s k) (s v) (s t) (s a) (s b)) := by
  unfold supported almost
  repeat' first
    | refine eadmissible _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine esync _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine esectionMem _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine eheight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | moreE

theorem eprec (ω δ X Y γ Δ S μ χ θ k₁ v₁ t₁ a₁ b₁ k v t a b : α) : E.{u} (fun W H s =>
    prec W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ H (s k₁) (s v₁) (s t₁) (s a₁) (s b₁) (s k) (s v) (s t) (s a) (s b)) := by
  unfold prec almost
  repeat' first
    | refine esupported _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine ecut _ _ _
    | refine esync _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine esectionMem _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine eheight _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | moreE

theorem esectionTest (ω δ X Y γ Δ S μ χ θ k v t l n a b : α) : E.{u} (fun W H s =>
    sectionTest W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ H (s k) (s v) (s t) (s l) (s n) (s a) (s b)) := by
  unfold sectionTest
  repeat' first
    | refine esync _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine enode _ _ _ _
    | moreE

theorem erequest (ω δ X Y γ Δ S μ χ θ k v t l n a b r : α) : E.{u} (fun W H s =>
    request W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ H (s k) (s v) (s t) (s l) (s n) (s a) (s b) (s r)) := by
  unfold request declares
  repeat' first
    | refine esupported _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine eElastic _ _
    | moreE

theorem eresponse (ω δ X Y γ Δ S μ χ θ l n a r t d : α) : E.{u} (fun W H s =>
    response W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ H (s l) (s n) (s a) (s r) (s t) (s d)) := by
  unfold response declares twoBelow
  repeat' first
    | refine eadmissible _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine eElastic _ _
    | refine ebareLower _ _ _ _ _ _
    | moreE

theorem etransition (ω δ X Y γ Δ S μ χ θ T Γ q i k v t l n a b : α) : E.{u} (fun W H s =>
    transition W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ H (s T) (s Γ) (s q) (s i) (s k) (s v) (s t) (s l) (s n) (s a) (s b)) := by
  unfold transition aboveOmega insertBeforeLast Internal.pack
  repeat' first
    | refine ecut _ _ _
    | refine eprec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | moreE

theorem econstruction (ω δ X Y γ Δ S μ χ θ T L h R Γ : α) : E.{u} (fun W H s =>
    construction W ⟨s ω,s δ,s X,s Y,s γ,s Δ,s S,s μ,s χ,s θ⟩ H (s T) (s L) (s h) (s R) (s Γ)) := by
  unfold construction Internal.pack Ne
  repeat' first
    | refine etree _ _ _ _
    | refine efiniteSeq _ _ _
    | refine ecut _ _ _
    | refine erequest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine esectionTest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine estart _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine etransition _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine eresponse _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | refine eprec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | moreE
end Formulas

def mapData (j : M → N) (P : Data M) : Data N :=
  ⟨j P.ω,j P.δ,j P.X,j P.Y,j P.γ,j P.δPlus,j P.S,j P.μ,j P.χ,j P.θ⟩

theorem mapAssumptions {H : {B // Hierarchy W B}}
    (h : assumptions W P A) (dh : Defined W H)
    (f : InternalIteration.Finite W.r P.ω c a) (bd : Bounds W P c a)
    {U : World (Carrier W P c a)} [Nonempty (Carrier W P c a)]
    (ru : ∀ x y, U.r x y ↔ W.r x.val y.val)
    {j : M → Carrier W P c a} (el : SetTheory.elementary W.r U.r j)
    (ed : (j P.δ).val = P.δ) : assumptions U (mapData j P) (j A) := by
  have zu := modelsAt h f U ru
  obtain ⟨H',dh'⟩ := D01_09e1.available U zu
  refine ⟨?_,?_⟩
  · obtain ⟨d,wd⟩ := (fixFacts h f bd).woodin _ (endpoint h f)
    change Woodin.IsWoodin U.r (j P.δ)
    rw [show U.r = fun x y => W.r x.val y.val from funext fun x => funext fun y => propext (ru x y),
        show j P.δ = ⟨P.δ,d⟩ from Subtype.ext ed]
    exact wd
  exact (Formulas.E.move (zfc h) zu dh dh' el
    (Formulas.eremainder (0 : Fin 11) 1 2 3 4 5 6 7 8 9 10)
    ![P.ω,P.δ,P.X,P.Y,P.γ,P.δPlus,P.S,P.μ,P.χ,P.θ,A]).mp h.2

theorem images : Expected.images.{u} := by
  intro M _ W P A H T L L₁ R Γ h dh _ _ con β C J gap L₂ L₃ J₁ pair
  obtain ⟨ob,db,_,sc,cb,dl,_,bl,_,_,_,_,lh,hi,ij,jt,lt,top⟩ := pair
  have sb := inVMono (zf h) ob cb sc
  have dL := (ord dl.1).1 _ bl _ db
  constructor
  · intro c a f bd
    have models := modelsAt h f
    refine ⟨models,?_,?_,?_⟩
    · intro U _ ru S B δ ds db dd
      obtain ⟨j,el,mj,ed,_,eo,_⟩ := rootMap h f bd U ru
      obtain rfl := (mj _ _).mp ds
      obtain rfl := (mj _ _).mp db
      obtain rfl : j P.δ = δ := Subtype.ext (ed.trans dd.symm)
      exact ⟨mapData j P,j A,j β,mapAssumptions h dh f bd ru el ed,rfl,rfl,eo,
        (el (Core.mem (0 : Fin 2) 1) ![P.δ,L]).mp dL,
        (Formulas.move (zfc h) (models U ru) el (Uniform.level (0 : Fin 2) 1) ![P.S,β]).mp sb,
        (el (Core.mem (0 : Fin 2) 1) ![β,L]).mp bl⟩
    · intro U _ ru H' dh' S B δ ds db dd
      obtain ⟨j,el,mj,ed,_⟩ := rootMap h f bd U ru
      obtain rfl := (mj _ _).mp ds
      obtain rfl := (mj _ _).mp db
      obtain rfl : j P.δ = δ := Subtype.ext (ed.trans dd.symm)
      have zu := models U ru
      have succ (x y) (hs : Internal.Succ W x y) : Internal.Succ U (j x) (j y) :=
        (Formulas.move (zfc h) zu el (Formulas.succ (0 : Fin 2) 1) ![x,y]).mp hs
      exact ⟨j β,j J,j L₁,j L₂,j L₃,j J₁,(mj _ _).mpr rfl,
        (Formulas.E.move (zfc h) zu dh dh' el (Formulas.tops (0 : Fin 7) 1 2 3 4 5 6)
          ![P.δ,β,L,J,L₁,L₃,J₁]).mp top,
        (Formulas.move (zfc h) zu el (Uniform.domain (0 : Fin 1)) ![L]).mp dl,
        (el (Core.mem (0 : Fin 2) 1) ![P.δ,L]).mp dL,
        succ _ _ lh,succ _ _ hi,succ _ _ ij,succ _ _ jt,
        (el (Core.mem (0 : Fin 2) 1) ![L₃,J₁]).mp lt,
        (Formulas.move (zfc h) zu el (Uniform.level (0 : Fin 2) 1) ![P.S,β]).mp sb⟩
    intro U _ ru H' dh' J' im
    obtain ⟨j,el,mj,ed,et,eo,sub⟩ := rootMap h f bd U ru
    obtain rfl := (mj _ _).mp im
    exact ⟨mapData j P,j A,j T,j L,j L₁,j R,mapAssumptions h dh f bd ru el ed,
      (Formulas.E.move (zfc h) (models U ru) dh dh' el
        (Formulas.econstruction (0 : Fin 15) 1 2 3 4 5 6 7 8 9 10 11 12 13 14)
        ![P.ω,P.δ,P.X,P.Y,P.γ,P.δPlus,P.S,P.μ,P.χ,P.θ,T,L,L₁,R,Γ]).mp con,
      ed,et,eo,sub,(mj _ _).mpr rfl⟩
  intro n s c a q G c' o g u₀ κ r w τ e C' K y
  exact recompute h

end PC2D1.FND06.InternalEvenImages
