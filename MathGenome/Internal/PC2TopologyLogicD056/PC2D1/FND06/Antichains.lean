import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Antichains
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ForceTruth
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Forcing Core.Names
open NameProof SyntaxProof ExtensionProof TruthProof FormulaTruth AtomicProof DecisionProof CoverProof CccProof
open Specs.JointFoundations.FND02.Decisions Specs.JointFoundations.FND02.Cover
open Specs.JointFoundations.FND02 (atomicEquivalence Nice.construction)
open PC2D1.FND06.ForceAtomic
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private memReal eqReal power unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private maximal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_01
open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open LocalTest
open private hull collapse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalTest
open private ambient buildExtension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private Base Base.mk Base.m Base.ab Base.ex Base.cl Base.law Base.atom absName genericSupport bothRules mapSem memSem code testReal testF from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private initialOmega compReal compF potF potReal localSupport liftCovers restrictOrder mapsReal mapsF from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
open private ruleAll stable negTruth forceStable actual assemble stableCard stableCf base truthFor forcingData ruleFormula ruleReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_04

universe u
namespace PC2D1.FND06.Antichains
theorem setCase : Expected.setCase.{u} := cccPreservation

variable {A : Type (u+1)} [Nonempty A] {E : A → A → Prop}
  {C : Atomic.Codes} {N : Names.Codes}
set_option maxHeartbeats 400000

private theorem selectDense (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    {P R D p : A} (po : isPreorder E P R) (d : denseBelow E P R D p) :
    ∃ B, setIncl E B D ∧ antichain E P R B ∧ predenseBelow E P R B p := by
  let ind := fun b => ∀ q, E q b → ∀ r, E r b → compatible E P R q r → q = r
  obtain ⟨U,hU⟩ := power H D
  obtain ⟨L',hL⟩ := cut H U ind (k := 2)
    (Core.ball none (Core.ball (some none)
      ((compF (some (some (some 0))) (some (some (some 1))) (some none) none).imp
        (Core.eq (some none) none)))) ![P,R] (by
      intro z
      let _ := Core.interpret E
      simp only [Core.satisfies,Core.ball,univClause,Formula.realize_imp,memReal,compReal,
        eqReal,Option.elim,ind]
      rfl)
  have ok (b) : E b L' ↔ setIncl E b D ∧ ind b := (hL b).trans (and_congr_left' (hU b))
  obtain ⟨e,he⟩ := (emptySetSemantics E).mp (H _ ((memZF _).mpr (.inr (.inl rfl))))
  obtain ⟨B,hB,m⟩ := maximal H ((choiceEquivalences E H).2.2.mpr ac) L'
    ⟨e,(ok e).mpr ⟨fun z hz => (he z hz).elim,fun z hz => (he z hz).elim⟩⟩ (by
      intro K sub chain
      obtain ⟨v,hv⟩ := unionSet H K
      refine ⟨v,(ok v).mpr ⟨?_,?_⟩,fun a ha z hz => (hv z).mpr ⟨a,ha,hz⟩⟩
      · intro z hz
        obtain ⟨a,ha,h⟩ := (hv z).mp hz
        exact ((ok a).mp (sub a ha)).1 z h
      intro q hq r hr
      obtain ⟨a,ha,h⟩ := (hv q).mp hq
      obtain ⟨b,hb,k⟩ := (hv r).mp hr
      rcases chain a ha b hb with s|s
      · exact ((ok b).mp (sub b hb)).2 q (s q h) r k
      exact ((ok a).mp (sub a ha)).2 q h r (s r k))
  obtain ⟨sub,i⟩ := (ok B).mp hB
  have bp : ∀ q, E q B → E q P := fun q h => d.1 q (sub q h)
  refine ⟨B,sub,⟨bp,fun q r h k n c => n (i q h r k c)⟩,bp,d.2.1,?_⟩
  intro q hq qp
  obtain ⟨t,ht,tq⟩ := d.2.2 q hq qp
  by_contra bad
  have no (r) (hr : E r B) : ¬ compatible E P R t r := by
    rintro ⟨s,hs,st,sr⟩
    exact bad ⟨r,hr,s,hs,po.2.2.2 s t q hs (d.1 _ ht) hq st tq,sr⟩
  obtain ⟨g,hg⟩ := cut H D (fun z => E z B ∨ z = t) (k := 2)
    (Core.mem none (some 0) ⊔ Core.eq none (some 1)) ![B,t] (by
      intro z
      let _ := Core.interpret E
      simp only [Core.satisfies,Formula.realize_sup,memReal,eqReal,Option.elim]
      rfl)
  have ig : ind g := by
    intro a ha b hb co
    rcases ((hg a).mp ha).2 with h|rfl <;> rcases ((hg b).mp hb).2 with k|rfl
    · exact i a h b k co
    · obtain ⟨s,hs,u,v⟩ := co
      exact (no _ h ⟨s,hs,v,u⟩).elim
    · exact (no _ k co).elim
    · rfl
  have eq := m g ((ok g).mpr ⟨fun z hz => ((hg z).mp hz).1,ig⟩)
    (fun z hz => (hg z).mpr ⟨sub z hz,.inl hz⟩)
  exact bad ⟨t,eq.symm ▸ (hg t).mpr ⟨ht,.inr rfl⟩,t,d.1 _ ht,tq,po.2.2.1 _ (d.1 _ ht)⟩

private theorem pick (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (l : laws E N) {φ ψ} (h : rule E C N φ ψ) : picking E C N φ ψ := by
  intro P R o p f a b x ca cb cx po hp nf hx ha hb hc force
  have z := h P R o p f a b x ca cb cx po hp nf hx ha hb hc force
  obtain ⟨t,ht⟩ := code.{u+1} C ψ
  obtain ⟨D,hD⟩ := cut H P (fun q => ∃ y, E y b ∧ possible E C N ψ P R o p f x y q)
    (k := 7) (Core.bex (some 6) (potF N t (some (some 0)) (some (some 1))
      (some (some 2)) (some (some 3)) (some (some 4)) (some (some 5)) none (some none)))
    ![P,R,o,p,f,x,b] (by
      intro q
      let _ := Core.interpret E
      simp only [Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,potReal ht,Option.elim]
      rfl)
  have dd : denseBelow E P R D p := by
    refine ⟨fun q hq => ((hD q).mp hq).1,hp,?_⟩
    intro q hq qp
    obtain ⟨r,hr,rq,y,hy,cy,hcy,k⟩ := z.1 q hq qp
    exact ⟨r,(hD r).mpr ⟨hr,y,hy,hr,po.1.1.2.2.2 r q p hr hq hp rq qp,cx,cy,hc,hcy,k⟩,rq⟩
  obtain ⟨B,s,i,m⟩ := selectDense H ac po.1.1 dd
  refine ⟨D,B,?_,dd,s,i,m,fun cc => cc B i⟩
  intro q
  rw [hD]
  constructor
  · rintro ⟨hq,y,hy,_,qp,c,cy,hc',hcy,k⟩
    obtain rfl := ((l.2.2.1 o).1 x).unique hc hc'
    exact ⟨hq,qp,y,hy,cy,hcy,k⟩
  rintro ⟨hq,qp,y,hy,cy,hcy,k⟩
  exact ⟨hq,y,hy,hq,qp,cx,cy,hc,hcy,k⟩

private theorem boundSeq (H : modelsZF E) (ac : Core.satisfies E Core.choiceAx default)
    (h : maps E C N) : boundedSequences E C N := by
  intro P R o p f w k cw ck po cc hp nf hw hk wk small a b forcedMap
  obtain ⟨d,v,hv,pt⟩ := h P R o p f w k cw ck po cc hp nf a b forcedMap
  have idw : injectsInto E w w := inclusionInjection H fun _ h => h
  have vw := hv.2.2.2.2 w w (by
    exact initialOmega H hw) hw (fun _ h => h) idw
  refine ⟨d,v,hv,⟨w,hw,vw⟩,?_,pt⟩
  by_contra bad
  push Not at bad
  have sub : setIncl E v k := by
    intro y hy
    obtain ⟨x,s,g,hs⟩ := (hv.2.2.1 y).mp hy
    exact (((hv.2.1 x s g).2 y).mp hs).1
  obtain ⟨g,gg,rg,_⟩ := cantorBernstein E H v v
    (inclusionInjection H fun _ h => h) (inclusionInjection H fun _ h => h)
  obtain ⟨b',hb,j⟩ := boundedUnion E H ac w w (initialOmega H hw) hw
    (fun _ h => h) v g gg vw (fun x y xy => small y (sub y ((rg y).mpr ⟨x,xy⟩)))
  apply hk.2 w wk
  refine cantorBernstein E H k w (injectionTrans H (inclusionInjection H ?_) j)
    (inclusionInjection H (hk.1.1 w wk))
  intro x hx
  obtain ⟨i,hi,xi⟩ := higher hk.1 (infiniteInitialLimit E H k w hk hw (hk.1.1 w wk)) hx
  obtain ⟨y,hy,iy⟩ := bad i hi
  obtain ⟨r,hr⟩ := (rg y).mp hy
  refine (hb x).mpr ⟨r,y,hr,?_⟩
  rcases iy with h|rfl
  · exact (ordMember hk.1 (sub y hy)).1 i h x xi
  exact xi

open Specs.JointFoundations.FND02.Ccc
private theorem first (H : modelsZF E) (h : decides E C N card) : preservesFirst E C N := by
  intro P R o p w k ck po cc hp _ hk wk small hc
  refine ⟨(h P R o p k k ck ck po cc hp hc hc).1
    ((sizeRealize E ![k,k,k] 1 1).2.2.1.mpr hk),?_⟩
  intro t ct tk wt ht
  apply (h P R o p t t ct ct po cc hp ht ht).2
  intro e
  have i : isInitial E t := (sizeRealize E ![t,t,t] 1 1).2.2.1.mp e
  exact i.2 w wt (cantorBernstein E H t w (small t tk) (inclusionInjection H (i.1.1 w wt)))


local notation "V" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner V M
variable {W : Set ZFSet.{u}} [Nonempty W]

private theorem choiceGround (h : ForceData.ground W) :
    Core.satisfies (rel W) Core.choiceAx default := by
  rcases h with ⟨M,rfl,h⟩ | ⟨c,rfl,h⟩
  · exact h.2.2 _ (Set.mem_insert _ _)
  apply (Relativize.parameters V c Core.choiceAx default).mp
  rw [show Subtype.val ∘ (default : Empty → Core.classSet V c) =
      (Empty.elim : Empty → ZFSet.{u}) by funext i; cases i]
  exact h.2.2 _ (Set.mem_insert _ _)

/-- Collapse an elementary hull containing the parameters of this particular
instance. No countability or sethood assumption on the original ground. -/
private theorem reflectTuple (h : ForceData.ground W) {α : Type} [Countable α]
    (φ : Form α)
    (proof : ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet V M → modelsZF (B M) →
      Core.satisfies (B M) Core.choiceAx default → ∀ v, Core.truth (B M) φ v)
    (a : α → W) : Core.truth (rel W) φ a := by
  let := Core.interpret (rel W)
  obtain ⟨H,hc,hn,ha⟩ := hull a
  let r : H → H → Prop := fun x y => rel W x.val y.val
  obtain ⟨tr,zf⟩ := groundZF W h
  have ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y := by
    apply (extensionalitySemantics r).mp
    apply (H.subtype.map_formula Core.extensionalityAx default).mp
    exact zf _ ((memZF _).mpr (.inl rfl))
  obtain ⟨M,tm,e,he⟩ := collapse r (InvImage.wf (fun x : H => x.val.val) ZFSet.mem_wf) ext
  let := Core.interpret (B M)
  let iso : H ≃[L] ↥M := {
    toEquiv := e
    map_fun' := fun f => nomatch f
    map_rel' := fun R v => he (v (Fin.cast R.down.symm 0)) (v (Fin.cast R.down.symm 1)) }
  let j : ↥M → W := H.subtype ∘ e.symm
  have agr {β : Type} (ψ : Form β) (v : β → ↥M) :
      Core.truth (B M) ψ v ↔ Core.truth (rel W) ψ (j ∘ v) :=
    (StrongHomClass.realize_formula iso.symm ψ (v := v)).symm.trans
      (H.subtype.map_formula ψ (e.symm ∘ v)).symm
  let _ : Nonempty ↥M := hn.map e
  have sentenceDown (σ : L.Sentence) (hs : Core.satisfies (rel W) σ default) :
      Core.satisfies (B M) σ default := by
    apply (agr σ default).mpr
    rw [Unique.eq_default (j ∘ (default : Empty → ↥M))]
    exact hs
  let v := fun i => e (⟨a i,ha i⟩ : H)
  have hv : j ∘ v = a := by
    funext i
    change (e.symm (e (⟨a i,ha i⟩ : H))).val = _
    rw [e.symm_apply_apply]
  have q := (agr φ v).mp (proof M tm (fun σ ht => sentenceDown σ (zf σ ht))
    (sentenceDown _ (choiceGround h)) v)
  rwa [hv] at q

private theorem liftDecisions (h : ForceData.ground W) {φ ψ}
    (s : Supported.{u} fun M _ => rule (B M) C N φ ψ) : rule (rel W) C N φ ψ := by
  obtain ⟨S,sz,k⟩ := s
  obtain ⟨t,ht⟩ := code.{u+1} C φ
  obtain ⟨l,hl⟩ := code.{u+1} C ψ
  intro P R o p f a b x ca cb cx
  apply (testReal (E := rel W) (N := N) ht hl (0 : Fin 11) 1 2 3 4 5 6 7 8 9 10
    ![P,R,o,p,f,a,b,x,ca,cb,cx]).mp
  apply reflectTuple h
  intro M _ tr Z _ v
  exact (testReal (E := B M) (N := N) ht hl (0 : Fin 11) 1 2 3 4 5 6 7 8 9 10 v).mpr
    (k M tr (fun σ hs => Z σ (sz hs)) _ _ _ _ _ _ _ _ _ _ _)

private theorem reflectSentence (h : ForceData.ground W) (σ : L.Sentence)
    (proof : ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet V M → modelsZF (B M) →
      Core.satisfies (B M) Core.choiceAx default → Core.satisfies (B M) σ default) :
    Core.satisfies (rel W) σ default := by
  refine reflectTuple h σ ?_ default
  intro M _ tr Z ac v
  rw [Unique.eq_default v]
  exact proof M tr Z ac

private theorem mapsSentence (C : Atomic.Codes) (N : Names.Codes) :
    ∃ σ : L.Sentence, ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop),
      Core.satisfies E σ default ↔ maps E C N := by
  obtain ⟨ta,a⟩ := code.{u+1} C mapping
  obtain ⟨tb,b⟩ := code.{u+1} C valueAt
  obtain ⟨tc,c⟩ := code.{u+1} C point
  refine ⟨mapsF N ta tb tc,?_⟩
  intro A _ E
  exact mapsReal (E := E) (N := N) a b c

private theorem liftMaps (h : ForceData.ground W)
    (s : Supported.{u} fun M _ => conclusions (B M) C N) : maps (rel W) C N := by
  obtain ⟨S,sz,k⟩ := s
  obtain ⟨σ,test⟩ := mapsSentence.{u} C N
  refine (test _).mp (reflectSentence h σ ?_)
  intro M _ tr Z ac
  exact (test (B M)).mpr ((k M tr (fun σ hs => Z σ (sz hs)) ac).1)

private theorem liftSign (h : ForceData.ground W) {φ : TupleForm 3}
    (s : Supported.{u} fun M _ => ruleAll (B M) C N φ) :
    ruleAll (rel W) C N φ := by
  obtain ⟨S,sz,k⟩ := s
  obtain ⟨_,t⟩ := code.{u+1} C φ
  intro P R o p a b ca cb
  apply (ruleReal (E := rel W) (N := N) t (0 : Fin 8) 1 2 3 4 5 6 7
    ![P,R,o,p,a,b,ca,cb]).mp
  apply reflectTuple h
  intro M _ tr Z _ v
  exact (ruleReal (E := B M) (N := N) t (0 : Fin 8) 1 2 3 4 5 6 7 v).mpr
    (k M tr (fun σ hs => Z σ (sz hs)) _ _ _ _ _ _ _ _)

private theorem liftStable (h : ForceData.ground W)
    (ev : evaluations (M := ZFSet.{u}) V N)
    (d : Supported.{u} (base C N)) (ag : Supported.{u} (agreement N))
    (fd : forcingData.{u} C N) {φ : TupleForm 3} (st : stable.{u} φ) :
    decides (rel W) C N φ := by
  have ns : stable.{u} φ.not := by
    intro M U _ _ a k x y z
    exact (negTruth _ _ _).trans ((not_congr (st M U a k x y z)).trans (negTruth _ _ _).symm)
  have pos := liftSign h (forceStable ev d ag fd st).2
  have neg := liftSign h (forceStable ev d ag fd ns).2
  intro P R o p a k ca ck po cc hp ha hk
  exact ⟨pos _ _ _ _ _ _ _ _ (choiceGround h) po cc hp ha hk,fun e =>
    neg _ _ _ _ _ _ _ _ (choiceGround h) po cc hp ha hk ((negTruth _ _ _).mpr e)⟩

open Core.ForcingSyntax
theorem groundResults : Expected.groundResults.{u} := by
  obtain ⟨C,D,T,atom⟩ := atomicForcing.{u+1}
  obtain ⟨N,t,hn⟩ := JointFoundations.FND02.names.{u+1}
  refine ⟨C,N,⟨D,T,atom⟩,?_⟩
  have cl : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, Atomic.clauses E C P R := fun E H P R => (atom E H P R).2.1
  obtain ⟨l,ev,ab⟩ := (hn (fun x y : ZFSet.{u} => x ∈ y)).2 ambient
  have support : Supported.{u} fun M _ => Base C N M := by
    obtain ⟨s,z,k⟩ := atomicTruth.{u} C cl
    have atS : Supported.{u} fun M _ => atomicEquivalence C M :=
      ⟨s,z,fun M _ tr => (k M tr).2⟩
    have ns := sentence.{u} t (fun E H =>
      (hn E).1.mpr ⟨((hn E).2 H).1,fun x y => (pairExists E H x y).exists⟩)
    apply weaken (join ns (join atS (lawSupport C cl)))
    rintro M _ tr ⟨h,c,a,b⟩
    have m := ((hn _).1.mp h).1
    have d := ab M tr h
    exact Base.mk m d (buildExtension l ev M tr m d) a b c
  have ok : ∀ {A : Type (u+1)} [Nonempty A] (E : A → A → Prop), modelsZF E →
      ∀ P R, isPreorder E P R → Core.Mixing.valid E C P R := by
    intro A _ E H P R ord
    obtain ⟨m,_,e⟩ := (atom E H P R).2.2 ord
    exact ⟨cl E H P R,m,e⟩
  have cov : Supported.{u} fun M _ => conclusions (B M) C N :=
    weaken (liftCovers (localSupport l ev cl support ok)).2 (fun _ _ _ a => restrictOrder a)
  have data : Supported.{u} (base C N) := by
    apply weaken (join support cov)
    rintro M _ _ ⟨d,h⟩
    exact ⟨Base.m d,Base.ab d,Base.ex d,h⟩
  have fd : forcingData.{u} C N := by
    intro α φ
    obtain ⟨f,k⟩ := genericSupport l support φ
    exact ⟨f,weaken k (fun _ _ _ h => h.2)⟩
  have ag : Supported.{u} (agreement N) := by
    apply actual l ev data
    intro φ
    apply weaken (join support (readySupport C (parse φ)))
    rintro M _ tr ⟨d,r⟩ P R o G U pos gen ext v w vw
    exact (parseCorrect (B U) φ w Fin.elim0).symm.trans
      (truthTree tr (Base.law d) (Base.atom d) l P R o G U pos gen
        (absName d P) ext v w vw (parse φ) r Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))
  intro W _ h
  have Z := (groundZF W h).2
  have ac := choiceGround h
  obtain ⟨law,e,_⟩ := (hn (rel W)).2 Z
  have cv := liftMaps h cov
  have cardP := liftStable h ev data ag fd stableCard
  refine ⟨law,e,pick Z ac law (liftDecisions h (bothRules l ev support memSem).2),
    pick Z ac law (liftDecisions h (bothRules l ev support mapSem).2),?_,cv,
    boundSeq Z ac cv,first Z cardP,cardP,liftStable h ev data ag fd stableCf⟩
  refine ⟨law,cl _ Z,?_⟩
  intro P R o D p τ γ po dense hp nt
  obtain ⟨y,cy,_⟩ := (law.2.2.1 o).1 γ
  refine ⟨y,cy,e.1 P o po.2.1 γ y cy,?_⟩
  intro inc
  obtain ⟨B',n,s⟩ := NiceProof.solve Z ac C P R D p τ y
  exact ⟨B',n,NiceProof.buildResult (NiceProof.basicProof Z e) law (pairExists _ Z)
    (cl _ Z P R) ⟨po.1.1,po.2⟩ dense hp nt cy inc s⟩

end PC2D1.FND06.Antichains
