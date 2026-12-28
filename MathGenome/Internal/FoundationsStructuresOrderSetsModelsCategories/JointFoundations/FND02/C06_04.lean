import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.NiceNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe u w
namespace JointFoundations.FND02
open Core Core.Names Core.Forcing Core.ForcingSyntax FormulaTruth BasicProof
open NameProof SyntaxProof ExtensionProof TruthProof DecisionProof CoverProof
open Specs.JointFoundations.FND02.Decisions Specs.JointFoundations.FND02.Cover
open Specs.JointFoundations.FND02.Ccc
open Specs.JointFoundations.FND02 (extensionFacts forcingConclusion)
open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private useOne oneReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private Hartogs.ro from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01
open private realSize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CardinalComparison
open private tooSmall selfCard from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences
open private posF posReal CodesFor code atF atReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalDecisions
open private bndF bndReal initialOmega omegaReal initReal supportedBy chainF chainReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CccCover
open private coords from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ExternalGround
namespace CccProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
variable {A : Type w} [Nonempty A] {E : A → A → Prop} {α : Type}
  {C : Atomic.Codes} {N : Names.Codes}
local notation "sat" => @Formula.Realize L _ (interpret E) _
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

private theorem cofReal (a k : α) (s : α → A) :
    sat (Core.cofinality a k) s ↔ isCofinality E (s a) (s k) :=
  (cofinalRealize E s a k).2.1

private theorem subsetReal (a k : α) (s : α → A) :
    sat (Core.cofinalSubset a k) s ↔ isCofinalIn E (s a) (s k) :=
  (cofinalRealize E s a k).1

private def reaches (E : A → A → Prop) (a t : A) :=
  ∃ s, isCofinalIn E a s ∧ sameSize E t s

private def reachF (a t : α) :=
  exist (Core.cofinalSubset (some a) v0 ⊓ Core.equipotent (some t) v0)

private theorem reachReal (a t : α) (s : α → A) :
    sat (reachF a t) s ↔ reaches E (s a) (s t) := by
  let _ := interpret E
  simp only [reachF,existClause,Formula.realize_inf,subsetReal,realSize,Option.elim,reaches]

private def criteria (E : A → A → Prop) :=
  ∀ a k, (sameSize E a k → sameSize E k a) ∧
    (isCofinality E a k ↔ isOrdSet E k ∧ reaches E a k ∧ ∀ t, E t k → ¬ reaches E a t)

private def criteriaF : L.Sentence :=
  univ (univ (((Core.equipotent v1 v0).imp (Core.equipotent v0 v1)) ⊓
    ((Core.cofinality v1 v0).iff (Core.ordinal v0 ⊓ (reachF v1 v0 ⊓
      Core.ball v0 (reachF v2 v0).not)))))

private theorem criteriaReal : Core.satisfies E criteriaF default ↔ criteria E := by
  let _ := interpret E
  simp only [Core.satisfies,criteriaF,Core.ball,univClause,Formula.realize_inf,
    Formula.realize_imp,Formula.realize_iff,Formula.realize_not,realSize,cofReal,
    Hartogs.ro,reachReal,memReal,Option.elim,criteria]

private theorem criteriaSupport :
    Supported.{u} fun M _ => Core.satisfies (B M) choiceAx default → criteria (B M) := by
  apply supportedBy criteriaF criteria (fun _ => criteriaReal)
  intro A _ E H ac a k
  have sym {x y} (h : sameSize E x y) : sameSize E y x :=
    cantorBernstein E H _ _ (sizeInjections H h).2 (sizeInjections H h).1
  refine ⟨sym,?_,?_⟩
  · intro c
    obtain ⟨s,co,z⟩ := c.1
    refine ⟨z.1,⟨s,co,sym z.2.1⟩,?_⟩
    rintro t ht ⟨r,hr,h⟩
    exact tooSmall H ac c ht hr (sizeInjections H h).2
  · rintro ⟨ok,⟨s,co,z⟩,min⟩
    refine ⟨⟨s,co,ok,sym z,fun t ht h => min t ht ⟨s,co,sym h⟩⟩,?_⟩
    rintro t ht ⟨r,hr,h⟩
    exact min t ht ⟨r,hr,sym h.2.1⟩

-- For an infinite ordinal domain the ccc bound already implies an injection
-- back into the domain. Smaller domains will be handled by finite closure.
private def steps (E : A → A → Prop) (o : A) :=
  ∀ x, E x o → Omega.voidSet E x ∨ ∃ y, E y o ∧ Omega.nextSet E y x

private def limits (E : A → A → Prop) :=
  ∃ o, steps E o ∧ (∃ z, Omega.voidSet E z) ∧
    ∀ t s, isOrdSet E t → ¬ E t o → bound E t s →
      (isInitial E s → ¬ E t s) ∧
      ∀ a k, isCofinality E a k → E t k → ¬ isCofinalIn E a s

private def limitsF : L.Sentence :=
  exist (Core.ball v0 (Core.empty v0 ⊔ Core.bex v1 (Core.successor v0 v1)) ⊓
    (exist (Core.empty v0) ⊓ univ (univ ((Core.ordinal v1).imp
      ((mem v1 v2).not.imp ((bndF v1 v0).imp
        (((initialOrdinal v0).imp (mem v1 v0).not) ⊓
          univ (univ ((Core.cofinality v1 v0).imp ((mem v3 v0).imp
            (Core.cofinalSubset v1 v2).not))))))))))

private theorem limitsReal : Core.satisfies E limitsF default ↔ limits E := by
  let _ := interpret E
  simp only [Core.satisfies,limitsF,Core.ball,Core.bex,Core.empty,Core.successor,
    existClause,univClause,Formula.realize_inf,Formula.realize_sup,Formula.realize_imp,
    Formula.realize_iff,Formula.realize_not,memReal,eqReal,Option.elim,bndReal,Hartogs.ro,
    initReal,cofReal,subsetReal,limits,steps,Omega.voidSet,Omega.nextSet]

private theorem limitsSupport :
    Supported.{u} fun M _ => Core.satisfies (B M) choiceAx default → limits (B M) := by
  apply supportedBy limitsF limits (fun _ => limitsReal)
  intro A _ E H ac
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E H
  obtain ⟨z,_,hz⟩ := ho.1.1
  have d := omegaOrder E H o ho
  have oo := ordOfTransitiveMembers H d.1 (fun x hx => (d.2 x hx).1)
  refine ⟨o,fun x hx => (d.2 x hx).2.2.1,⟨z,hz⟩,?_⟩
  intro t s ot nt b
  obtain ⟨k,⟨h,i⟩,_⟩ := cardinalExists E H ac t
  have sub : setIncl E o t := by
    apply (ordinalComparison E H o t oo ot).2.2.2.1.mpr
    rcases (ordinalComparison E H o t oo ot).1 with e|e|e
    · exact .inl e
    · exact .inr e
    exact (nt e).elim
  obtain ⟨j,l⟩ := sizeInjections H h.2.1
  have ok : setIncl E o k := (ordinalComparison E H o k oo i.1).2.2.2.1.mpr
    ((cardinalComparison E H o k o k (selfCard H (initialOmega H ho))
      (selfCard H i)).1.mp (injectionTrans H (inclusionInjection H sub) j))
  have m := injectionTrans H (b.2 k o i ho ok j) l
  exact ⟨fun u ts => u.2 t ts (cantorBernstein E H _ _ m (inclusionInjection H (u.1.1 t ts))),
    fun _ _ c ht co => tooSmall H ac c ht co m⟩

open ExternalGround
open private graphDown from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private graphIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
variable {M W : ZFSet.{u}} [Nonempty ↥M] [Nonempty ↥W]

omit [Nonempty ↥M] in
private theorem ordAbs (tr : transSet Vmem M) (a : ↥M) :
    isOrdSet (B M) a ↔ isOrdSet Vmem a.val := by
  constructor
  · intro h
    apply ordOfTransitiveMembers ambient
    · intro x hx y hy
      exact h.1 ⟨x,tr _ a.property _ hx⟩ hx ⟨y,tr _ (tr _ a.property _ hx) _ hy⟩ hy
    intro x hx y hy z hz
    have xm := tr _ a.property _ hx
    have ym := tr _ xm _ hy
    exact (ordMember h (i := ⟨x,xm⟩) hx).1 ⟨y,ym⟩ hy ⟨z,tr _ ym _ hz⟩ hz
  · intro h
    refine ⟨fun x hx y hy => h.1 _ hx _ hy,?_,fun x hx => h.2.2.1 _ hx,?_,?_⟩
    · intro b _ ne
      have wf : WellFounded (B M) := InvImage.wf (fun z : ↥M => z.val) ZFSet.mem_wf
      exact wf.has_min {x | (B M) x b} ne
    · intro x hx y hy
      exact (h.2.2.2.1 _ hx _ hy).imp Subtype.ext id
    exact fun x hx y hy z hz => h.2.2.2.2 _ hx _ hy _ hz

omit [Nonempty ↥M] in
private theorem coAbs (tr : transSet Vmem M) (a s : ↥M) :
    isCofinalIn (B M) a s ↔ isCofinalIn Vmem a.val s.val := by
  refine and_congr (ordAbs tr a) (and_congr (groundSubset M tr s a) ?_)
  constructor
  · intro h x hx
    obtain ⟨y,hy,e⟩ := h ⟨x,tr _ a.property _ hx⟩ hx
    exact ⟨y.val,hy,e.imp id (congrArg Subtype.val)⟩
  intro h x hx
  obtain ⟨y,hy,e⟩ := h x.val hx
  exact ⟨⟨y,tr _ s.property _ hy⟩,hy,e.imp id Subtype.ext⟩

private def bij (E : A → A → Prop) (t s f : A) :=
  graphOn E f t ∧ isRange E f s ∧
    ∀ x y z, graphValue E f x z → graphValue E f y z → x = y

omit [Nonempty ↥M] in
private theorem bijAbs (tr : transSet Vmem M) (t s f : ↥M) :
    bij (B M) t s f ↔ bij Vmem t.val s.val f.val := by
  refine and_congr (groundFunction M tr f t) ?_
  constructor
  · rintro ⟨r,j⟩
    constructor
    · intro y
      constructor
      · intro hy
        obtain ⟨x,hx⟩ := (r ⟨y,tr _ s.property _ hy⟩).mp hy
        exact ⟨_,(graphIff tr _ _ _).mp hx⟩
      rintro ⟨x,hx⟩
      obtain ⟨xm,ym,h⟩ := graphDown tr (x := f) hx
      exact (r ⟨y,ym⟩).mpr ⟨_,h⟩
    intro x y z hx hy
    obtain ⟨_,_,u⟩ := graphDown tr (x := f) hx
    obtain ⟨_,_,v⟩ := graphDown tr (x := f) hy
    exact congrArg Subtype.val (j _ _ _ u v)
  rintro ⟨r,j⟩
  constructor
  · intro y
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := (r y.val).mp hy
      obtain ⟨_,_,h⟩ := graphDown tr (x := f) hx
      exact ⟨_,h⟩
    rintro ⟨x,hx⟩
    exact (r y.val).mpr ⟨_,(graphIff tr _ _ _).mp hx⟩
  exact fun x y z hx hy => Subtype.ext
    (j _ _ _ ((graphIff tr _ _ _).mp hx) ((graphIff tr _ _ _).mp hy))

private theorem finiteImage (tr : transSet Vmem M) (cl : Closed M)
    {o : ↥M} (st : steps (B M) o) (empty : ∃ z, Omega.voidSet (B M) z)
    (t : ↥M) (ht : (B M) t o) (g : ↥t.val → ZFSet.{u})
    (gm : ∀ i, g i ∈ M) : ZFSet.range g ∈ M := by
  have wf : WellFounded (B M) := InvImage.wf (fun z : ↥M => z.val) ZFSet.mem_wf
  induction t using wf.induction with
  | h t ih =>
    rcases st t ht with h|⟨y,hy,s⟩
    · obtain ⟨z,hz⟩ := empty
      suffices ZFSet.range g = z.val by rw [this]; exact z.property
      apply ZFSet.ext
      intro x
      rw [ZFSet.mem_range]
      exact ⟨fun ⟨i,_⟩ => (h ⟨_,tr _ t.property _ i.property⟩ i.property).elim,
        fun hx => (hz ⟨_,tr _ z.property _ hx⟩ hx).elim⟩
    have yt := (s y).mpr (.inr rfl)
    let emb : ↥y.val → ↥t.val := fun i =>
      ⟨i.val,(s ⟨_,tr _ y.property _ i.property⟩).mpr (.inl i.property)⟩
    let r : ↥M := ⟨ZFSet.range (g ∘ emb),ih y yt hy _ (fun i => gm (emb i))⟩
    let b : ↥M := ⟨g ⟨y.val,yt⟩,gm _⟩
    obtain ⟨p,hp⟩ := cl.two b b
    obtain ⟨q,hq⟩ := cl.two r p
    obtain ⟨u,hu⟩ := cl.union q
    suffices ZFSet.range g = u.val by rw [this]; exact u.property
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_range]
    constructor
    · rintro ⟨i,rfl⟩
      apply (hu ⟨_,gm i⟩).mpr
      rcases (s ⟨_,tr _ t.property _ i.property⟩).mp i.property with h|h
      · exact ⟨r,(hq r).mpr (.inl rfl),ZFSet.mem_range.mpr ⟨⟨_,h⟩,rfl⟩⟩
      exact ⟨p,(hq p).mpr (.inr rfl),(hp _).mpr (.inl
        (Subtype.ext (congrArg g (Subtype.ext (congrArg (fun x : ↥M => x.val) h)))) )⟩
    intro hx
    obtain ⟨v,hv,hx'⟩ := (hu ⟨_,tr _ u.property _ hx⟩).mp hx
    rcases (hq v).mp hv with rfl|rfl
    · obtain ⟨i,hi⟩ := ZFSet.mem_range.mp (show x ∈ ZFSet.range (g ∘ emb) from hx')
      exact ⟨emb i,hi⟩
    exact ⟨⟨_,yt⟩,congrArg Subtype.val (((hp _).mp hx').elim id id).symm⟩

private theorem finiteBij (tr : transSet Vmem M) (cl : Closed M)
    {o : ↥M} (st : steps (B M) o) (empty : ∃ z, Omega.voidSet (B M) z)
    (t : ↥M) (ht : (B M) t o) {s f : ZFSet.{u}} (sm : s ⊆ M)
    (h : bij Vmem t.val s f) : s ∈ M ∧ f ∈ M := by
  choose g hg using fun i : ↥t.val => (h.1.1.2 i.val i.property).exists
  have gm (i) := sm ((h.2.1 _).mpr ⟨_,hg i⟩)
  constructor
  · have e : s = ZFSet.range g := by
      apply ZFSet.ext
      intro y
      refine (h.2.1 y).trans ?_
      rw [ZFSet.mem_range]
      constructor
      · rintro ⟨x,hx⟩
        have xt := (h.1.1.1 x).mpr ⟨_,hx⟩
        exact ⟨⟨x,xt⟩,(h.1.1.2 x xt).unique (hg ⟨x,xt⟩) hx⟩
      rintro ⟨i,rfl⟩
      exact ⟨_,hg i⟩
    rw [e]
    exact finiteImage tr cl st empty t ht g gm
  let p := fun i : ↥t.val => ZFSet.pair i.val (g i)
  have pm (i : ↥t.val) : p i ∈ M := by
    obtain ⟨z,hz⟩ := cl.pairEx ⟨_,tr _ t.property _ i.property⟩ ⟨_,gm i⟩
    exact (show z.val = p i from (groundPair M tr _ _ _).mp hz) ▸ z.property
  suffices f = ZFSet.range p by rw [this]; exact finiteImage tr cl st empty t ht p pm
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_range]
  constructor
  · intro hz
    obtain ⟨x,hx,y,hy⟩ := h.1.2 z hz
    exact ⟨⟨x,hx⟩,(congrArg (ZFSet.pair x)
      ((h.1.1.2 x hx).unique (hg ⟨x,hx⟩) ⟨z,hz,hy⟩)).trans ((pairs _ _ _).mp hy).symm⟩
  rintro ⟨i,rfl⟩
  exact (values _ _ _).mp (hg i)

private def existCf (E : A → A → Prop) :=
  ∀ a, isOrdSet E a → ∃! k, isCofinality E a k

private theorem existence : Supported.{u} fun M _ =>
    Core.satisfies (B M) choiceAx default → existCf (B M) := by
  let f : L.Sentence := univ ((Core.ordinal v0).imp (exist
    (Core.cofinality v1 v0 ⊓ univ ((Core.cofinality v2 v0).imp (Core.eq v0 v1)))))
  apply supportedBy f existCf
  · intro A _ E
    let _ := interpret E
    simp only [f,Core.satisfies,univClause,existClause,Formula.realize_imp,Formula.realize_inf,
      Hartogs.ro,cofReal,eqReal,Option.elim,existCf,ExistsUnique]
  exact fun E H ac a ha => (cofinalSequences E H ac a ha).1


private def j (inc : M ⊆ W) (x : ↥M) : ↥W := ⟨x.val,inc x.property⟩

private def covering (inc : M ⊆ W) :=
  ∀ (a t : ↥M) (s : ↥W), s.val ⊆ a.val → sameSize (B W) (j inc t) s →
    ∃ u : ↥M, s.val ⊆ u.val ∧ u.val ⊆ a.val ∧ bound (B M) t u

omit [Nonempty ↥W] in
private theorem compareModels (tr : transSet Vmem M) (tw : transSet Vmem W)
    (inc : M ⊆ W) (cl : Closed M) (lim : limits (B M))
    (cm : criteria (B M)) (cw : criteria (B W))
    (em : existCf (B M)) (ew : existCf (B W)) (cov : covering inc)
    (a k : ↥M) :
    (isInitial (B M) a ↔ isInitial (B W) (j inc a)) ∧
    (isCofinality (B M) a k ↔ isCofinality (B W) (j inc a) (j inc k)) := by
  obtain ⟨o,st,z,L⟩ := lim
  have ord (b : ↥M) := (ordAbs tr b).trans (ordAbs tw (j inc b)).symm
  have up {t s : ↥M} (h : sameSize (B M) t s) :
      sameSize (B W) (j inc t) (j inc s) := by
    obtain ⟨f,hf⟩ := h
    exact ⟨j inc f,(bijAbs tw _ _ _).mpr ((bijAbs tr _ _ _).mp hf)⟩
  have down {t : ↥M} {s : ↥W} (ht : (B M) t o) (sub : s.val ⊆ a.val)
      (h : sameSize (B W) (j inc t) s) :
      ∃ r : ↥M, r.val = s.val ∧ sameSize (B M) t r := by
    obtain ⟨f,hf⟩ := h
    have b := (bijAbs tw _ _ _).mp hf
    obtain ⟨sm,fm⟩ := finiteBij tr cl st z t ht (fun _ h => tr _ a.property _ (sub h)) b
    exact ⟨⟨_,sm⟩,rfl,⟨_,fm⟩,(bijAbs tr _ _ _).mpr b⟩
  constructor
  · constructor
    · intro h
      refine ⟨(ord a).mp h.1,?_⟩
      intro x hx bad
      let t : ↥M := ⟨x.val,tr _ a.property _ hx⟩
      have e : sameSize (B W) (j inc t) (j inc a) := (cw _ _).1 bad
      by_cases ht : (B M) t o
      · obtain ⟨r,rh,hr⟩ := down ht (fun _ h => h) e
        have eq : r = a := Subtype.ext rh
        subst r
        exact h.2 t hx ((cm _ _).1 hr)
      obtain ⟨u,au,ua,b⟩ := cov a t _ (fun _ h => h) e
      have eq : u = a := Subtype.ext (ZFSet.ext fun _ => ⟨fun h => ua h,fun h => au h⟩)
      subst u
      exact (L t a (ordMember h.1 hx) ht b).1 h hx
    exact fun h => ⟨(ord a).mpr h.1,fun t ht e => h.2 (j inc t) ht (up e)⟩
  have forward (l : ↥M) (c : isCofinality (B M) a l) :
      isCofinality (B W) (j inc a) (j inc l) := by
    obtain ⟨ol,⟨r,co,hr⟩,min⟩ := (cm a l).2.mp c
    refine (cw _ _).2.mpr ⟨(ord l).mp ol,⟨j inc r,
      (coAbs tw _ _).mpr ((coAbs tr _ _).mp co),up hr⟩,?_⟩
    rintro x hx ⟨s,cs,hs⟩
    let t : ↥M := ⟨x.val,tr _ l.property _ hx⟩
    have ca := (coAbs tw _ _).mp cs
    by_cases ht : (B M) t o
    · obtain ⟨b,hb,e⟩ := down (s := s) ht ca.2.1 hs
      refine min t hx ⟨b,(coAbs tr _ _).mpr ?_,e⟩
      rw [hb]
      exact ca
    obtain ⟨u,su,ua,b⟩ := cov a t s ca.2.1 hs
    apply (L t u (ordMember ol hx) ht b).2 a l c hx
    apply (coAbs tr _ _).mpr
    refine ⟨ca.1,ua,?_⟩
    intro y hy
    obtain ⟨w,hw,e⟩ := ca.2.2 y hy
    exact ⟨w,su hw,e⟩
  refine ⟨forward k,fun c => ?_⟩
  obtain ⟨s,co,_⟩ := c.1
  obtain ⟨l,h,_⟩ := em a ((ord a).mpr co.1)
  have e : l = k := Subtype.ext (congrArg (fun x : ↥W => x.val)
    ((ew _ co.1).unique (forward l h) c))
  exact e ▸ h


private def truthFor (C : Atomic.Codes) (N : Names.Codes) (φ : TupleForm 3)
    (M : ZFSet.{u}) [Nonempty ↥M] :=
  ∀ (P R : ↥M) (o G W : ZFSet.{u}), isForcing Vmem P.val R.val o →
    isGeneric Vmem M P.val R.val G → Preservation.Ext N M P.val G W →
    ∀ (v : Fin 3 → ↥M) (w : Fin 3 → ↥W), Matches N P.val G v w →
      (Core.truth (B W) φ w ↔ ∃ p : ↥M, p.val ∈ G ∧
        forces (B M) C P R Set.univ v (parse φ) Fin.elim0 p)

private theorem useCover (tr : transSet Vmem M) (inc : M ⊆ W)
    (ev : evaluations (M := ZFSet.{u}) Vmem N)
    (law : laws (B M) N) (ab : absolute Vmem N M) (cov : maps (B M) C N)
    (m : truthFor C N mapping M) (pt : truthFor C N point M)
    (P R o : ↥M) (G : ZFSet.{u}) (pos : isForcing (B M) P R o)
    (cc : ccc (B M) P R) (gen : isGeneric Vmem M P.val R.val G)
    (ext : Preservation.Ext N M P.val G W) : covering inc := by
  intro a t s sub size
  obtain ⟨f,g,r,_⟩ := size
  obtain ⟨τ,hm,n,v⟩ := (ext f.val).mp f.property
  let F : ↥M := ⟨τ,hm⟩
  have pos' := (groundPoset M tr P R o).mp pos
  have chk {x y} (h : check (B M) N o x y) :=
    And.intro (ev.1 _ _ pos'.2.1 _ _ ((ab.2.1 o x y).mp h))
      ((ev.2.2.1 _ _ _ G pos' gen.1).1 _ _ ((ab.2.1 o x y).mp h))
  have triple {φ} (h : truthFor C N φ M) {x y cx cy}
      (hx : check (B M) N o x cx) (hy : check (B M) N o y cy) :
      Core.truth (B W) φ ![f,j inc x,j inc y] ↔
      ∃ p : ↥M, p.val ∈ G ∧ forced (B M) C φ P R F cx cy p := by
    apply h P R o.val G W pos' gen ext ![F,cx,cy] ![f,j inc x,j inc y]
    intro i
    fin_cases i
    · exact ⟨n,v⟩
    · exact chk hx
    · exact chk hy
  obtain ⟨ct,ht,_⟩ := (law.2.2.1 o).1 t
  obtain ⟨ca,ha,_⟩ := (law.2.2.1 o).1 a
  have map : Core.truth (B W) mapping ![f,j inc t,j inc a] := by
    apply (graphFormulas (B W) ![f,j inc t,j inc a] 1 2 0).2.2.2.2.2.2.2.2.mpr
    refine ⟨g,?_⟩
    intro z hz
    obtain ⟨x,hx,y,hy⟩ := g.2 z hz
    exact ⟨x,hx,y,sub ((r y).mpr ⟨x,z,hz,hy⟩),hy⟩
  obtain ⟨p,pg,hp⟩ := (triple m ht ha).mp map
  obtain ⟨d,u,h,force⟩ := cov P R o p F t a ct ca pos cc (gen.1.1 _ pg)
    ((law.1 P F).mp ((ab.1 P F).mpr n)) ht ha hp
  refine ⟨u,?_,?_,h.2.2.2⟩
  · intro y hy
    let z : ↥W := ⟨y,inc (tr _ a.property _ (sub hy))⟩
    obtain ⟨x,hx⟩ := (r z).mp hy
    let i : ↥M := ⟨x.val,tr _ t.property _ ((g.1.1 x).mpr ⟨z,hx⟩)⟩
    obtain ⟨b,hb⟩ := (h.1.1.1 i).mp ((g.1.1 x).mpr ⟨z,hx⟩)
    obtain ⟨ci,hi,_⟩ := (law.2.2.1 o).1 i
    obtain ⟨cb,hc,_⟩ := (law.2.2.1 o).1 b
    have k := (triple pt hi hc).mpr ⟨p,pg,force i b ci cb hb hi hc⟩
    let _ := interpret (B W)
    unfold Core.truth point at k
    rw [univClause] at k
    specialize k z
    rw [Formula.realize_imp,realEval,memReal] at k
    exact (h.2.2.1 ⟨y,tr _ a.property _ (sub hy)⟩).mpr ⟨i,b,hb,k hx⟩
  intro y hy
  let z : ↥M := ⟨y,tr _ u.property _ hy⟩
  obtain ⟨i,b,hb,hy⟩ := (h.2.2.1 z).mp hy
  exact (((h.2.1 i b hb).2 z).mp hy).1

private def base (C : Atomic.Codes) (N : Names.Codes) (M : ZFSet.{u}) [Nonempty ↥M] :=
  laws (B M) N ∧ absolute Vmem N M ∧ extensionFacts N M ∧ conclusions (B M) C N

private theorem actual (l : laws (M := ZFSet.{u}) Vmem N)
    (ev : evaluations (M := ZFSet.{u}) Vmem N) (b : Supported.{u} (base C N))
    (truth : ∀ φ, Supported.{u} (truthFor C N φ)) :
    Supported.{u} (agreement N) := by
  have ex := weaken b (fun _ _ _ h => h.2.2.1)
  have pres := Preservation.finitePreserves l ex ∅ (by simp)
  have data := join criteriaSupport.{u} existence
  apply weaken (join b (join (truth mapping) (join (truth point)
    (join closedSupport (join limitsSupport (join data (join pres
      (Preservation.liftSupport l data))))))))
  rintro M _ tr ⟨⟨law,ab,facts,cov⟩,m,pt,cl,lim,⟨cm,em⟩,pr,ext⟩ ac P R o pos cc G gen W hw a k x y ea ek
  have po := (groundPoset M tr P R o).mp pos
  obtain ⟨U,hu,tw,inc,_⟩ := facts _ _ _ _ P.property R.property po gen.1
  have e : U = W := ZFSet.ext fun z => (hu z).trans (hw z).symm
  subst U
  let _ : Nonempty ↥W := ⟨x⟩
  have aw := (pr.2 P R o.val G po gen W hw).2 ac
  obtain ⟨cw,ew⟩ := ext P R o.val G po gen W hw
  rw [show x = j inc a from Subtype.ext ea.symm,show y = j inc k from Subtype.ext ek.symm]
  exact compareModels tr tw inc cl (lim ac) (cm ac) (cw aw) (em ac) (ew aw)
    (useCover tr inc ev law ab (cov ac).1 m pt P R o G pos cc gen hw) a k


private def stable (φ : TupleForm 3) :=
  ∀ (M W : ZFSet.{u}) [Nonempty ↥M] [Nonempty ↥W] (a k : ↥M) (b l : ↥W),
    (isInitial (B M) a ↔ isInitial (B W) b) ∧
    (isCofinality (B M) a k ↔ isCofinality (B W) b l) →
    (Core.truth (B M) φ ![a,a,k] ↔ Core.truth (B W) φ ![b,b,l])

private theorem stableCard : stable.{u} card := by
  intro M W _ _ a k b l h
  exact ((sizeRealize (B M) ![a,a,k] 1 1).2.2.1).trans
    (h.1.trans (sizeRealize (B W) ![b,b,l] 1 1).2.2.1.symm)

private theorem stableCf : stable.{u} cf := by
  intro M W _ _ a k b l h
  exact ((cofinalRealize (B M) ![a,a,k] 1 2).2.1).trans
    (h.2.trans (cofinalRealize (B W) ![b,b,l] 1 2).2.1.symm)

omit [Nonempty A] in
private theorem negTruth (E : A → A → Prop) (φ : TupleForm 3) (v : Fin 3 → A) :
    Core.truth E φ.not v ↔ ¬ Core.truth E φ v := by
  let _ := interpret E
  exact Formula.realize_not

private def localRule (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)
    (φ : TupleForm 3) (P R o p a k ca ck : A) :=
  Core.satisfies E choiceAx default → isForcing E P R o → ccc E P R → E p P →
    check E N o a ca → check E N o k ck → Core.truth E φ ![a,a,k] →
    forced E C φ P R ca ca ck p

private def ruleAll (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)
    (φ : TupleForm 3) := ∀ P R o p a k ca ck, localRule E C N φ P R o p a k ca ck

private def ruleFormula (N : Names.Codes) (φ : TupleForm 3) (T : TupleForm 6)
    (P R o p a k ca ck : α) :=
  (Formula.relabel Empty.elim choiceAx ⊓ posF P R o ⊓ chainF P R ⊓ mem p P ⊓
    useOne N.checkF o a ca ⊓ useOne N.checkF o k ck ⊓ Formula.relabel ![a,a,k] φ).imp
    (atF T P R p ca ca ck)

private theorem ruleReal {φ : TupleForm 3} {T : TupleForm 6} (h : CodesFor.{w} C φ T)
    (P R o p a k ca ck : α) (v : α → A) :
    sat (ruleFormula N φ T P R o p a k ca ck) v ↔
    localRule E C N φ (v P) (v R) (v o) (v p) (v a) (v k) (v ca) (v ck) := by
  let _ := interpret E
  have e : v ∘ (![a,a,k] : Fin 3 → α) = ![v a,v a,v k] := by
    funext i; fin_cases i <;> rfl
  simp only [ruleFormula,Formula.realize_imp,Formula.realize_inf,posReal,chainReal,
    memReal,oneReal,atReal h,Formula.realize_relabel,
    Unique.eq_default (v ∘ (Empty.elim : Empty → α)),e,localRule,check,and_imp]
  rfl

private theorem liftRule {φ : TupleForm 3}
    (h : Supported.{u} fun M _ => Countable ↥M → ruleAll (B M) C N φ) :
    ruleAll (A := ZFSet.{u}) Vmem C N φ ∧
    Supported.{u} fun M _ => ruleAll (B M) C N φ := by
  obtain ⟨S,sz,d⟩ := h
  obtain ⟨T,t⟩ := code.{u+1} C φ
  let f := ruleFormula N φ T (0 : Fin 8) 1 2 3 4 5 6 7
  have real {A : Type (u+1)} [Nonempty A] (E : A → A → Prop) :
      (∀ v, Core.truth E f v) ↔ ruleAll E C N φ := by
    constructor
    · intro r P R o p a k ca ck
      exact (ruleReal (E := E) (N := N) t (0 : Fin 8) 1 2 3 4 5 6 7
        ![P,R,o,p,a,k,ca,ck]).mp (r _)
    intro r v
    exact (ruleReal (E := E) (N := N) t (0 : Fin 8) 1 2 3 4 5 6 7 v).mpr
      (r _ _ _ _ _ _ _ _)
  have z := LocalTest.liftTest.{u} S f (by
    intro M g
    let _ := g.1
    exact (real (B M)).mpr (d M g.2.1 g.2.2.2.1 g.2.2.1))
  refine ⟨(real Vmem).mp (z.2 ?_),S,sz,fun M _ tr m => (real (B M)).mp (z.1 M tr m)⟩
  intro σ hs
  have a := ambient.{u} σ (sz hs)
  unfold Core.satisfies at a
  unfold Core.truth
  convert a using 1

private def forcingData (C : Atomic.Codes) (N : Names.Codes) :=
  ∀ {α : Type} (φ : Form α), ∃ f : Form (Specs.JointFoundations.FND02.Params α),
    supported.{u} (fun M _ => forcingConclusion C N φ f M)

private theorem forceStable (ev : evaluations (M := ZFSet.{u}) Vmem N)
    (b : Supported.{u} (base C N)) (agr : Supported.{u} (agreement N))
    (fd : forcingData.{u} C N) {φ : TupleForm 3} (h : stable.{u} φ) :
    ruleAll (A := ZFSet.{u}) Vmem C N φ ∧
    Supported.{u} fun M _ => ruleAll (B M) C N φ := by
  obtain ⟨f,hf⟩ := fd φ
  apply liftRule
  apply weaken (join b (join agr hf))
  rintro M _ tr ⟨⟨_,ab,ex,_⟩,same,fc⟩ count P R o p a k ca ck ac pos cc hp ha hk r
  have po := (groundPoset M tr P R o).mp pos
  have va := (ab.2.1 o a ca).mp ha
  have vk := (ab.2.1 o k ck).mp hk
  have names : ∀ i, name Vmem N P.val ((![ca,ca,ck] : Fin 3 → ↥M) i).val := by
    intro i
    fin_cases i
    · exact ev.1 _ _ po.2.1 _ _ va
    · exact ev.1 _ _ po.2.1 _ _ va
    · exact ev.1 _ _ po.2.1 _ _ vk
  apply ((fc P R o.val po ![ca,ca,ck] names).2.2.2 count p hp).mpr
  intro G gen _
  obtain ⟨W,hw,_,inc,_⟩ := ex _ _ _ _ P.property R.property po gen.1
  let _ : Nonempty ↥W := ⟨j inc a⟩
  refine ⟨W,hw,![j inc a,j inc a,j inc k],?_,(h M W a k _ _
    (same ac P R o pos cc G gen W hw a k (j inc a) (j inc k) rfl rfl)).mp r⟩
  have chk := (ev.2.2.1 _ _ _ G po gen.1).1
  intro i
  fin_cases i
  · exact chk _ _ va
  · exact chk _ _ va
  · exact chk _ _ vk


private def conditional (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)
    (φ : TupleForm 3) := Core.satisfies E choiceAx default → decides E C N φ

private theorem signed {φ : TupleForm 3} (ev : evaluations (M := ZFSet.{u}) Vmem N)
    (b : Supported.{u} (base C N)) (agr : Supported.{u} (agreement N))
    (fd : forcingData.{u} C N) (h : stable.{u} φ) :
    conditional (A := ZFSet.{u}) Vmem C N φ ∧
    Supported.{u} fun M _ => conditional (B M) C N φ := by
  have hn : stable.{u} φ.not := by
    intro M W _ _ a k x y z
    exact (negTruth _ _ _).trans ((not_congr (h M W a k x y z)).trans (negTruth _ _ _).symm)
  obtain ⟨vp,mp⟩ := forceStable ev b agr fd h
  obtain ⟨vn,mn⟩ := forceStable ev b agr fd hn
  have combine {A : Type (u+1)} [Nonempty A] (E : A → A → Prop)
      (x : ruleAll E C N φ) (y : ruleAll E C N φ.not)
      (ac : Core.satisfies E choiceAx default) : decides E C N φ := by
    intro P R o p a k ca ck pos cc hp ha hk
    exact ⟨x _ _ _ _ _ _ _ _ ac pos cc hp ha hk,fun r =>
      y _ _ _ _ _ _ _ _ ac pos cc hp ha hk ((negTruth _ _ _).mpr r)⟩
  exact ⟨combine Vmem vp vn,weaken (join mp mn) fun _ _ _ d => combine _ d.1 d.2⟩

private def both (E : A → A → Prop) (C : Atomic.Codes) (N : Names.Codes)
    (φ ψ : TupleForm 3) := Core.satisfies E choiceAx default →
      decides E C N φ ∧ decides E C N ψ

private theorem together {φ ψ : TupleForm 3}
    (h : conditional E C N φ) (k : conditional E C N ψ) : both E C N φ ψ :=
  fun ac => ⟨h ac,k ac⟩

private theorem assemble (ev : evaluations (M := ZFSet.{u}) Vmem N)
    (data : Supported.{u} (base C N)) (ag : Supported.{u} (agreement N))
    (fd : forcingData.{u} C N) {φ ψ : TupleForm 3} (h : stable.{u} φ) (k : stable.{u} ψ) :
    both (A := ZFSet.{u}) Vmem C N φ ψ ∧
    Supported.{u} (fun M _ => laws (B M) N ∧ absolute Vmem N M ∧ extensionFacts N M ∧
      both (B M) C N φ ψ ∧ agreement N M) := by
  have hc := signed ev data ag fd h
  have hf := signed ev data ag fd k
  refine ⟨together hc.1 hf.1,?_⟩
  apply weaken (join data (join ag (join hc.2 hf.2)))
  intro M _ _ d
  exact ⟨d.1.1,d.1.2.1,d.1.2.2.1,together d.2.2.1 d.2.2.2,d.2.1⟩

end CccProof
open CccProof
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)

theorem cccPreservation : preservation_type.{u} := by
  refine ⟨niceNames.{u},?_⟩
  obtain ⟨C,N,d⟩ := cccCover.{u}
  have data : Supported.{u} (base C N) := d.2.2.2.2.1
  have fd : forcingData.{u} C N := d.2.2.2.2.2.2
  have tf (φ : TupleForm 3) : Supported.{u} (truthFor C N φ) := by
    apply weaken (d.2.2.2.2.2.1 (parse φ))
    intro M _ _ z P R o G W po gen hw v w matchNames
    exact (parseCorrect (inner Vmem W) φ w Fin.elim0).symm.trans
      (z P R o G W po gen hw v w Fin.elim0 Fin.elim0 matchNames (fun i => Fin.elim0 i))
  have ag := actual d.1 d.2.1 data tf
  have r := assemble d.2.1 data ag fd stableCard stableCf
  exact ⟨C,N,d.1,d.2.1,d.2.2.1,r.1,r.2,fd⟩

end JointFoundations.FND02
