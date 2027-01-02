import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09c1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.WoodinSize
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Factor
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
open Reflection PC2D1.FND06.ExtenderTruth.Codes
open private extSet power two unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Stage.closure from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankModel
open private levelContains levelInduction from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.RankSizes
universe u w
namespace PC2D1.FND06.D01_09c1
noncomputable section
theorem woodinSize : size.{u} := WoodinSize.size

variable {V : Type u} [Nonempty V] {r R T : V → V → Prop} {δ K : V}
  {B : Base V V}

structure StageFacts (r : V → V → Prop) (δ K : V) : Prop where
  closed : Stage.Closed r K
  small : ∀ x, r x K → ∃ l, isCardOf r x l ∧ r l δ
  incl : setIncl r δ K

theorem stageFacts (Z : SetTheory.models r Core.ZFC)
    (hi : Core.satisfies r (Core.stronglyInaccessible ()) (fun _ => δ))
    (hh : hierarchy r R T) (dr : Def₂ r R) (hk : T δ K) : StageFacts r δ K := by
  have H : modelsZF r := fun σ h => Z σ (.inr h)
  have ac := Z _ (.inl rfl)
  obtain ⟨p,q,w⟩ := cumulativeHierarchy.{u}
  have h := w r H Fin.elim0
  have dp : Def₂ r (instanceRel r p Fin.elim0) := by
    intro β x y
    refine ⟨_,inferInstance,p,fun i => .inl (i.elim y (fun j => j.elim x Fin.elim0)),?_⟩
    intro s
    unfold instanceRel JointFoundations.FND02.satisfies
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|j)
    · rfl
    · rfl
    · exact Fin.elim0 j
  obtain ⟨L,hL,cl⟩ := Stage.closure H ac (fun _ => δ) () hi q Fin.elim0 p h
  have eq : K = L := Factor.levelEq H hh dr h dp hk hL
  subst K
  have sz := rankSizes r H ac (fun _ => δ) () hi q Fin.elim0 _ h
  refine ⟨cl,(sz.2 L hL).1,levelContains H h hL ?_⟩
  intro b A hb ha
  exact (levelInduction H (h.2.1 _ _ hL) h (fun a X ax hx ih =>
    ⟨sz.1 a X ax hx,levelContains H h hx fun c C hc hC => (ih c C hc hC).2⟩)
    b A hb ha).2

theorem envelope (H : modelsZF r) (cl : Stage.Closed r K)
    {a b} (ha : r a K) (hb : r b K) :
    ∃ P, r P K ∧ ∀ x y z, r x a → r y b → kuratowski r x y z → r z P := by
  obtain ⟨s,hs⟩ := two H a b
  obtain ⟨t,ht⟩ := unionSet H s
  obtain ⟨p,hp⟩ := power H t
  obtain ⟨q,hq⟩ := power H p
  refine ⟨q,cl.pow (cl.pow (cl.union (cl.pair ha hb hs) ht) hp) hq,?_⟩
  rintro x y z hx hy ⟨c,hc,d,hd,hz⟩
  have xt := (ht x).mpr ⟨a,(hs a).mpr (.inl rfl),hx⟩
  have yt := (ht y).mpr ⟨b,(hs b).mpr (.inr rfl),hy⟩
  apply (hq _).mpr
  intro i hi
  apply (hp _).mpr
  intro j hj
  rcases (hz i).mp hi with rfl|rfl
  · rcases (hc j).mp hj with rfl|rfl <;> exact xt
  · rcases (hd j).mp hj with rfl|rfl
    · exact xt
    · exact yt

theorem graphSmall (H : modelsZF B.r) (cl : Stage.Closed B.r K)
    (hs : B.r B.support K) (E : Extender B) : B.r E.graph K := by
  obtain ⟨P,hP⟩ := power H B.support
  have hp := cl.pow hs hP
  obtain ⟨A,ha,inc⟩ := envelope H cl hp hp
  apply cl.sub ha
  intro z hz
  obtain ⟨X,a,b,hx,hy,p⟩ := E.codes.2 z hz
  exact inc a b z ((hP a).mpr (fun x h => B.incl _ (hx.1 x h))) ((hP b).mpr hy.1) p

theorem noCover (H : modelsZF r) (ini : isInitial r δ) (s : StageFacts r δ K)
    {A} (ha : r A K) (i : injectsInto r δ A) : False := by
  obtain ⟨l,card,hl⟩ := s.small A ha
  exact ini.2 l hl (cantorBernstein r H δ l (injectionTrans H i (sizeInjections H card.2.1).1)
    (inclusionInjection H (ini.1.1 _ hl)))

theorem supportSmall (H : modelsZF B.r) (ini : isInitial B.r δ)
    (s : StageFacts B.r δ K) (E : Extender B) (he : B.r E.graph K) : B.r B.support δ := by
  obtain ⟨X,_,allX⟩ := E.laws.top 1
  obtain ⟨a,d,_,hd,p,hp,c,hc,t,ht,ep⟩ := E.codes.1 X
  have eq : d = B.support := by
    apply extSet H
    intro x
    exact ⟨hd.1 x,fun hx => (hd.2 ⟨x,hx⟩).mpr ((allX (fun _ => ⟨x,hx⟩)).mp trivial)⟩
  have dl := s.closed.tr _ (s.closed.tr _ (s.closed.tr _ he _ hp) _ ((ep t).mpr (.inr rfl)))
    d ((ht d).mpr (.inr rfl))
  rw [eq] at dl
  have os := (ordinalRealize B.r (fun _ => B.support) ()).2.1.mp B.large.ord
  rcases (ordinalComparison _ H B.support δ os ini.1).1 with h|h|h
  · exact h
  · exact (noCover H ini s dl (inclusionInjection H (by rw [h]; exact fun _ => id))).elim
  · exact (noCover H ini s dl (inclusionInjection H (os.1 δ h))).elim

theorem boundedPairs (U : UniverseBase B) (H : modelsZF B.r)
    (cl : Stage.Closed B.r K) (hs : B.r B.support K) {a} (ha : B.r a K) :
    ∃ A, B.r A K ∧ (∀ p, B.r p A → ∃ x : Rep B, pairCode x p) ∧
      ∀ f : Fn B, (∀ i, B.r (value f i) a) → ∀ b : B.Lg, ∃ p, B.r p A ∧ pairCode (f,b) p := by
  obtain ⟨P,hp,inc⟩ := envelope H cl (cl.tr _ hs _ B.lt) ha
  obtain ⟨F,hf⟩ := power H P
  obtain ⟨Q,hq,pack⟩ := envelope H cl (cl.pow hp hf) hs
  let S := fun p => ∃ f b, graphOn B.r f B.κ ∧ B.r b B.support ∧ kuratowski B.r f b p
  have ds : D B.r (fun s : Unit → V => S (s ())) := by
    unfold S
    repeat' first | apply fnD | apply memC | apply pairD | apply D.and | apply D.ex
  obtain ⟨A,hA⟩ := Factor.Tree.subset H Q S ds
  refine ⟨A,cl.sub hq (fun x h => ((hA x).mp h).1),?_,?_⟩
  · intro p h
    obtain ⟨_,f,b,g,hb,k⟩ := (hA p).mp h
    exact ⟨(⟨f,(fnReal U f).mp g⟩,⟨b,hb⟩),k⟩
  intro f into b
  have g := (fnReal U _).mpr f.property
  have ff : B.r f.val F := by
    apply (hf _).mpr
    intro p h
    obtain ⟨i,hi,y,k⟩ := g.2 p h
    have e := (valReal U f ⟨i,hi⟩ y).mp ⟨p,h,k⟩
    exact inc i y p hi (by rw [← e]; exact into _) k
  obtain ⟨p,k⟩ := pairTotal H (f,b)
  exact ⟨p,(hA _).mpr ⟨pack _ _ _ ff b.property k,_,_,g,b.property,k⟩,k⟩

open private minimalMember from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

variable {M : Set V} {j : V → M}
theorem imageOrd (H : modelsZF B.r) (C : Core.classEmbedding B.r M j)
    {a} (oa : isOrdSet B.r a) : isOrdSet B.r (j a).val := by
  let : Nonempty M := ⟨j a⟩
  have o := (ordinalRealize (Factor.rel B M) (fun _ => j a) ()).2.1.mp
    ((C.2.2 (Core.ordinal (0 : Fin 1)) (fun _ => a)).mp
      ((ordinalRealize B.r (fun _ => a) ()).2.1.mpr oa))
  have tr (x : M) (t : Core.transSet (Factor.rel B M) x) : Core.transSet B.r x.val := by
    intro y hy z hz
    have m := C.1 hy x.property
    exact t ⟨y,m⟩ hy ⟨z,C.1 hz m⟩ hz
  exact ordOfTransitiveMembers H (tr _ o.1) fun x hx =>
    tr ⟨x,C.1 hx (j a).property⟩ (ordMember o hx).1

theorem imageGe (H : modelsZF B.r) (C : Core.classEmbedding B.r M j)
    {a} (oa : isOrdSet B.r a) : setIncl B.r a (j a).val := by
  have mem := classMap_mem (C.2.2 (Core.mem (0 : Fin 2) 1))
  have oj := imageOrd (B := B) H C oa
  obtain ⟨g,_,eg⟩ := Factor.restrictH (B := B) C a
  let bad := fun x => ∃ y, graphValue B.r g x y ∧ B.r y x
  obtain ⟨d,hd⟩ := Factor.Tree.subset H a bad (by
    unfold bad
    repeat' first | apply graphC | apply D.mem | apply D.and | apply D.ex)
  have fail (x) (hx : B.r x a) (h : B.r (j x).val x) : False := by
    obtain ⟨t,ht,mn⟩ := minimalMember H d ⟨x,(hd x).mpr ⟨hx,_,(eg _ _).mpr ⟨hx,rfl⟩,h⟩⟩
    obtain ⟨ta,y,gy,yt⟩ := (hd t).mp ht
    obtain ⟨_,rfl⟩ := (eg _ _).mp gy
    have ya := oa.1 t ta _ yt
    exact mn _ ((hd _).mpr ⟨ya,_,(eg _ _).mpr ⟨ya,rfl⟩,(mem _ _).mp yt⟩) yt
  intro x hx
  have m := (mem _ _).mp hx
  rcases (ordinalComparison _ H x (j x).val (ordMember oa hx) (ordMember oj m)).1 with h|h|h
  · exact oj.1 _ m _ h
  · exact h.symm ▸ m
  · exact (fail x hx h).elim

/-- The map out of the quotient has set restrictions on coded representatives. -/
def CodedCollapse {E : Short B} {rank : Rep B → Ordinal.{w}}
    (c : Ult E rank ≃ M) :=
  ∀ A, (∀ p, B.r p A → ∃ x : Rep B, pairCode x p) →
    ∃ g, graphOn B.r g A ∧ ∀ p y, graphValue B.r g p y ↔
      B.r p A ∧ ∃ x : Rep B, pairCode x p ∧ y = (c (name E rank x)).val

variable {E : Short B} {rank : Rep B → Ordinal.{w}}
  {c : Ult E rank ≃ M}

theorem imageSmall (U : UniverseBase B) (Z : SetTheory.models B.r Core.ZFC)
    (C : Core.classEmbedding B.r M j) (ini : isInitial B.r δ)
    (s : StageFacts B.r δ K) (hs : B.r B.support δ)
    (coded : CodedCollapse c)
    (bounded : ∀ a x, B.r x (j a).val → ∀ d, B.r d a →
      ∃ (f : Fn B) (b : B.Lg), x = (c (name E rank (f,b))).val ∧ ∀ i, B.r (value f i) a)
    {a d} (ha : B.r a δ) (hd : B.r d a) : B.r (j a).val δ := by
  have H : modelsZF B.r := fun σ h => Z σ (.inr h)
  have oj := imageOrd (B := B) H C (ordMember ini.1 ha)
  by_contra ne
  have sub : setIncl B.r δ (j a).val := by
    have cmp := ordinalComparison _ H δ (j a).val ini.1 oj
    apply cmp.2.2.2.1.mpr
    rcases cmp.1 with h|h|h
    · exact .inl h
    · exact .inr h
    · exact (ne h).elim
  obtain ⟨A,hA,dom,pack⟩ := boundedPairs U H s.closed (s.incl _ hs) (s.incl _ ha)
  obtain ⟨g,hg,eg⟩ := coded A dom
  obtain ⟨t,gt,et⟩ := Factor.Tree.select H (Z _ (.inl rfl)) δ
    (fun x y => graphValue B.r g y x) (fun i k => graphC _ g k i) (by
      intro x hx
      obtain ⟨f,b,eq,hf⟩ := bounded a x (sub x hx) d hd
      obtain ⟨p,hp,k⟩ := pack f hf b
      exact ⟨p,(eg _ _).mpr ⟨hp,_,k,eq⟩⟩)
  exact noCover H ini s hA ⟨t,gt,fun x y h => ((eg _ _).mp (et x y h)).1,
    fun x y z hx hy => (hg.1.2 z ((eg _ _).mp (et _ _ hx)).1).unique (et _ _ hx) (et _ _ hy)⟩

open FirstOrder.Language
theorem fixationOfCollapse (U : UniverseBase B) (Z : SetTheory.models B.r Core.ZFC)
    (W : Woodin.IsWoodin B.r δ) (hh : hierarchy B.r R T) (dr : Def₂ B.r R)
    (hk : T δ K) (F : Extender B) (hF : B.r F.graph K)
    {ρ : Rep B → Ordinal.{w}} (e : Ult F.toShort ρ ≃ M)
    (C : Core.classEmbedding B.r M j) (coded : CodedCollapse e)
    (iso : ∀ x y, edge F.toShort ρ x y ↔ B.r (e x).val (e y).val)
    (const : ∀ q (f : Fn B), (∀ i, value f i = q) → ∀ b,
      e (name F.toShort ρ (f,b)) = j q) : (j δ).val = δ := by
  have H : modelsZF B.r := fun σ h => Z σ (.inr h)
  have ac := Z _ (.inl rfl)
  have hi := (woodinSize B.r Z δ W).1
  have s := stageFacts Z hi hh dr hk
  have hs := supportSmall H W.1 s F hF
  have kd := W.1.1.1 _ hs _ B.lt
  obtain ⟨fr,build⟩ := classUltrapower U Z F.toShort F.graph F.codes
  have L := (build ρ).1
  obtain ⟨f,i,hf,fi,_,_⟩ := L.embedding
  obtain ⟨I,S⟩ := SeedOrdinal.seeds fr F.toShort ρ f i hf fi
  let b : B.Lg := ⟨B.κ,B.lt⟩
  have bd (a x) (hx : B.r x (j a).val) (d) (hd : B.r d a) :
      ∃ (g : Fn B) (y : B.Lg), x = (e (name F.toShort ρ (g,y))).val ∧
        ∀ t, B.r (value g t) a := by
    obtain ⟨u,hu⟩ := e.surjective ⟨x,C.1 hx (j a).property⟩
    have m : edge F.toShort ρ u (name F.toShort ρ (f a,b)) := by
      rw [iso,hu,const a _ (hf a)]
      exact hx
    obtain ⟨g,y,rfl,hg⟩ := S.bounded _ _ _ m d
    refine ⟨g,y,congrArg Subtype.val hu.symm,fun t => ?_⟩
    rcases hg t with h|⟨v,h⟩
    · rw [h]; exact hd
    · rwa [U.rel,hf] at h
  have oj := imageOrd (B := B) H C W.1.1
  have sub := imageGe (B := B) H C W.1.1
  rcases (ordinalComparison _ H δ (j δ).val W.1.1 oj).2.2.2.1.mp sub with lt|eq
  · obtain ⟨g,y,eq,hg⟩ := bd δ δ lt B.κ kd
    let _ := Core.interpret B.r
    simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
      Formula.realize_inf] at hi
    obtain ⟨inf,reg⟩ := (cofinalRealize B.r (fun _ => δ) () ()).2.2.mp hi.1.1
    obtain ⟨ini,o,ho,so⟩ := (sizeRealize B.r (fun _ => δ) () ()).2.2.2.mp inf
    have gg := (fnReal U _).mpr g.property
    obtain ⟨a,ha,into⟩ := shortSequenceBound B.r H ac δ o ini ho so reg B.κ g.val kd gg
      (by
        intro t z hz
        have ht := (gg.1.1 t).mpr ⟨z,hz⟩
        rw [← (valReal U g ⟨t,ht⟩ z).mp hz]
        exact hg _)
    have hga (t : B.K) := into t.val (value g t) ((valReal U g t _).mpr rfl)
    have ma : edge F.toShort ρ (name F.toShort ρ (g,y)) (name F.toShort ρ (f a,b)) := by
      apply (L.member _ _).mpr
      apply (memIff fr F.toShort _ _).mpr
      apply (bigTrue F.toShort).mono
      intro w _
      change B.s (value g (w y)) (value (f a) (w b))
      rw [U.rel,hf]
      exact hga _
    rw [iso,const a _ (hf a),← eq] at ma
    obtain ⟨t,ht⟩ := (D01_09a1.onUniverse.{u,0} U Z F).2.1.2
    have ja := imageSmall U Z C ini s hs coded bd ha (hga ⟨t,ht.2⟩)
    exact ((ordinalComparison _ H δ (j a).val ini.1
      (imageOrd (B := B) H C (ordMember ini.1 ha))).2.1 ma).2 ja |>.elim
  · exact eq.symm

/-- A coded inverse collapse agrees with the transitive presentation on
a transitive set. Minimality is used inside the ground model. -/
theorem rigid (H : modelsZF B.r) (coded : CodedCollapse c)
    (iso : ∀ x y, edge E rank x y ↔ B.r (c x).val (c y).val)
    {a : V} (tr : Core.transSet B.r a) (e : Below B.r a → Rep B)
    (present : ∃ g, graphOn B.r g a ∧ ∀ i, ∃ p, graphValue B.r g i.val p ∧ pairCode (e i) p)
    (seg : ∀ i y, edge E rank y (name E rank (e i)) ↔
      ∃ t, B.r t.val i.val ∧ y = name E rank (e t))
    (down : Core.transitiveTarget B.r M) :
    ∀ i, (c (name E rank (e i))).val = i.val := by
  obtain ⟨g,hg,eg⟩ := present
  obtain ⟨A,hA,_⟩ := existsRange B.r H g
  obtain ⟨f,hf,ef⟩ := coded A (by
    intro p hp
    obtain ⟨x,hx⟩ := (hA p).mp hp
    have xa := (hg.1.1 x).mpr ⟨p,hx⟩
    obtain ⟨q,hq,k⟩ := eg ⟨x,xa⟩
    exact ⟨_,(hg.1.2 x xa).unique hq hx ▸ k⟩)
  let bad := fun x => ∃ p y, graphValue B.r g x p ∧ graphValue B.r f p y ∧ ¬ y = x
  obtain ⟨d,hd⟩ := Factor.Tree.subset H a bad (by
    unfold bad
    repeat' first | apply graphC | apply D01_09a1.equalD | apply D.neg | apply D.and | apply D.ex)
  have test (i : Below B.r a) : B.r i.val d ↔ (c (name E rank (e i))).val ≠ i.val := by
    obtain ⟨p,hp,k⟩ := eg i
    have pa := (hA p).mpr ⟨_,hp⟩
    have ev := (ef _ _).mpr ⟨pa,e i,k,rfl⟩
    constructor
    · intro hi
      obtain ⟨_,q,y,hq,hy,ne⟩ := (hd _).mp hi
      obtain rfl := (hg.1.2 _ i.property).unique hq hp
      exact (hf.1.2 _ pa).unique hy ev ▸ ne
    · exact fun ne => (hd _).mpr ⟨i.property,p,_,hp,ev,ne⟩
  intro i
  by_contra ne
  obtain ⟨x,hx,mn⟩ := minimalMember H d ⟨_,(test i).mpr ne⟩
  let t : Below B.r a := ⟨x,((hd x).mp hx).1⟩
  have eq (v : Below B.r a) (h : B.r v.val x) : (c (name E rank (e v))).val = v.val :=
    Classical.byContradiction fun n => mn _ ((test v).mpr n) h
  apply (test t).mp hx
  apply extSet H
  intro y
  constructor
  · intro hy
    obtain ⟨z,hz⟩ := c.surjective ⟨y,down hy (c _).property⟩
    have m : edge E rank z (name E rank (e t)) := (iso _ _).mpr (by rw [hz]; exact hy)
    obtain ⟨v,hv,rfl⟩ := (seg t z).mp m
    have e' : y = v.val := (congrArg Subtype.val hz.symm).trans (eq v hv)
    rw [e']
    exact hv
  · intro hy
    let v : Below B.r a := ⟨y,tr _ t.property _ hy⟩
    have m := (iso _ _).mp ((seg t _).mpr ⟨v,hy,rfl⟩)
    rwa [eq v hy] at m

theorem seedFixed (H : modelsZF B.r) (coded : CodedCollapse c)
    (iso : ∀ x y, edge E rank x y ↔ B.r (c x).val (c y).val)
    (down : Core.transitiveTarget B.r M)
    {i : V → Ult E rank} {I} (S : SeedOrdinal.Conclusions E rank i I) :
    ∀ b, (c (name E rank (I,b))).val = b.val := by
  apply rigid H coded iso (SeedOrdinal.transitive B.large.ord)
    (fun b => (I,b)) _ S.initial down
  let P := fun x y => kuratowski B.r I.val x y
  have dp : Def₂ B.r P := by
    intro α x y
    exact (pairD B.r (0 : Fin 3) 1 2).sub ![.inr I.val,.inl x,.inl y]
  obtain ⟨g,hg,eg⟩ := restriction H @dp B.support (fun x _ => pairExists _ H I.val x)
  refine ⟨g,hg,fun b => ?_⟩
  obtain ⟨p,hp⟩ := (hg.1.1 b.val).mp b.property
  exact ⟨p,hp,((eg _ _).mp hp).2⟩

structure Realization (E : Short B) (rank : Rep B → Ordinal.{w}) (M : Set V)
    (j : V → M) (c : Ult E rank ≃ M) : Prop where
  emb : Core.classEmbedding B.r M j
  crit : Core.criticalPoint B.r M j B.κ
  coded : CodedCollapse c
  iso : ∀ x y, edge E rank x y ↔ B.r (c x).val (c y).val
  const : ∀ q (f : Fn B), (∀ i, value f i = q) → ∀ b, c (name E rank (f,b)) = j q

theorem Realization.collapsed (h : Realization E rank M j c) : Collapsed E rank M j :=
  ⟨h.emb,h.crit,c,h.iso,h.const⟩

theorem witnessData (U : UniverseBase B) (Z : SetTheory.models B.r Core.ZFC)
    (F : Extender B) {H a} (ha : isOrdSet B.r a) (w : Woodin.Witness F H a)
    {ρ : Rep B → Ordinal.{w}} {e : Ult F.toShort ρ ≃ M} (real : Realization F.toShort ρ M j e) :
    (a = (j B.κ).val ∨ B.r a (j B.κ).val) ∧
    (∃ A, (∀ i, B.r i A ↔ B.r i H ∧ B.r i B.κ) ∧
      ∀ i, B.r i a → (B.r i (j A).val ↔ B.r i H)) ∧
    ∀ ξ, B.r ξ a → ∀ X, setIncl B.r X ξ → X ∈ M := by
  have z : modelsZF B.r := fun σ h => Z σ (.inr h)
  obtain ⟨fr,build⟩ := classUltrapower U Z F.toShort F.graph F.codes
  have L := (build ρ).1
  obtain ⟨f,i,hf,_,_,_⟩ := L.embedding
  obtain ⟨A,t,hA,⟨g,seg⟩,height,sub,tr⟩ := w
  let N := name F.toShort ρ
  have fixed : ∀ b, (e (N (t b))).val = b.val := by
    apply rigid z real.coded real.iso ha.1 t g _ real.emb.1
    rintro b ⟨_,y,rfl⟩
    change edge F.toShort ρ (N y) (N (t b)) ↔ ∃ v, B.r v.val b.val ∧ N y = N (t v)
    simp only [N,L.member,L.equal,seg]
  have test (b) (q) : Woodin.InImage F.toShort (t b) q ↔ B.r b.val (j q).val := by
    constructor
    · intro h
      have m := (real.iso _ _).mp ((L.member _ _).mpr (h _ (hf q) ⟨B.κ,B.lt⟩))
      rwa [fixed b,real.const q _ (hf q)] at m
    · intro h k hk y
      apply (L.member _ _).mp
      rw [real.iso,fixed b,real.const q k hk]
      exact h
  refine ⟨?_,⟨A,hA,fun x hx => (test ⟨x,hx⟩ A).symm.trans (tr _)⟩,?_⟩
  · have ok := (ordinalRealize B.r (fun _ => B.κ) ()).2.1.mp B.small.ord
    exact Or.symm ((ordinalComparison _ z _ _ ha
      (imageOrd (B := B) z real.emb ok)).2.2.2.1.mp (fun x hx => (test ⟨x,hx⟩ _).mp (height _)))
  intro ξ hξ X hX
  obtain ⟨x,hx⟩ := sub ξ hξ X hX
  suffices eq : X = (e (N x)).val by rw [eq]; exact (e _).property
  apply extSet z
  intro y
  constructor
  · intro hy
    let b : Below B.r a := ⟨y,ha.1 ξ hξ y (hX y hy)⟩
    have h := (real.iso _ _).mp ((L.member _ _).mpr ((hx (t b)).mpr
      ⟨b,hy,(L.equal _ _).mp rfl⟩))
    rwa [fixed b] at h
  · intro hy
    obtain ⟨⟨_,v,rfl⟩,hv⟩ := e.surjective ⟨y,real.emb.1 hy (e _).property⟩
    have eq : (e (N v)).val = y := congrArg Subtype.val hv
    have m : edge F.toShort ρ (N v) (N x) := (real.iso _ _).mpr (by rw [eq]; exact hy)
    obtain ⟨b,hb,k⟩ := (hx v).mp ((L.member _ _).mp m)
    have h : N v = N (t b) := (L.equal _ _).mpr k
    rw [← eq,h,fixed]
    exact hb

theorem presentIff (H : modelsZF B.r) (real : Realization E rank M j c)
    {i : V → Ult E rank} {I} (S : SeedOrdinal.Conclusions E rank i I)
    {A} (sub : setIncl B.r A B.support) : Factor.Present E rank I A ↔ A ∈ M := by
  have fixed := seedFixed H real.coded real.iso real.emb.1 S
  constructor
  · rintro ⟨x,hx⟩
    suffices eq : A = (c x).val by rw [eq]; exact (c _).property
    apply extSet H
    intro y
    constructor
    · intro hy
      let b : B.Lg := ⟨y,sub _ hy⟩
      have m := (real.iso _ _).mp ((hx _).mpr ⟨b,hy,rfl⟩)
      rwa [fixed b] at m
    · intro hy
      obtain ⟨v,hv⟩ := c.surjective ⟨y,real.emb.1 hy (c x).property⟩
      obtain ⟨b,hb,rfl⟩ := (hx v).mp ((real.iso _ _).mpr (by rw [hv]; exact hy))
      have eq : y = b.val := (congrArg Subtype.val hv.symm).trans (fixed b)
      rwa [eq]
  · intro hA
    obtain ⟨x,hx⟩ := c.surjective ⟨A,hA⟩
    refine ⟨x,fun y => (real.iso y x).trans ?_⟩
    rw [hx]
    constructor
    · intro hy
      let b : B.Lg := ⟨_,sub _ hy⟩
      exact ⟨b,hy,c.injective (Subtype.ext (fixed b).symm)⟩
    · rintro ⟨b,hb,rfl⟩
      rw [fixed]
      exact hb

theorem traceAt (U : UniverseBase B) (Z : SetTheory.models B.r Core.ZFC)
    (F : Extender B) {ρ : Rep B → Ordinal.{w}} {e : Ult F.toShort ρ ≃ M}
    (real : Realization F.toShort ρ M j e) :
    Factor.Trace j F.toShort ∧ (B.support = (j B.κ).val ∨ B.r B.support (j B.κ).val) := by
  have z : modelsZF B.r := fun σ h => Z σ (.inr h)
  obtain ⟨fr,build⟩ := classUltrapower U Z F.toShort F.graph F.codes
  obtain ⟨f,i,hf,fi,_,_⟩ := (build ρ).1.embedding
  obtain ⟨I,S⟩ := SeedOrdinal.seeds fr F.toShort ρ f i hf fi
  have fixed := seedFixed z real.coded real.iso real.emb.1 S
  have comm (q) : e (i q) = j q := by rw [fi q ⟨B.κ,B.lt⟩,real.const q _ (hf q)]
  constructor
  · intro X q hq b
    have t := S.trace X q (fun v => by rw [U.rel,U.coord]; exact (hq.2 v).symm) 0 (fun _ => b)
    change edge F.toShort ρ (name F.toShort ρ (I,b)) (i q) ↔ b ∈ F.image X at t
    rw [real.iso,fixed,comm] at t
    exact t.symm
  · have ok := (ordinalRealize B.r (fun _ => B.κ) ()).2.1.mp B.small.ord
    have os := (ordinalRealize B.r (fun _ => B.support) ()).2.1.mp B.large.ord
    apply Or.symm
    apply (ordinalComparison _ z _ _ os (imageOrd (B := B) z real.emb ok)).2.2.2.1.mp
    intro x hx
    have h := (real.iso _ _).mp (S.height.2 ⟨x,hx⟩)
    rwa [fixed,comm,U.cut] at h

/-- Remaining uniform construction of the internally collapsed quotient. -/
def Realizes : Prop :=
  ∀ {V : Type u} [Nonempty V] {B : Base V V}, UniverseBase B →
    SetTheory.models B.r Core.ZFC → ∀ (F : Extender B) (ρ : Rep B → Ordinal.{w}),
      ∃ M j e, Realization F.toShort ρ M j e

theorem fixOfRealizes (real : Realizes.{u,w}) : fixation.{u,w} := by
  intro V _ B U Z δ W R T hh dr K hk F hF ρ
  obtain ⟨M,j,e,h⟩ := real U Z F ρ
  exact ⟨M,j,h.collapsed,fixationOfCollapse U Z W hh dr hk F hF e h.emb h.coded h.iso h.const⟩

open Factor

/-- A graph in the ambient model, tested only on the indicated square. -/
structure Square (r : V → V → Prop) (a g : V) : Prop where
  total : ∀ x y, r x a → r y a → ∃ z, r z a ∧ Codes.join r g x y z
  onto : ∀ z, r z a → ∃ x y, r x a ∧ r y a ∧ Codes.join r g x y z
  compare : ∀ x y z i k t, r x a → r y a → r z a → r i a → r k a → r t a →
    Codes.join r g x y z → Codes.join r g i k t →
      (z = t ↔ x = i ∧ y = k) ∧ (r z t ↔ PairBefore r x y i k)

theorem imageSquare (H : modelsZF B.r) (C : Core.classEmbedding B.r M j) :
    ∃ g, Square B.r (j B.support).val g := by
  obtain ⟨g,cg⟩ := coding (B := B) H
  have sq : Square B.r B.support g := by
    constructor
    · intro x y hx hy
      let a : B.Lg := ⟨x,hx⟩
      let b : B.Lg := ⟨y,hy⟩
      exact ⟨_,(B.large.pair a b).property,(cg _ _ _).mpr ⟨a,b,rfl,rfl,rfl⟩⟩
    · intro z hz
      obtain ⟨a,b,e⟩ := B.large.onto ⟨z,hz⟩
      exact ⟨_,_,a.property,b.property,(cg _ _ _).mpr ⟨a,b,rfl,rfl,congrArg Subtype.val e⟩⟩
    · intro x y z i k t _ _ _ _ _ _ h l
      obtain ⟨a,b,rfl,rfl,rfl⟩ := (cg _ _ _).mp h
      obtain ⟨u,v,rfl,rfl,rfl⟩ := (cg _ _ _).mp l
      refine ⟨?_,B.large.order _ _ _ _⟩
      simp only [Subtype.val_inj]
      exact ⟨B.large.inj _ _ _ _,by rintro ⟨rfl,rfl⟩; rfl⟩
  let _ : Nonempty M := ⟨j B.κ⟩
  have trans : Both B j (fun _ : Unit → V => Square B.r B.support g)
      (fun _ => Square (rel B M) (j B.support) (j g)) := by
    have mk {W : Type u} [Nonempty W] (s : W → W → Prop) (a f : W) :
        Square s a f ↔
        (∀ x y, s x a → s y a → ∃ z, s z a ∧ Codes.join s f x y z) ∧
        (∀ z, s z a → ∃ x y, s x a ∧ s y a ∧ Codes.join s f x y z) ∧
        (∀ x y z i k t, s x a → s y a → s z a → s i a → s k a → s t a →
          Codes.join s f x y z → Codes.join s f i k t →
            (z = t ↔ x = i ∧ y = k) ∧ (s z t ↔ PairBefore s x y i k)) :=
      ⟨fun h => ⟨h.total,h.onto,h.compare⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
    simp only [mk]
    repeat' first | apply Both.joins | apply Both.before | apply Both.eq | apply Both.mem |
      apply Both.bound | apply Both.and | apply Both.imp | apply Both.iffB | apply Both.ex | apply Both.all
  have q := (Both.transport C trans).mp (fun _ => sq) (fun _ => j B.κ)
  let lift := fun x (hx : B.r x (j B.support).val) => (⟨x,C.1 hx (j B.support).property⟩ : M)
  refine ⟨(j g).val,?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨z,hz,p⟩ := q.total (lift x hx) (lift y hy) hx hy
    exact ⟨_,hz,(joinAbs C _ _ _ _).mpr p⟩
  · intro z hz
    obtain ⟨x,y,hx,hy,p⟩ := q.onto (lift z hz) hz
    exact ⟨_,_,hx,hy,(joinAbs C _ _ _ _).mpr p⟩
  · intro x y z i k t hx hy hz hi hk ht h l
    have d := q.compare (lift x hx) (lift y hy) (lift z hz) (lift i hi) (lift k hk) (lift t ht)
      hx hy hz hi hk ht ((joinAbs C _ _ _ _).mp h) ((joinAbs C _ _ _ _).mp l)
    exact ⟨by simpa only [Subtype.ext_iff,lift] using d.1,
      d.2.trans (beforeAbs (B := B) _ _ _ _)⟩

open private higher from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CofinalSequences

omit [Nonempty V] in
theorem beforeBound {a x y i k} (oa : isOrdSet r a) (hx : r x a) (hy : r y a)
    (p : PairBefore r i k x y) : r i a ∧ r k a := by
  obtain ⟨s,t,hs,ht,l⟩ := p
  have ta : r t a := by rcases ht with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
  have sa : r s a := by
    rcases l with l|⟨rfl,_⟩
    · exact oa.1 t ta s l
    · exact ta
  rcases hs with ⟨rfl,e|l⟩|⟨rfl,l⟩
  · exact ⟨sa,e.symm ▸ sa⟩
  · exact ⟨sa,oa.1 _ sa _ l⟩
  · exact ⟨oa.1 _ sa _ l,sa⟩

theorem restrictSquare (Z : SetTheory.models r Core.ZFC) {a g}
    (sq : Square r a g) (oa : isOrdSet r a) (sub : setIncl r δ a)
    (hi : Core.satisfies r (Core.stronglyInaccessible ()) (fun _ => δ)) : Square r δ g := by
  have H : modelsZF r := fun σ h => Z σ (.inr h)
  have ac := Z _ (.inl rfl)
  obtain ⟨R,T,hh,dr⟩ := hierarchyExists H
  have ini : isInitial r δ ∧ ∃ o, Omega.leastInductive r o ∧ setIncl r o δ := by
    let _ := Core.interpret r
    simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
      Formula.realize_inf] at hi
    exact (sizeRealize r (fun _ => δ) () ()).2.2.2.mp
      ((cofinalRealize r (fun _ => δ) () ()).2.2.mp hi.1.1).1
  obtain ⟨id',o,ho,os⟩ := ini
  have od := id'.1
  have lim := infiniteInitialLimit r H δ o id' ho os
  obtain ⟨L,hL,_⟩ := hh.2.2.1 _ od
  have s := stageFacts Z hi hh dr hL
  have tot (x y) (hx : r x δ) (hy : r y δ) : ∃ z, r z δ ∧ Codes.join r g x y z := by
    obtain ⟨z,hz,p⟩ := sq.total x y (sub _ hx) (sub _ hy)
    refine ⟨z,?_,p⟩
    by_contra ne
    have dz : setIncl r δ z := by
      have cmp := ordinalComparison r H δ z od (ordMember oa hz)
      apply cmp.2.2.2.1.mpr
      rcases cmp.1 with h|h|h
      · exact .inl h
      · exact .inr h
      · exact (ne h).elim
    have both : ∃ b, r b δ ∧ r x b ∧ r y b := by
      rcases (ordinalComparison _ H x y (ordMember od hx) (ordMember od hy)).1 with h|h|h
      · obtain ⟨b,hb,yb⟩ := higher od lim hy
        exact ⟨b,hb,(ordMember od hb).1 _ yb _ h,yb⟩
      · subst y
        obtain ⟨b,hb,xb⟩ := higher od lim hx
        exact ⟨b,hb,xb,xb⟩
      · obtain ⟨b,hb,xb⟩ := higher od lim hx
        exact ⟨b,hb,xb,(ordMember od hb).1 _ xb _ h⟩
    obtain ⟨b,hb,xb,yb⟩ := both
    obtain ⟨P,hP,inc⟩ := envelope H s.closed (s.incl b hb) (s.incl b hb)
    let F := fun t u => r u P ∧ graphValue r g u t ∧ ∃ v w, r v a ∧ r w a ∧ kuratowski r v w u
    have df : Def₂ r F := by
      intro α i j
      unfold F
      repeat' first | apply memC | apply graphC | apply pairD | apply D.ex | apply D.and
    obtain ⟨f,gf,ef⟩ := Tree.select H ac δ F df (by
      intro t ht
      obtain ⟨i,k,ia,ka,q⟩ := sq.onto t (sub _ ht)
      have l := (sq.compare i k t x y z ia ka (sub _ ht) (sub _ hx) (sub _ hy) hz q p).2.mp (dz t ht)
      obtain ⟨ib,kb⟩ := beforeBound (ordMember od hb) xb yb l
      obtain ⟨u,ku,v⟩ := q
      exact ⟨u,inc _ _ _ ib kb ku,v,i,k,ia,ka,ku⟩)
    apply noCover H id' s hP
    refine ⟨f,gf,fun i u h => (ef i u h).1,?_⟩
    intro i k u hu hv
    have ia := sub _ ((gf.1.1 i).mpr ⟨_,hu⟩)
    have ka := sub _ ((gf.1.1 k).mpr ⟨_,hv⟩)
    obtain ⟨_,vi,v,w,va,wa,ku⟩ := ef i u hu
    exact (sq.compare v w i v w k va wa ia va wa ka ⟨u,ku,vi⟩ ⟨u,ku,(ef k u hv).2.1⟩).1.mpr ⟨rfl,rfl⟩
  refine ⟨tot,?_,fun x y z i k t hx hy hz hi hk ht =>
    sq.compare x y z i k t (sub _ hx) (sub _ hy) (sub _ hz) (sub _ hi) (sub _ hk) (sub _ ht)⟩
  intro z hz
  obtain ⟨x,y,hx,hy,p⟩ := sq.onto z (sub _ hz)
  by_cases h : r x δ ∧ r y δ
  · exact ⟨x,y,h.1,h.2,p⟩
  exfalso
  let F := fun i t => r t δ ∧ Codes.join r g i i t
  have df : Def₂ r F := fun i t => (memC r t δ).and (joinD _ g i i t)
  obtain ⟨f,gf,ef⟩ := Tree.select H ac δ F df (fun i h => tot i i h h)
  apply noCover H id' s (s.incl _ hz)
  refine ⟨f,gf,?_,?_⟩
  · intro i t v
    have di := (gf.1.1 i).mpr ⟨_,v⟩
    obtain ⟨dt,q⟩ := ef i t v
    have l := sq.compare x y z i i t hx hy (sub _ hz) (sub _ di) (sub _ di) (sub _ dt) p q
    rcases (ordinalComparison _ H t z (ordMember od dt) (ordMember od hz)).1 with e|e|e
    · exact e
    · obtain ⟨rfl,rfl⟩ := l.1.mp e.symm
      exact (h ⟨di,di⟩).elim
    · exact (h (beforeBound od di di (l.2.mp e))).elim
  · intro i k t v w
    have ia := sub _ ((gf.1.1 i).mpr ⟨_,v⟩)
    have ka := sub _ ((gf.1.1 k).mpr ⟨_,w⟩)
    exact ((sq.compare i i t k k t ia ia (sub _ (ef _ _ v).1) ka ka
      (sub _ (ef _ _ w).1) (ef _ _ v).2 (ef _ _ w).2).1.mp rfl).1

theorem squareCoding (H : modelsZF r) {a g} (oa : IsOrdinal r a) (sq : Square r a g) :
    ∃ C : Coding r a, C.coded ∧ ∀ x y, Codes.join r g x.val y.val (C.pair x y).val := by
  have tot (x y : Below r a) : ∃ z : Below r a, Codes.join r g x.val y.val z.val := by
    obtain ⟨z,hz,v⟩ := sq.total _ _ x.property y.property
    exact ⟨⟨z,hz⟩,v⟩
  choose p hp using tot
  have eq (x y : Below r a) (z : V) (hz : r z a) (v : Codes.join r g x.val y.val z) :
      (p x y).val = z :=
    (sq.compare _ _ _ _ _ _ x.property y.property (p x y).property x.property y.property hz
      (hp x y) v).1.mpr ⟨rfl,rfl⟩
  have onto (z : Below r a) : ∃ x y, p x y = z := by
    obtain ⟨x,y,hx,hy,v⟩ := sq.onto z.val z.property
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,Subtype.ext (eq _ _ _ z.property v)⟩
  have comp (x y b d : Below r a) := sq.compare _ _ _ _ _ _ x.property y.property
    (p x y).property b.property d.property (p b d).property (hp x y) (hp b d)
  let C : Coding r a := ⟨oa,p,onto,fun x y b d e => by
    obtain ⟨h,k⟩ := (comp x y b d).1.mp (congrArg Subtype.val e)
    exact ⟨Subtype.ext h,Subtype.ext k⟩,fun x y b d => (comp x y b d).2⟩
  refine ⟨C,?_,hp⟩
  obtain ⟨P,hP⟩ := (existsProduct r H a a).exists
  let F := fun t z => r z a ∧ graphValue r g t z
  have df : Def₂ r F := fun t z => (memC r z a).and (graphC _ g t z)
  have spec (t z) (ht : r t P) : F t z ↔
      ∃ x y, kuratowski r x.val y.val t ∧ (C.pair x y).val = z := by
    constructor
    · rintro ⟨hz,v⟩
      obtain ⟨x,hx,y,hy,k⟩ := (hP t).mp ht
      exact ⟨⟨x,hx⟩,⟨y,hy⟩,k,eq _ _ _ hz ⟨t,k,v⟩⟩
    · rintro ⟨x,y,k,rfl⟩
      obtain ⟨u,l,v⟩ := hp x y
      exact ⟨(p x y).property,(pairExists _ H _ _).unique l k ▸ v⟩
  obtain ⟨f,_,ef⟩ := restriction H @df P (by
    intro t ht
    obtain ⟨x,hx,y,hy,k⟩ := (hP t).mp ht
    let i : Below r a := ⟨x,hx⟩
    let b : Below r a := ⟨y,hy⟩
    refine ⟨_,(spec _ _ ht).mpr ⟨i,b,k,rfl⟩,?_⟩
    rintro z ⟨hz,v⟩
    exact (eq i b z hz ⟨t,k,v⟩).symm)
  refine ⟨f,fun t z => (ef t z).trans ?_⟩
  constructor
  · exact fun h => (spec _ _ h.1).mp h.2
  · rintro ⟨x,y,k,v⟩
    have ht := (hP t).mpr ⟨_,x.property,_,y.property,k⟩
    exact ⟨ht,(spec _ _ ht).mpr ⟨x,y,k,v⟩⟩

theorem enlarge (U : UniverseBase B) (Z : SetTheory.models B.r Core.ZFC)
    (F : Extender B) (C : Core.classEmbedding B.r M j) {l}
    (kl : B.r B.κ l) (le : l = (j B.κ).val ∨ B.r l (j B.κ).val)
    (hi : Core.satisfies B.r (Core.stronglyInaccessible ()) (fun _ => l)) :
    ∃ A : Base V V, A.r = B.r ∧ UniverseBase A ∧ A.κ = B.κ ∧ A.support = l := by
  have H : modelsZF B.r := fun σ h => Z σ (.inr h)
  obtain ⟨g,sq⟩ := imageSquare (B := B) H C
  have os := (ordinalRealize B.r (fun _ => B.support) ()).2.1.mp B.large.ord
  have oj := imageOrd (B := B) H C os
  have k := (classMap_mem (C.2.2 (Core.mem (0 : Fin 2) 1)) _ _).mp B.lt
  have lj : B.r l (j B.support).val := by
    rcases le with e|h
    · rwa [e]
    · exact oj.1 _ k _ h
  have ol := ordMember oj lj
  have s := restrictSquare Z sq oj (oj.1 l lj) hi
  have ik := Measure.stronglyInaccessible B.r Z _ (D01_09a1.onUniverse.{u,0} U Z F).2
  have small := restrictSquare Z s ol (ol.1 _ kl) ik
  obtain ⟨L,hL,el⟩ := squareCoding H ((ordinalRealize B.r (fun _ => l) ()).2.1.mpr ol) s
  obtain ⟨K,_,ek⟩ := squareCoding H B.small.ord small
  let incl := ol.1 B.κ kl
  have eq (x y : B.K) : (K.pair x y).val =
      (L.pair ⟨x.val,incl _ x.property⟩ ⟨y.val,incl _ y.property⟩).val := by
    let a : Below B.r l := ⟨x.val,incl _ x.property⟩
    let b : Below B.r l := ⟨y.val,incl _ y.property⟩
    exact (s.compare _ _ _ _ _ _ a.property b.property (incl _ (K.pair x y).property)
      a.property b.property (L.pair a b).property (ek x y) (el a b)).1.mpr ⟨rfl,rfl⟩
  exact ⟨⟨B.r,B.r,B.κ,l,B.κ,kl,K,L,hL,K,incl,Equiv.refl _,fun _ _ => Iff.rfl,
    fun _ _ => rfl,eq⟩,rfl,⟨rfl,rfl,fun _ => rfl⟩,rfl,rfl⟩


theorem targetZF (H : modelsZF B.r) (C : Core.classEmbedding B.r M j) [Nonempty M] :
    modelsZF (rel B M) := by
  intro σ h
  let p : TupleForm 0 := Formula.relabel Empty.elim σ
  have t := C.2.2 p default
  simp only [Core.satisfies,p,Formula.realize_relabel] at t
  have q := H σ h
  unfold Core.satisfies at q ⊢
  rw [Subsingleton.elim ((j ∘ (default : Fin 0 → V)) ∘ Empty.elim) default, Subsingleton.elim ((default : Fin 0 → V) ∘ Empty.elim) default] at t
  exact t.mp q

theorem relationSet (H : modelsZF r) (l : V) (d : Def₂ r R) :
    ∃ f, ∀ x y, r x l → r y l → (graphValue r f x y ↔ R x y) := by
  obtain ⟨P,hP⟩ := (existsProduct r H l l).exists
  let F := fun p => ∃ x y, kuratowski r x y p ∧ R x y
  obtain ⟨f,hf⟩ := Tree.subset H P F (by
    unfold F
    repeat' first | apply d | apply pairD | apply D.ex | apply D.and)
  refine ⟨f,fun x y hx hy => ?_⟩
  constructor
  · rintro ⟨p,hp,k⟩
    obtain ⟨_,a,b,q,e⟩ := (hf p).mp hp
    obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ k q).mp rfl
    exact e
  · intro h
    obtain ⟨p,k,_⟩ := pairExists _ H x y
    exact ⟨p,(hf _).mpr ⟨(hP _).mpr ⟨x,hx,y,hy,k⟩,x,y,k,h⟩,k⟩

theorem codeRelation (H : modelsZF B.r) (C : Core.classEmbedding B.r M j)
    (le : B.support = (j B.κ).val ∨ B.r B.support (j B.κ).val)
    (ps : ∀ ξ, B.r ξ B.support → ∀ X, setIncl B.r X ξ → X ∈ M)
    (l : M) (hl : B.r l.val B.support) (d : Def₂ B.r R) :
    ∃ f : M, ∀ x y : M, B.r x.val l.val → B.r y.val l.val →
      (graphValue (rel B M) f x y ↔ R x.val y.val) := by
  let _ : Nonempty M := ⟨l⟩
  obtain ⟨g,cg⟩ := coding (B := B) H
  let a : B.Lg := ⟨l.val,hl⟩
  let b := B.large.pair a a
  let P := fun z => ∃ x y, Codes.join B.r g x y z ∧ R x y
  obtain ⟨X,hX⟩ := Tree.subset H b.val P (by
    unfold P
    repeat' first | apply d | apply joinD | apply D.ex | apply D.and)
  let A : M := ⟨X,ps _ b.property _ (fun z hz => ((hX z).mp hz).1)⟩
  let S := fun x y => ∃ z : M, rel B M z A ∧ Codes.join (rel B M) (j g) x y z
  have ds : Def₂ (rel B M) S := by
    intro α x y
    unfold S
    repeat' first | apply memC | apply joinD | apply D.ex | apply D.and
  obtain ⟨f,hf⟩ := relationSet (targetZF (B := B) H C) l ds
  have o := (ordinalRealize B.r (fun _ => B.support) ()).2.1.mp B.large.ord
  refine ⟨f,fun x y hx hy => (hf x y hx hy).trans ?_⟩
  let i : B.Lg := ⟨_,o.1 _ hl _ hx⟩
  let k : B.Lg := ⟨_,o.1 _ hl _ hy⟩
  let t := B.large.pair i k
  have p : Codes.join (rel B M) (j g) x y (seedPoint C le t) :=
    pairAgreement H C le cg i k
  have below : B.r t.val b.val := by
    apply (B.large.order i k a a).mpr
    have ol := ordMember o hl
    rcases ol.2.2.2.1 _ hx _ hy with h|h|h
    · exact ⟨x.val,l.val,.inl ⟨rfl,.inl h.symm⟩,.inl ⟨rfl,.inl rfl⟩,.inl hx⟩
    · exact ⟨y.val,l.val,.inr ⟨rfl,h⟩,.inl ⟨rfl,.inl rfl⟩,.inl hy⟩
    · exact ⟨x.val,l.val,.inl ⟨rfl,.inr h⟩,.inl ⟨rfl,.inl rfl⟩,.inl hx⟩
  constructor
  · rintro ⟨z,hz,v⟩
    obtain ⟨w,_,uniq,_⟩ := targetPair C le cg i k
    have eq : z = seedPoint C le t := (uniq z v).trans (uniq _ p).symm
    subst z
    obtain ⟨_,u,v',q,e⟩ := (hX t.val).mp hz
    obtain ⟨i',k',rfl,rfl,h⟩ := (cg _ _ _).mp q
    obtain ⟨rfl,rfl⟩ := B.large.inj i' k' i k (Subtype.ext h)
    exact e
  · intro h
    exact ⟨_,(hX _).mpr ⟨below,x.val,y.val,(cg _ _ _).mpr ⟨i,k,rfl,rfl,rfl⟩,h⟩,p⟩

theorem recoverTransitive (H : modelsZF B.r) (C : Core.classEmbedding B.r M j)
    (le : B.support = (j B.κ).val ∨ B.r B.support (j B.κ).val)
    (ps : ∀ ξ, B.r ξ B.support → ∀ X, setIncl B.r X ξ → X ∈ M)
    {A l} (tr : Core.transSet B.r A) (card : isCardOf B.r A l)
    (hl : B.r l B.support) : ∀ x, B.r x A → x ∈ M := by
  let _ : Nonempty M := ⟨j B.κ⟩
  let a : M := ⟨l,ps l hl l (fun _ => id)⟩
  obtain ⟨f,gf,rf,inj⟩ := card.2.1
  let P := fun i k => ∃ x y, graphValue B.r f x i ∧ graphValue B.r f y k ∧ B.r x y
  have dp : Def₂ B.r P := by
    intro α x y
    unfold P
    repeat' first | apply graphC | apply D.mem | apply D.ex | apply D.and
  obtain ⟨R,hR⟩ := codeRelation H C le ps a hl dp
  have mem (x i) (h : graphValue B.r f x i) := (rf i).mpr ⟨x,h⟩
  have src (x i) (h : graphValue B.r f x i) := (gf.1.1 x).mpr ⟨i,h⟩
  have edgeIff (i k : M) {x y} (hx : graphValue B.r f x i.val) (hy : graphValue B.r f y k.val) :
      graphValue (rel B M) R i k ↔ B.r x y := by
    refine (hR _ _ (mem _ _ hx) (mem _ _ hy)).trans ?_
    constructor
    · rintro ⟨u,v,hu,hv,h⟩
      rwa [inj _ _ _ hu hx,inj _ _ _ hv hy] at h
    · exact fun h => ⟨_,_,hx,hy,h⟩
  have wf : Core.Recursion.minimalProperty (rel B M) a R := by
    rintro b sub ⟨i,hi⟩
    let Q := fun x => ∃ t, graphValue B.r f x t ∧ B.r t b.val
    obtain ⟨D,hD⟩ := Tree.subset H A Q (by
      unfold Q
      repeat' first | apply graphC | apply memC | apply D.ex | apply D.and)
    obtain ⟨x,hx⟩ := (rf i.val).mp (sub i hi)
    obtain ⟨v,hv,mn⟩ := minimalMember H D ⟨x,(hD x).mpr ⟨src _ _ hx,_,hx,hi⟩⟩
    obtain ⟨_,t,ht,tb⟩ := (hD v).mp hv
    let k : M := ⟨t,C.1 tb b.property⟩
    refine ⟨k,tb,fun y hy e => ?_⟩
    obtain ⟨z,hz⟩ := (rf y.val).mp (sub y hy)
    exact mn z ((hD z).mpr ⟨src _ _ hz,_,hz,hy⟩) ((edgeIff y k hz ht).mp e)
  have ex : Collapse.extensional (fun x => rel B M x a) (graphValue (rel B M) R) := by
    intro i hi k hk eq
    obtain ⟨x,hx⟩ := (rf i.val).mp hi
    obtain ⟨y,hy⟩ := (rf k.val).mp hk
    have xy : x = y := by
      apply extSet H
      intro z
      by_cases za : B.r z A
      · obtain ⟨t,ht⟩ := (gf.1.1 z).mp za
        let m : M := ⟨t,C.1 (mem _ _ ht) a.property⟩
        exact (edgeIff m i ht hx).symm.trans ((eq m (mem _ _ ht)).trans (edgeIff m k ht hy))
      · exact ⟨fun h => (za (tr _ (src _ _ hx) _ h)).elim,
          fun h => (za (tr _ (src _ _ hy) _ h)).elim⟩
    subst y
    exact Subtype.ext ((gf.1.2 _ (src _ _ hx)).unique hx hy)
  obtain ⟨dst,g,iso,eqn,_⟩ := Mostowski.sets _ (targetZF (B := B) H C) a R wf ex
  let bad := fun x => ∃ i y, graphValue B.r f x i ∧ graphValue B.r g.val i y ∧ ¬ x = y
  obtain ⟨d,hd⟩ := Tree.subset H A bad (by
    unfold bad
    repeat' first | apply graphC | apply D01_09a1.equalD | apply D.neg | apply D.ex | apply D.and)
  have good (x) (i y : M) (hx : graphValue B.r f x i.val) (hy : graphValue (rel B M) g i y) :
      x = y.val := by
    by_contra ne
    obtain ⟨u,hu,mn⟩ := minimalMember H d ⟨x,(hd x).mpr
      ⟨src _ _ hx,_,_,hx,(graphAbs C _ _ _).mp hy,ne⟩⟩
    obtain ⟨ua,t,v,ht,hv,neq⟩ := (hd u).mp hu
    let k : M := ⟨t,C.1 (mem _ _ ht) a.property⟩
    obtain ⟨w,rfl,hw⟩ := (evalAbs C g k v).mp hv
    have ih (z) (m b : M) (hz : graphValue B.r f z m.val)
        (hb : graphValue (rel B M) g m b) (zu : B.r z u) : z = b.val := by
      by_contra n
      exact mn z ((hd _).mpr ⟨src _ _ hz,_,_,hz,(graphAbs C _ _ _).mp hb,n⟩) zu
    apply neq
    apply extSet H
    intro z
    constructor
    · intro zu
      obtain ⟨q,hq⟩ := (gf.1.1 z).mp (tr _ ua _ zu)
      let m : M := ⟨q,C.1 (mem _ _ hq) a.property⟩
      obtain ⟨b,hb,_⟩ := iso.1.1.2 m (mem _ _ hq)
      rw [ih z m b hq hb zu]
      exact (eqn k w hw b).mpr ⟨m,mem _ _ hq,(edgeIff m k hq ht).mpr zu,hb⟩
    · intro zw
      let b : M := ⟨z,C.1 zw w.property⟩
      obtain ⟨m,hm,e,hb⟩ := (eqn k w hw b).mp zw
      obtain ⟨s,hs⟩ := (rf m.val).mp hm
      have su := (edgeIff m k hs ht).mp e
      have eq : s = z := ih s m b hs hb su
      rwa [← eq]
  intro x hx
  obtain ⟨i,hi⟩ := (gf.1.1 _).mp hx
  let m : M := ⟨i,C.1 (mem _ _ hi) a.property⟩
  obtain ⟨y,hy,_⟩ := iso.1.1.2 m (mem _ _ hi)
  rw [good x m y hi hy]
  exact y.property

theorem recover (Z : SetTheory.models B.r Core.ZFC) (C : Core.classEmbedding B.r M j)
    (le : B.support = (j B.κ).val ∨ B.r B.support (j B.κ).val)
    (hi : Core.satisfies B.r (Core.stronglyInaccessible ()) (fun _ => B.support))
    (ps : ∀ ξ, B.r ξ B.support → ∀ X, setIncl B.r X ξ → X ∈ M)
    (R T : V → V → Prop) (hh : hierarchy B.r R T) (dr : Def₂ B.r R)
    (L : V) (hL : T B.support L) : ∀ x, B.r x L → x ∈ M := by
  have H : modelsZF B.r := fun σ h => Z σ (.inr h)
  have s := stageFacts Z hi hh dr hL
  let _ := Core.interpret B.r
  simp only [Core.satisfies,Core.stronglyInaccessible,Core.uncountableRegular,
    Formula.realize_inf] at hi
  have inf := ((cofinalRealize B.r (fun _ => B.support) () ()).2.2.mp hi.1.1).1
  obtain ⟨hk,o,ho,sub⟩ := (sizeRealize B.r (fun _ => B.support) () ()).2.2.2.mp inf
  have lim := infiniteInitialLimit B.r H B.support o hk ho sub
  intro x hx
  obtain ⟨b,hb,A,hA,xa⟩ := ((hh.2.2.2.1 _ L hL).2.2.2.1 lim x).mp hx
  have aL : B.r A L := by
    obtain ⟨t,ht,_⟩ := hh.1.1 A
    have r := hh.1.2 _ _ ht
    have ob := hh.2.1 _ _ hA
    have ub := (r.2.2.2 b ob).mpr (fun y hy z hz =>
      ((hh.2.2.2.1 _ _ hA).2.2.2.2.2 y z hz).mp hy)
    apply ((hh.2.2.2.1 _ _ hL).2.2.2.2.2 A t ht).mpr
    rcases (ordinalComparison _ H t b r.1 ob).2.2.2.1.mp ub with h|h
    · exact hk.1.1 _ hb _ h
    · exact h.symm ▸ hb
  obtain ⟨l,card,hl⟩ := s.small A aL
  exact recoverTransitive H C le ps (hh.2.2.2.1 _ _ hA).1 card hl x xa

theorem moveOfLemmas (real : Realizes.{u,w}) : moving.{u,w} := by
  intro V _ r Z δ W H κ strong l kl ld hi
  obtain ⟨B,rfl,U,rfl,F,w⟩ := strong.2.2.2 l ld
  obtain ⟨M,h,e,hF⟩ := real U Z F (fun _ => 0)
  obtain ⟨le,⟨D,hd,test⟩,ps⟩ := witnessData U Z F (ordMember W.1.1 ld) w hF
  obtain ⟨A,ar,ua,ak,al⟩ := enlarge U Z F hF.emb kl le hi
  have za : SetTheory.models A.r Core.ZFC := ar.symm ▸ Z
  have ca : Core.classEmbedding A.r M h := ar.symm ▸ hF.emb
  have cp : Core.criticalPoint A.r M h A.κ := by rw [ar,ak]; exact hF.crit
  have la : A.support = (h A.κ).val ∨ A.r A.support (h A.κ).val := by rw [ar,al,ak]; exact le
  obtain ⟨E,tr,_,allRanks⟩ := Factor.factor.{u,w} ua za M h ca cp la
  refine ⟨A,ar,ua,ak,al,E,?_,?_⟩
  · intro R T hh dr K hk
    have s := stageFacts Z (woodinSize _ Z δ W).1 hh dr hk
    rw [← ar] at s ⊢
    exact graphSmall (fun σ hσ => za σ (.inr hσ)) s.closed (s.incl _ (by rw [ar,al]; exact ld)) E
  intro ρ
  obtain ⟨N,j,c,hE⟩ := real ua za E ρ
  obtain ⟨tj,lj⟩ := traceAt ua za E hE
  rw [ar,al,ak] at lj
  refine ⟨N,j,hE.collapsed,lj,⟨D,hd,?_⟩,?_⟩
  · obtain ⟨X,hx⟩ := D01_09a1.inputOf ua (a := D) (by rw [ar,ak]; exact fun x m => ((hd x).mp m).2)
    intro i il
    let b : A.Lg := ⟨i,by rw [ar,al]; exact il⟩
    have t := (tj X D hx b).symm.trans (tr X D hx b)
    change A.r i (j D).val ↔ A.r i (h D).val at t
    rw [ar] at t
    exact t.trans (test i il)
  have z : modelsZF A.r := fun σ hσ => za σ (.inr hσ)
  obtain ⟨R,T,hh,dr⟩ := hierarchyExists z
  obtain ⟨_,i,I,k,fact⟩ := allRanks ρ
  have os := (ordinalRealize A.r (fun _ => A.support) ()).2.1.mp A.large.ord
  have ok := (ordinalRealize A.r (fun _ => A.κ) ()).2.1.mp A.small.ord
  obtain ⟨L,hL,_⟩ := hh.2.2.1 _ os
  obtain ⟨K,hK,_⟩ := hh.2.2.1 _ ok
  have ia : Core.satisfies A.r (Core.stronglyInaccessible ()) (fun _ => A.support) := by
    rw [ar,al]; exact hi
  have p : ∀ ξ, A.r ξ A.support → ∀ X, setIncl A.r X ξ → X ∈ M := by
    rw [ar,al]; exact ps
  obtain ⟨_,_,allSub,X,sx,miss⟩ := fact.agreement ia R T hh dr K L hK hL
    (recover za ca la ia p R T hh dr L hL)
  have q : ∀ ξ, A.r ξ A.support → ∀ Y, setIncl A.r Y ξ → Y ∈ N := by
    intro ξ hξ Y sy
    exact (presentIff z hE fact.seeds (fun x hx => os.1 ξ hξ x (sy x hx))).mp (allSub ξ hξ Y sy)
  have inc := recover za hE.emb (traceAt ua za E hE).2 ia q
  have missing : ∃ Y, setIncl A.r Y A.support ∧ Y ∉ N :=
    ⟨X,sx,fun hx => miss ((presentIff z hE fact.seeds sx).mpr hx)⟩
  rw [ar,al] at inc q missing
  exact ⟨inc,q,missing⟩

/-- Internal foundation for sets of pairs of a function and a support ordinal. -/
def BelowPair (E : Short B) (p q : V) :=
  ∃ x y : Rep B, pairCode x p ∧ pairCode y q ∧ atom E B.s x y

def PairFoundation (E : Short B) :=
  ∀ A, (∀ p, B.r p A → ∃ x : Rep B, pairCode x p) → (∃ p, B.r p A) →
    ∃ p, B.r p A ∧ ∀ q, B.r q A → ¬ BelowPair E q p

theorem belowPairD (U : UniverseBase B) (H : modelsZF B.r)
    {g} (G : Graph E g) : Def₂ B.r (BelowPair E) := by
  obtain ⟨h,hc⟩ := coding (B := B) H
  intro α p q
  let P := fun s : α → V => ∃ f a k b,
    graphOn B.r f B.κ ∧ B.r a B.support ∧ kuratowski B.r f a (s p) ∧
    graphOn B.r k B.κ ∧ B.r b B.support ∧ kuratowski B.r k b (s q) ∧
      SeedOrdinal.passes B h g f a k b
  have d : D B.r P := by
    unfold P
    repeat' first | apply SeedOrdinal.passesD | apply fnD | apply memC | apply pairD | apply D.and | apply D.ex
  apply d.cong
  intro s
  constructor
  · rintro ⟨f,a,k,b,hf,ha,hp,hk,hb,hq,e⟩
    let x : Rep B := (⟨f,(fnReal U f).mp hf⟩,⟨a,ha⟩)
    let y : Rep B := (⟨k,(fnReal U k).mp hk⟩,⟨b,hb⟩)
    exact ⟨x,y,hp,hq,(SeedOrdinal.passesReal U H G hc x y).mp e⟩
  · rintro ⟨x,y,hp,hq,e⟩
    exact ⟨_,_,_,_,(fnReal U _).mpr x.1.property,x.2.property,hp,
      (fnReal U _).mpr y.1.property,y.2.property,hq,(SeedOrdinal.passesReal U H G hc x y).mpr e⟩

open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realGraph realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

theorem quotientFacts (U : UniverseBase B) (H : modelsZF B.r) (L : Laws E rank) :
    (∀ x y, (∀ z, edge E rank z x ↔ edge E rank z y) → x = y) ∧
    ∀ x, ∃ y, edge E rank x y := by
  obtain ⟨_,i,_,_,el,_⟩ := L.embedding
  let _ : Nonempty (Ult E rank) := ⟨i B.cut⟩
  have elem : SetTheory.elementary B.r (edge E rank) i := by rw [← U.rel]; exact el
  constructor
  · have t := elem (Core.univ (Core.univ ((Core.univ
      ((Core.mem none (some (some none))).iff (Core.mem none (some none)))).imp
        (Core.eq (some none) none)))) (fun _ : Fin 1 => B.cut)
    simp only [Core.satisfies,univClause,Formula.realize_imp,Formula.realize_iff,
      memReal,eqReal,Option.elim] at t
    exact t.mp fun _ _ h => extSet H h
  · have t := elem (Core.univ (Core.exist (Core.mem (some none) none))) (fun _ : Fin 1 => B.cut)
    simp only [Core.satisfies,univClause,existClause,memReal,Option.elim] at t
    apply t.mp
    intro x
    obtain ⟨a,ha⟩ := two H x x
    exact ⟨a,(ha x).mpr (.inl rfl)⟩

theorem codedIso (U : UniverseBase B) (H : modelsZF B.r) (L : Laws E rank)
    (code : Ult E rank → V) (inj : Function.Injective code)
    (rep : ∀ u p, B.r p (code u) → fiber E rank u p)
    (ne : ∀ u, ∃ p, B.r p (code u))
    (d : Def₂ B.r (fun x y => ∃ u v, code u = x ∧ code v = y ∧ edge E rank u v))
    (sl : ∀ u, ∃ s, ∀ z, B.r z s ↔ ∃ v, edge E rank v u ∧ code v = z)
    (wf : PairFoundation E) :
    ∃ (M : Set V) (c : Ult E rank ≃ M), Core.transitiveTarget B.r M ∧
      (∀ x y, edge E rank x y ↔ B.r (c x).val (c y).val) ∧
      ∃ F, Def₂ B.r F ∧ ∀ x z, F (code x) z ↔ z = (c x).val := by
  obtain ⟨ext,up⟩ := quotientFacts U H L
  obtain ⟨n,p,v,hp⟩ := D.binary
    (R := fun x y => ∃ u t, code u = x ∧ code t = y ∧ edge E rank u t) (d true false)
  let dom : Core.ClassRec.Dom n := Core.exist p
  have domain (x) : ClassRec.point B.r dom v x ↔ ∃ u, code u = x := by
    let _ := Core.interpret B.r
    have e : ClassRec.point B.r dom v x ↔ ∃ y, instanceRel B.r p v x y := existClause _ _
    rw [e]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨u,_,h,_⟩ := (hp _ _).mp hy
      exact ⟨u,h⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨y,hy⟩ := up u
      exact ⟨_,(hp _ _).mpr ⟨u,y,rfl,rfl,hy⟩⟩
  have mem (u v' : Ult E rank) : instanceRel B.r p v (code u) (code v') ↔ edge E rank u v' := by
    rw [hp]
    exact ⟨by rintro ⟨x,y,h,k,m⟩; rwa [← inj h,← inj k],fun h => ⟨_,_,rfl,rfl,h⟩⟩
  have pt (u) := (domain _).mpr ⟨u,rfl⟩
  have like : ClassRec.setLikeRel B.r dom p v := by
    intro x hx
    obtain ⟨u,rfl⟩ := (domain _).mp hx
    obtain ⟨s,hs⟩ := sl u
    refine ⟨s,fun y => (hs y).trans ?_⟩
    constructor
    · rintro ⟨t,h,rfl⟩
      exact ⟨pt t,(mem _ _).mpr h⟩
    · rintro ⟨a,b⟩
      obtain ⟨t,rfl⟩ := (domain _).mp a
      exact ⟨t,(mem _ _).mp b,rfl⟩
  have found : ClassRec.wellFoundedSets B.r dom p v := by
    rintro A sub ⟨x,hx⟩
    obtain ⟨P,hP⟩ := unionSet H A
    obtain ⟨u,rfl⟩ := (domain _).mp (sub x hx)
    obtain ⟨q,hq⟩ := ne u
    have pairs (t) (ht : B.r t P) : ∃ y : Rep B, pairCode y t := by
      obtain ⟨a,ha,h⟩ := (hP t).mp ht
      obtain ⟨w,rfl⟩ := (domain _).mp (sub a ha)
      obtain ⟨y,_,k⟩ := rep w t h
      exact ⟨y,k⟩
    obtain ⟨t,ht,mn⟩ := wf P pairs ⟨q,(hP _).mpr ⟨_,hx,hq⟩⟩
    obtain ⟨a,ha,h⟩ := (hP t).mp ht
    obtain ⟨w,rfl⟩ := (domain _).mp (sub a ha)
    obtain ⟨y,rfl,k⟩ := rep w t h
    refine ⟨_,ha,?_⟩
    rintro b hb ⟨db,e⟩
    obtain ⟨z,rfl⟩ := (domain _).mp db
    obtain ⟨l,hl⟩ := ne z
    obtain ⟨i,rfl,ki⟩ := rep z l hl
    exact mn l ((hP _).mpr ⟨_,hb,hl⟩) ⟨i,y,ki,k,(L.member _ _).mp ((mem _ _).mp e)⟩
  have ex : Collapse.extensional (ClassRec.point B.r dom v) (instanceRel B.r p v) := by
    intro x hx y hy h
    obtain ⟨u,rfl⟩ := (domain _).mp hx
    obtain ⟨t,rfl⟩ := (domain _).mp hy
    exact congrArg code (ext u t fun z => (mem z u).symm.trans ((h _ (pt z)).trans (mem z t)))
  obtain ⟨P,q,t⟩ := Mostowski.classes.{u} dom p
  obtain ⟨iso,_,_⟩ := t B.r H v like found ex
  let N : Set V := {z | ClassRec.point B.r P v z}
  let F := instanceRel B.r q v
  choose f ef using fun x => (iso.2.2.1 _ (pt x)).exists
  let k : Ult E rank → N := fun x => ⟨f x,(iso.2.2.2.1 _).mpr ⟨_,ef x⟩⟩
  have bij : Function.Bijective k := by
    constructor
    · intro x y h
      have e : f x = f y := congrArg Subtype.val h
      exact inj (iso.2.2.2.2.1 _ _ _ (ef x) (e.symm ▸ ef y))
    · intro z
      obtain ⟨x,hx⟩ := (iso.2.2.2.1 _).mp z.property
      obtain ⟨u,rfl⟩ := (domain _).mp (iso.2.1 _ _ hx)
      exact ⟨u,Subtype.ext ((iso.2.2.1 _ (pt u)).unique (ef u) hx)⟩
  refine ⟨N,Equiv.ofBijective k bij,fun {_ y} h hy => iso.1 y hy _ h,
    fun x y => (mem x y).symm.trans (iso.2.2.2.2.2 _ _ _ _ (ef x) (ef y)),F,?_,?_⟩
  · intro α x y
    refine ⟨_,inferInstance,q,fun i => i.elim (.inl y) (fun j => j.elim (.inl x) (Sum.inr ∘ v)),?_⟩
    intro s
    unfold F instanceRel JointFoundations.FND02.satisfies
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|i) <;> rfl
  · intro x z
    exact ⟨fun h => (iso.2.2.1 _ (pt x)).unique h (ef x),fun e => e.symm ▸ ef x⟩

theorem restrictNames (H : modelsZF B.r) {g : Ult E rank → V}
    (d : Def₂ B.r R) (spec : ∀ x p, pairCode x p → ∀ y, R p y ↔ y = g (name E rank x))
    (A : V) (dom : ∀ p, B.r p A → ∃ x : Rep B, pairCode x p) :
    ∃ f, graphOn B.r f A ∧ ∀ p y, graphValue B.r f p y ↔
      B.r p A ∧ ∃ x : Rep B, pairCode x p ∧ y = g (name E rank x) := by
  obtain ⟨f,hf,ef⟩ := restriction H @d A (by
    intro p hp
    obtain ⟨x,k⟩ := dom p hp
    exact ⟨_,(spec _ _ k _).mpr rfl,fun y => (spec _ _ k y).mp⟩)
  refine ⟨f,hf,fun p y => (ef p y).trans (and_congr_right fun h => ?_)⟩
  obtain ⟨x,k⟩ := dom p h
  exact ⟨fun t => ⟨x,k,(spec x p k y).mp t⟩,by rintro ⟨z,l,e⟩; exact (spec z p l y).mpr e⟩

theorem collapsePairs (U : UniverseBase B) (Z : SetTheory.models B.r Core.ZFC)
    {g} (G : Graph E g) (L : Laws E rank) (wf : PairFoundation E) :
    ∃ (M : Set V) (c : Ult E rank ≃ M), Core.transitiveTarget B.r M ∧
      (∀ x y, edge E rank x y ↔ B.r (c x).val (c y).val) ∧
      ∃ F, Def₂ B.r F ∧ ∀ x p, pairCode x p → ∀ y, F p y ↔ y = (c (name E rank x)).val := by
  have H : modelsZF B.r := fun σ h => Z σ (.inr h)
  obtain ⟨h,hc⟩ := coding (B := B) H
  obtain ⟨R,T,hh,dr⟩ := hierarchyExists H
  have d : Def₂ B.r (related E) := relatedD U H hc G
  have tot := namesExist H L @d hh @dr
  choose code spec using fun u => (tot u).exists
  let S := fun p => minimalSet B.r R (related E p)
  have ds : Def₂ B.r S := minimalD (S := related E) (R := R) @d @dr
  have val (x : Rep B) (p) (k : pairCode x p) (y) : S p y ↔ y = code (name E rank x) := by
    unfold S
    rw [fiberEq H L k]
    exact ⟨fun t => (tot _).unique t (spec _),fun e => e.symm ▸ spec _⟩
  have sl := (SeedOrdinal.classSetLike U Z E g G rank).2 code (restrictNames H @ds val)
  have rep (u p) (hp : B.r p (code u)) : fiber E rank u p := by
    obtain ⟨_,_,w⟩ := spec u
    exact ((w _).mp hp).1
  have ne (u) : ∃ p, B.r p (code u) := by
    obtain ⟨_,⟨_,⟨p,px,hp⟩,_⟩,w⟩ := spec u
    exact ⟨p,(w p).mpr ⟨px,hp⟩⟩
  have dp : Def₂ B.r (BelowPair E) := belowPairD U H G
  have de : Def₂ B.r (fun x y => ∃ u v, code u = x ∧ code v = y ∧ edge E rank u v) := by
    intro α x y
    let P := fun s : α → V => ∃ p q, S p (s x) ∧ S q (s y) ∧ BelowPair E p q
    have dd : D B.r P := by
      unfold P
      repeat' first | apply ds | apply dp | apply D.and | apply D.ex
    apply dd.cong
    intro s
    constructor
    · rintro ⟨p,q,a,b,i,k,pi,qk,e⟩
      exact ⟨_,_,((val i p pi _).mp a).symm,((val k q qk _).mp b).symm,(L.member _ _).mpr e⟩
    · rintro ⟨⟨_,i,rfl⟩,⟨_,k,rfl⟩,a,b,e⟩
      obtain ⟨p,pi⟩ := pairTotal H i
      obtain ⟨q,qk⟩ := pairTotal H k
      exact ⟨p,q,(val i p pi _).mpr a.symm,(val k q qk _).mpr b.symm,i,k,pi,qk,(L.member i k).mp e⟩
  obtain ⟨N,e,down,iso,F,df,vf⟩ := codedIso U H L code (Codes.injective H spec) rep ne de sl wf
  refine ⟨N,e,down,iso,fun p y => ∃ z, S p z ∧ F z y,?_,?_⟩
  · intro α x y
    apply D.ex
    exact (ds (some x) none).and (df none (some y))
  · intro x p k y
    simp only [val x p k,exists_eq_left,vf]

open private noSelf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

theorem realizeOfFoundation (U : UniverseBase B) (Z : SetTheory.models B.r Core.ZFC)
    {g} (G : Graph E g) (wf : PairFoundation E) (ρ : Rep B → Ordinal.{w}) :
    ∃ M j e, Realization E ρ M j e := by
  have H : modelsZF B.r := fun σ h => Z σ (.inr h)
  obtain ⟨fr,build⟩ := classUltrapower U Z E g G
  have L := (build ρ).1
  obtain ⟨N,e,down,iso,F,df,vf⟩ := collapsePairs U Z G L wf
  obtain ⟨f,i,hf,fi,el,_⟩ := L.embedding
  obtain ⟨I,S⟩ := SeedOrdinal.seeds fr E ρ f i hf fi
  let k := e ∘ i
  have co (q) (t : Fn B) (ht : ∀ a, value t a = q) (b) : e (name E ρ (t,b)) = k q := by
    change _ = e (i q)
    rw [fi q b]
    apply congrArg e
    rw [L.equal,eqIff fr]
    exact (bigTrue E).mono fun w _ => (ht (w b)).trans (hf q (w b)).symm
  have coded : CodedCollapse e := restrictNames (g := Subtype.val ∘ e) H @df vf
  have fixed := seedFixed H coded iso down S
  refine ⟨N,k,e,⟨down,?_,?_⟩,⟨B.small.ord,?_,?_⟩,coded,iso,co⟩
  · intro a
    let P := fun x y => ∃ p, constPair B x p ∧ F p y
    have d : Def₂ B.r P := by
      intro α x y
      apply D.ex
      exact (constD B (some x) none).and (df none (some y))
    have v (x y) : P x y ↔ y = (k x).val := by
      constructor
      · rintro ⟨p,hp,r⟩
        obtain ⟨z,pz,hz⟩ := (constReal U _ _).mp hp
        exact ((vf _ _ pz _).mp r).trans (congrArg Subtype.val (co x z.1 hz z.2))
      · rintro rfl
        let b : B.Lg := ⟨B.κ,B.lt⟩
        obtain ⟨p,hp⟩ := pairTotal H (f x,b)
        refine ⟨p,(constReal U _ _).mpr ⟨_,hp,hf x⟩,(vf _ _ hp _).mpr ?_⟩
        rw [co x _ (hf x)]
    obtain ⟨r,gr,er⟩ := restriction H @d a (fun x _ =>
      ⟨_,(v x _).mpr rfl,fun y => (v x y).mp⟩)
    exact ⟨r,(realGraph _ _ _).mpr gr,fun x hx =>
      (realEval _ _ _ _).mpr ((er _ _).mpr ⟨hx,(v x _).mpr rfl⟩)⟩
  · intro n p a
    let _ : Nonempty (Ult E ρ) := ⟨i B.cut⟩
    have elem : SetTheory.elementary B.r (edge E ρ) i := by rw [← U.rel]; exact el
    exact (elem p a).trans (UP.isoTruth (edge E ρ) (rel B N) e e.bijective iso p (i ∘ a))
  · intro eq
    let b : B.Lg := ⟨B.κ,B.lt⟩
    have m := (iso _ _).mp (S.height.2 b)
    rw [fixed b,U.cut] at m
    change B.r B.κ (k B.κ).val at m
    rw [eq] at m
    exact noSelf H _ m
  · intro x hx
    let a : B.K := ⟨x,hx⟩
    change (e (i a.val)).val = a.val
    rw [← U.coord a,S.fixed,U.coord]
    exact fixed _

namespace Descent
open D01_09a1
open private closeNext from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {o h : V}
def entry (B : Base V V) (t i f a d : V) :=
  ∃ s p, graphValue B.r t i s ∧ kuratowski B.r p d s ∧ kuratowski B.r f a p

theorem uniqueEntry (H : modelsZF B.r) {t i f a d k b e}
    (gt : graphOn B.r t o) (u : entry B t i f a d) (v : entry B t i k b e) :
    f = k ∧ a = b ∧ d = e := by
  obtain ⟨s,p,es,ps,pf⟩ := u
  obtain ⟨s',q,es',qs,qk⟩ := v
  obtain rfl := (gt.1.2 _ ((gt.1.1 _).mpr ⟨_,es⟩)).unique es es'
  obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ ps qs).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ pf qk).mp rfl
  exact ⟨rfl,rfl,rfl⟩

structure Chain (E : Short B) (o t : V) (x : Below B.r o → Rep B) (d : Below B.r o → B.Lg) : Prop where
  graph : graphOn B.r t o
  read : ∀ i, entry B t i.val (x i).1.val (x i).2.val (d i).val
  step : ∀ i k, Omega.nextSet B.r i.val k.val →
    atom E B.s (x k) (x i) ∧ d k = B.large.pair (d i) (x i).2

theorem makeChain (U : UniverseBase B) (Z : SetTheory.models B.r Core.ZFC)
    {g} (G : Graph E g) (wo : Omega.leastInductive B.r o) (bad : ¬ PairFoundation E) :
    ∃ t x d, Chain E o t x d := by
  have H : modelsZF B.r := fun σ h => Z σ (.inr h)
  have ac := Z _ (.inl rfl)
  obtain ⟨h,hc⟩ := coding (B := B) H
  unfold PairFoundation at bad
  push Not at bad
  obtain ⟨A,dom,ne,step⟩ := bad
  obtain ⟨p,hp⟩ := ne
  obtain ⟨P,hP⟩ := (existsProduct _ H A B.support).exists
  obtain ⟨s,hs,_⟩ := pairExists _ H p B.κ
  have dp : Def₂ B.r (BelowPair E) := belowPairD U H G
  let R := fun s t => B.r t P ∧ ∃ p d f a q e,
    kuratowski B.r p d s ∧ kuratowski B.r f a p ∧ kuratowski B.r q e t ∧
      BelowPair E q p ∧ Codes.join B.r h d a e
  have dr : Def₂ B.r R := by
    intro α i k
    unfold R
    repeat' first | apply dp | apply memC | apply pairD | apply joinD | apply D.and | apply D.ex
  obtain ⟨f,gf,ef⟩ := Tree.select H ac P R dr (by
    intro w hw
    obtain ⟨p,pa,d,ds,pd⟩ := (hP _).mp hw
    obtain ⟨x,k⟩ := dom p pa
    obtain ⟨q,qa,l⟩ := step p pa
    let e := B.large.pair ⟨d,ds⟩ x.2
    obtain ⟨z,hz,_⟩ := pairExists _ H q e.val
    exact ⟨z,(hP z).mpr ⟨_,qa,_,e.property,hz⟩,_,_,_,_,_,_,pd,k,hz,l,
      (joinExact hc ⟨d,ds⟩ x.2 _).mpr rfl⟩)
  obtain ⟨t,gt,et⟩ := iterate H wo gf (fun _ _ h => (ef _ _ h).1)
    ((hP s).mpr ⟨_,hp,_,B.lt,hs⟩)
  have entries (i : Below B.r o) :
      ∃ (x : Rep B) (d : B.Lg), entry B t i.val x.1.val x.2.val d.val := by
    obtain ⟨s,es⟩ := (gt.1.1 _).mp i.property
    obtain ⟨p,pa,d,ds,k⟩ := (hP _).mp (et _ _ es).1
    obtain ⟨x,l⟩ := dom p pa
    exact ⟨x,⟨_,ds⟩,_,_,es,k,l⟩
  choose x d read using entries
  refine ⟨t,x,d,gt,read,?_⟩
  intro i k nk
  obtain ⟨a,b,ea,ba,xb⟩ := read i
  obtain ⟨u,v,eu,vu,yv⟩ := read k
  obtain ⟨_,p,w,m,n,q,e,pw,mn,qe,⟨y,z,ky,kz,l⟩,join⟩ :=
    ef _ _ ((et _ _ eu).2.2 _ nk _ ea)
  obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ pw ba).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ qe vu).mp rfl
  obtain ⟨rfl,rfl⟩ := (pairEquality _ H _ _ _ _ _ _ mn xb).mp rfl
  rw [pairInj H ky (show pairCode (x k) _ from yv),pairInj H kz (show pairCode (x i) _ from xb)] at l
  exact ⟨l,Subtype.ext ((joinExact hc (d i) (x i).2 _).mp join).symm⟩

variable {x : Below B.r o → Rep B} {d : Below B.r o → B.Lg} {t : V}
  (H : modelsZF B.r) (wo : Omega.leastInductive B.r o)
  (chain : Chain E o t x d)
  (hc : ∀ x y z, Codes.join B.r h x y z ↔
    ∃ a b : B.Lg, a.val = x ∧ b.val = y ∧ (B.large.pair a b).val = z)

include H wo chain hc in
theorem largeBranch (P : V → B.Lg → Prop)
    (hit : ∀ i, P i.val (B.large.pair (d i) (x i).2)) :
    Branch B.large o P := by
  let R := fun i z => ∃ f a d, entry B t i f a d ∧ Codes.join B.r h d a z
  have dr : Def₂ B.r R := by
    intro α i z
    unfold R entry
    repeat' first | apply graphC | apply pairD | apply joinD | apply D.ex | apply D.and
  have ev (i : Below B.r o) (z) : R i.val z ↔ (B.large.pair (d i) (x i).2).val = z := by
    constructor
    · rintro ⟨f,a,v,e,q⟩
      obtain ⟨rfl,rfl,rfl⟩ := uniqueEntry H chain.graph e (chain.read i)
      exact (joinExact hc _ _ _).mp q
    · exact fun e => ⟨_,_,_,chain.read i,(joinExact hc _ _ _).mpr e⟩
  obtain ⟨c,gc,ec⟩ := restriction H @dr o (by
    intro i hi
    exact ⟨_,(ev ⟨i,hi⟩ _).mpr rfl,fun y hy => ((ev ⟨i,hi⟩ y).mp hy).symm⟩)
  have val (i : Below B.r o) := (ec _ _).mpr ⟨i.property,(ev i _).mpr rfl⟩
  let L := fun i z => (Omega.voidSet B.r i → R i z) ∧
    (¬ Omega.voidSet B.r i → ∃ f v, entry B t i f z v)
  have dl : Def₂ B.r L := by
    intro α i z
    unfold L entry
    repeat' first | apply dr | apply graphC | apply pairD | apply Tree.voidD |
      apply D.neg | apply D.imp | apply D.and | apply D.ex
  obtain ⟨b,gb,eb⟩ := restriction H @dl o (by
    intro i hi
    let k : Below B.r o := ⟨i,hi⟩
    by_cases v : Omega.voidSet B.r i
    · exact ⟨_,⟨fun _ => (ev k _).mpr rfl,fun n => (n v).elim⟩,
        fun y hy => ((ev k _).mp (hy.1 v)).symm⟩
    · refine ⟨(x k).2.val,⟨fun e => (v e).elim,fun _ => ⟨_,_,chain.read k⟩⟩,?_⟩
      intro y hy
      obtain ⟨_,_,e⟩ := hy.2 v
      exact (uniqueEntry H chain.graph e (chain.read k)).2.1)
  refine ⟨b,c,gb,gc,?_⟩
  intro i hi
  let k : Below B.r o := ⟨i,hi⟩
  by_cases v : Omega.voidSet B.r i
  · exact ⟨_,_,(eb _ _).mpr ⟨hi,fun _ => (ev k _).mpr rfl,fun n => (n v).elim⟩,
      val k,hit k,fun _ => rfl,fun j n => (v j ((n j).mpr (.inr rfl))).elim⟩
  refine ⟨(x k).2,_,(eb _ _).mpr ⟨hi,fun e => (v e).elim,fun _ => ⟨_,_,chain.read k⟩⟩,
    val k,hit k,fun e => (v e).elim,?_⟩
  intro j n
  have jo := (omegaOrder B.r H o wo).1 i hi j ((n j).mpr (.inr rfl))
  let l : Below B.r o := ⟨j,jo⟩
  exact ⟨_,val l,congrArg (fun u => B.large.pair u (x k).2) (chain.step l k n).2⟩

def check (B : Base V V) (h t k z : V) :=
  ∀ i, Omega.nextSet B.r i k → ∃ f a b g v w p u y l m n,
    entry B t i f a b ∧ entry B t k g v w ∧
    B.r p B.κ ∧ B.r u B.κ ∧ B.r y B.κ ∧
    Codes.join B.r h p u l ∧ Codes.join B.r h l y z ∧
    graphValue B.r f u m ∧ graphValue B.r g y n ∧ B.r n m

theorem checkD {α : Type} (B : Base V V) (h t : V) (i z : α) :
    D B.r (fun s => check B h t (s i) (s z)) := by
  unfold check entry
  repeat' first | apply Tree.nextD | apply graphC | apply graphD | apply pairD | apply joinD | apply memC | apply D.mem | apply D.and | apply D.ex | apply D.all | apply D.imp

include H in
theorem checkSets (t h o : V) :
    ∃ A, graphOn B.r A o ∧ ∀ i a, graphValue B.r A i a →
      ∀ z, B.r z a ↔ B.r z B.κ ∧ check B h t i z := by
  let P := fun i a => ∀ z, B.r z a ↔ B.r z B.κ ∧ check B h t i z
  have dp : Def₂ B.r P := by
    intro α i a
    unfold P
    repeat' first | apply checkD | apply memC | apply D.mem | apply iffD | apply D.and | apply D.all
  obtain ⟨A,g,e⟩ := restriction H @dp o (by
    intro i _
    have di : D B.r (fun s : Unit → V => check B h t i (s ())) :=
      (checkD B h t true false).sub (fun b => if b then .inr i else .inl ())
    obtain ⟨a,ha⟩ := Tree.subset H B.κ _ di
    exact ⟨a,ha,fun b hb => extSet H fun z => (hb z).trans (ha z).symm⟩)
  exact ⟨A,g,fun i a h => ((e i a).mp h).2⟩

include hc in
theorem smallJoin (i k : B.K) (y : V) :
    Codes.join B.r h i.val k.val y ↔ (B.small.pair i k).val = y := by
  rw [B.restrictPair]
  exact joinExact hc (B.lift i) (B.lift k) _

include H wo chain hc in
theorem transfer (U : UniverseBase B) (fr : Fragment B) (i : Below B.r o) (X : B.Input)
    (test : ∀ z : B.K, check B h t i.val z.val → z ∈ X.val) :
    B.large.pair (d i) (x i).2 ∈ E.image X := by
  have m : B.Maps E.image 1 (fun t => t 0 ∈ X.val) (fun t => t 0 ∈ E.image X) :=
    ⟨X,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  apply (SeedOrdinal.transferTest E m (fun _ => B.large.pair (d i) (x i).2)).mp
  rcases ((omegaOrder _ H _ wo).2 i.val i.property).2.2.1 with zero|⟨j,hj,nj⟩
  · exact (bigTrue E).mono fun w _ => test _ fun j n => (zero j ((n j).mpr (.inr rfl))).elim
  let k : Below B.r o := ⟨j,hj⟩
  obtain ⟨at',eq⟩ := chain.step k i nj
  let a : Fin 3 → B.Lg := ![d k,(x k).2,(x i).2]
  apply (((memIff fr E _ _).mp at').meet (coded E a)).mono
  intro w hw
  apply test
  intro l nl
  obtain rfl := Tree.prevUnique H wo i.property nj nl
  let p := w (d k)
  let u := w (x k).2
  let y := w (x i).2
  have e : B.small.pair (B.small.pair p u) y = w (B.large.pair (d i) (x i).2) := by
    rw [eq]
    exact hw.2
  refine ⟨_,_,_,_,_,_,p.val,u.val,y.val,_,_,_,chain.read k,chain.read i,p.property,
    u.property,y.property,(smallJoin hc p u _).mpr rfl,
    (smallJoin hc (B.small.pair p u) y _).mpr (congrArg Subtype.val e),
    (valReal U (x k).1 u _).mpr rfl,(valReal U (x i).1 y _).mpr rfl,?_⟩
  rw [← U.rel]
  exact hw.1

def output (B : Base V V) (h t c i m : V) :=
  ∃ f a b z p u, entry B t i f a b ∧ graphValue B.r c i z ∧
    B.r p B.κ ∧ B.r u B.κ ∧ Codes.join B.r h p u z ∧ graphValue B.r f u m

include H wo chain hc in
theorem impossibleBranch (U : UniverseBase B) (ac : Core.satisfies B.r Core.choiceAx default)
    (br : Branch B.small o (fun i y => check B h t i y.val)) : False := by
  obtain ⟨b,c,_,gc,path⟩ := br
  have dout : Def₂ B.r (output B h t c) := by
    intro α i m
    unfold output entry
    repeat' first | apply graphC | apply graphD | apply pairD | apply joinD | apply memC | apply D.and | apply D.ex
  have total (i) (hi : B.r i o) : ∃ m, output B h t c i m := by
    obtain ⟨z,hz,_,gz,_,_,_⟩ := path i hi
    obtain ⟨p,u,eq⟩ := B.small.onto hz
    let k : Below B.r o := ⟨i,hi⟩
    exact ⟨_,_,_,_,_,_,_,chain.read k,gz,p.property,u.property,
      (smallJoin hc p u _).mpr (congrArg Subtype.val eq),(valReal U (x k).1 u _).mpr rfl⟩
  obtain ⟨f,gf,ef⟩ := Tree.select H ac o _ dout total
  have read (i : Below B.r o) {m} (gm : graphValue B.r f i.val m)
      (p u : B.K) (v : graphValue B.r c i.val (B.small.pair p u).val) :
      value (x i).1 u = m := by
    obtain ⟨k,a,b,z,s,w,ent,ez,hs,hw,j,g⟩ := ef _ _ gm
    obtain ⟨rfl,rfl,rfl⟩ := uniqueEntry H chain.graph ent (chain.read i)
    have eq : B.small.pair ⟨s,hs⟩ ⟨w,hw⟩ = B.small.pair p u :=
      Subtype.ext (((smallJoin hc ⟨s,hs⟩ ⟨w,hw⟩ _).mp j).trans ((gc.1.2 _ i.property).unique ez v))
    rw [← (B.small.inj _ _ _ _ eq).2]
    exact (valReal U _ _ _).mp g
  obtain ⟨A,rA,_⟩ := existsRange _ H f
  obtain ⟨z,hz,_⟩ := wo.1.1
  obtain ⟨m,gm⟩ := (gf.1.1 z).mp hz
  obtain ⟨v,hv,mn⟩ := minimalMember H A ⟨m,(rA _).mpr ⟨_,gm⟩⟩
  obtain ⟨i,gi⟩ := (rA _).mp hv
  have hi := (gf.1.1 i).mpr ⟨_,gi⟩
  obtain ⟨k,hk,nk⟩ := wo.1.2 i hi
  obtain ⟨w,gw⟩ := (gf.1.1 k).mp hk
  apply mn w ((rA w).mpr ⟨k,gw⟩)
  obtain ⟨a,y,_,gy,test,_,step⟩ := path k hk
  obtain ⟨l,gl,e⟩ := step i nk
  obtain ⟨g,_,_,q,_,_,p,u,r,s,v',w',e₁,e₂,hp,hu,hr,j₁,j₂,gv,gw',lt⟩ := test i nk
  let I : Below B.r o := ⟨i,hi⟩
  let J : Below B.r o := ⟨k,hk⟩
  obtain ⟨rfl,rfl,rfl⟩ := uniqueEntry H chain.graph e₁ (chain.read I)
  obtain ⟨rfl,rfl,rfl⟩ := uniqueEntry H chain.graph e₂ (chain.read J)
  let P : B.K := ⟨p,hp⟩
  let Q : B.K := ⟨u,hu⟩
  let W : B.K := ⟨r,hr⟩
  obtain rfl := (smallJoin hc P Q _).mp j₁
  have comb : B.small.pair (B.small.pair P Q) W = y :=
    Subtype.ext ((smallJoin hc (B.small.pair P Q) W _).mp j₂)
  have fst := (B.small.inj _ _ _ _ (comb.trans e)).1
  have ev := (read I gi P Q (by rw [fst]; exact gl)).symm.trans ((valReal U (x I).1 Q v').mp gv)
  have ew := (read J gw (B.small.pair P Q) W (by rw [comb]; exact gy)).symm.trans ((valReal U (x J).1 W w').mp gw')
  rwa [ew,ev]

theorem foundation (U : UniverseBase B) (Z : SetTheory.models B.r Core.ZFC)
    (F : Extender B) : PairFoundation F.toShort := by
  have z : modelsZF B.r := fun σ h => Z σ (.inr h)
  have ac := Z _ (.inl rfl)
  obtain ⟨o,hw,complete⟩ := F.complete
  have wo : Omega.leastInductive B.r o := (UP.omegaReal _).mp hw
  by_contra bad
  obtain ⟨t,x,d,ch⟩ := makeChain U Z F.codes wo bad
  obtain ⟨h,hc⟩ := coding (B := B) z
  obtain ⟨A,gA,eA⟩ := checkSets z t h o
  have inp (i) (hi : B.r i o) :
      ∃ a, graphValue B.r A i a ∧ ∃ X : B.Input, Names a X.val := by
    obtain ⟨a,ga⟩ := (gA.1.1 i).mp hi
    exact ⟨a,ga,inputOf U (fun y hy => ((eA i a ga y).mp hy).1)⟩
  have large : Branch B.large o (fun i y => ∃ a, graphValue B.r A i a ∧
      ∃ X : B.Input, Names a X.val ∧ y ∈ F.image X) := by
    apply largeBranch z wo ch hc
    intro i
    obtain ⟨a,ga,X,hX⟩ := inp i.val i.property
    refine ⟨a,ga,X,hX,transfer z wo ch hc U (fragment U z ac) i X ?_⟩
    intro y hy
    exact (hX.2 y).mp ((eA _ _ ga _).mpr ⟨y.property,hy⟩)
  obtain ⟨b,c,gb,gc,path⟩ := complete A gA inp large
  apply impossibleBranch z wo ch hc U ac
  refine ⟨b,c,gb,gc,?_⟩
  intro i hi
  obtain ⟨x,y,hx,hy,⟨a,ga,ya⟩,l⟩ := path i hi
  exact ⟨x,y,hx,hy,((eA _ _ ga _).mp ya).2,l⟩
end Descent

theorem realizes : Realizes.{u,w} := by
  intro V _ B U Z F ρ
  exact realizeOfFoundation U Z F.codes (Descent.foundation U Z F) ρ

theorem move : moving.{u,w} := moveOfLemmas realizes
theorem fix : fixation.{u,w} := fixOfRealizes realizes
end
end PC2D1.FND06.D01_09c1
