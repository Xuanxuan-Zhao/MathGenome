import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ProjectiveGames
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalPlays
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalTrees

universe u
namespace PC2D1.FND06.ProjectiveGames
open JointFoundations.FND02 hiding univ exist functionGraph
open JointFoundations.FND02.Core Omega Recursion
open InternalTrees InternalPlays.Meaning Recode
open private satEx satAll satAnd satImp satIff satMem satPair satEval satNot satAgree agreeF separate from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalTrees
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private nextEq voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type u} [Nonempty M] {E : M → M → Prop}
  {w R X Y D Z P Q A B F f g x y z a b c d i j n p q t : M} {S T : Space M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "L2" x:max => some (some x)
local notation "L3" x:max => some (L2 x)
local notation "L4" x:max => some (L3 x)
local notation "L5" x:max => some (L4 x)
local notation "L6" x:max => some (L5 x)
local notation "L7" x:max => some (L6 x)
set_option maxHeartbeats 1000000

theorem Context.zf (C : Context E w R) : modelsZF E :=
  fun σ hσ => C.1 σ (Set.mem_insert_of_mem _ hσ)

theorem complement (H : modelsZF E) (D A : M) :
    ∃ B, incl E B D ∧ ∀ x, E x D → (E x B ↔ ¬ E x A) := by
  obtain ⟨B,h⟩ := separate H D (fun x => ¬ E x A)
    (Core.mem v0 (some 0)).not ![A] (by
      intro x
      simp only [satNot,satMem]
      rfl)
  exact ⟨B,fun x hx => ((h x).mp hx).1,fun x hx => (h x).trans (and_iff_right hx)⟩

theorem projection : Expected.projection.{u} := by
  intro M _ E w R C n S A
  constructor
  · rintro ⟨s,B,h,e⟩
    rw [pi] at h
    obtain ⟨_,P,F,k,l,r⟩ := h
    exact ⟨s,P,F,k,l,fun x hx => (e x hx).trans ((not_congr (r x hx)).trans not_not)⟩
  rintro ⟨s,P,F,k,l,r⟩
  obtain ⟨B,h,e⟩ := complement C.zf S.carrier A
  refine ⟨s,B,?_,fun x hx => not_not.symm.trans (not_congr (e x hx).symm)⟩
  rw [pi]
  exact ⟨h,P,F,k,l,fun x hx => (e x hx).trans (not_congr (r x hx))⟩

omit [Nonempty M] in
theorem subset {k} (h : pi E w R k S A) : incl E A S.carrier := by
  cases k <;> rw [pi] at h <;> exact h.1

theorem components (H : modelsZF E) (pr : Product E D R P)
    (h : E p P) (e : kuratowski E x y p) : E x D ∧ E y R := by
  obtain ⟨a,ha,b,hb,k⟩ := (pr p).mp h
  obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ e k).mp rfl
  exact ⟨ha,hb⟩

theorem entry (H : modelsZF E) (e : kuratowski E x y p) :
    graphValue E A x y ↔ E p A := by
  constructor
  · rintro ⟨t,h,k⟩
    rwa [← (pairEquality E H _ _ _ _ _ _ k e).mpr ⟨rfl,rfl⟩]
  exact fun h => ⟨p,h,e⟩

theorem nearPair (H : modelsZF E) (e : kuratowski E x y p) (k : kuratowski E a b q) :
    (extend E S P).near p q n ↔ S.near x a n ∧ Agree E y b n := by
  constructor
  · rintro ⟨u,v,r,s,h,l,h₁,h₂⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ e h).mp rfl
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k l).mp rfl
    exact ⟨h₁,h₂⟩
  exact fun h => ⟨x,y,a,b,e,k,h⟩

theorem pullSet (H : modelsZF E) (D f A : M) (gf : graphOn E f D) :
    ∃ B, incl E B D ∧ Correspond E D f B A := by
  obtain ⟨B,h⟩ := separate H D (fun x => ∃ y, graphValue E f x y ∧ E y A)
    (exist (Core.eval (L2 0) v1 v0 ⊓ Core.mem v0 (L2 1))) ![f,A] (by
      intro x
      simp only [satEx,satAnd,satEval,satMem]
      rfl)
  refine ⟨B,fun x hx => ((h x).mp hx).1,?_⟩
  intro x y hx hy
  rw [h,and_iff_right hx]
  constructor
  · rintro ⟨z,hz,k⟩
    rwa [single gf hy hz]
  exact fun k => ⟨y,hy,k⟩

structure Map (E : M → M → Prop) (w : M) (S T : Space M) (f : M) : Prop where
  graph : finiteSeq E T.carrier S.carrier f
  modulus : ∀ n, E n w → ∃ m, E m w ∧ incl E n m ∧
    ∀ x y a b, graphValue E f x a → graphValue E f y b → S.near x y m → T.near a b n

theorem liftMap (H : modelsZF E) (k : Map E w S T f)
    (hP : Product E S.carrier R P) (hQ : Product E T.carrier R Q) :
    ∃ g, Map E w (extend E S P) (extend E T Q) g ∧
      ∀ p q, graphValue E g p q ↔ E p P ∧
        ∃ x y a, kuratowski E x y p ∧ graphValue E f x a ∧ kuratowski E a y q := by
  let r := fun p q => ∃ x y a, kuratowski E x y p ∧ graphValue E f x a ∧ kuratowski E a y q
  let rule : Form (Option (Option (Fin 1))) :=
    exist (exist (exist (Core.pair v2 v1 v4 ⊓ (Core.eval (L5 0) v2 v0 ⊓ Core.pair v0 v1 v3))))
  have total : ∀ p, E p P → ∃! q, r p q := by
    intro p hp
    obtain ⟨x,hx,y,hy,e⟩ := (hP p).mp hp
    obtain ⟨a,ha,_⟩ := k.graph.1.1.2 x hx
    obtain ⟨q,hq,_⟩ := pairExists E H a y
    refine ⟨q,⟨x,y,a,e,ha,hq⟩,?_⟩
    rintro t ⟨b,c,d,l,m,o⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ e l).mp rfl
    exact (pairEquality E H _ _ _ _ _ _ o hq).mpr ⟨single k.graph.1 m ha,rfl⟩
  obtain ⟨g,hg,eq⟩ := graphOfFormula H P r rule ![f] (by
    intro i j
    simp only [instanceRel,rule,satEx,satAnd,satPair,satEval]
    rfl) total
  refine ⟨g,⟨⟨hg,?_⟩,?_⟩,eq⟩
  · intro p q h
    obtain ⟨hp,x,y,a,e,l,m⟩ := (eq p q).mp h
    exact (hQ q).mpr ⟨a,k.graph.2 _ _ l,y,(components H hP hp e).2,m⟩
  intro n hn
  obtain ⟨m,hm,le,modu⟩ := k.modulus n hn
  refine ⟨m,hm,le,?_⟩
  intro p t q u h l ag
  obtain ⟨_,x,y,a,e,hx,s⟩ := (eq _ _).mp h
  obtain ⟨_,b,c,d,o,hb,v⟩ := (eq _ _).mp l
  obtain ⟨h₁,h₂⟩ := (nearPair (S := S) (P := P) H e o).mp ag
  exact ⟨a,y,d,c,s,v,modu _ _ _ _ hx hb h₁,fun i hi => h₂ i (le i hi)⟩

theorem pullPi (H : modelsZF E) (k : Map E w S T f) {l : ℕ}
    (h : pi E w R l T A) (s : incl E B S.carrier) (e : Correspond E S.carrier f B A) :
    pi E w R l S B := by
  induction l generalizing S T A B f with
  | zero =>
    rw [pi] at h ⊢
    refine ⟨s,?_⟩
    intro x hx close
    obtain ⟨a,ha,_⟩ := k.graph.1.1.2 x hx
    apply (e _ _ hx ha).mpr
    apply h.2 a (k.graph.2 _ _ ha)
    intro n hn
    obtain ⟨m,hm,_,modu⟩ := k.modulus n hn
    obtain ⟨y,hy,ag⟩ := close m hm
    obtain ⟨b,hb,_⟩ := k.graph.1.1.2 y (s y hy)
    exact ⟨b,(e _ _ (s y hy) hb).mp hy,modu _ _ _ _ ha hb ag⟩
  | succ l ih =>
    rw [pi] at h ⊢
    obtain ⟨_,Q,F,hQ,hF,r⟩ := h
    obtain ⟨P,hP,_⟩ := existsProduct E H S.carrier R
    obtain ⟨g,kg,hg⟩ := liftMap H k (P := P) hP hQ
    obtain ⟨G,sg,eg⟩ := pullSet H P g F kg.graph.1
    refine ⟨s,P,G,hP,ih kg hF sg eg,?_⟩
    intro x hx
    obtain ⟨a,ha,_⟩ := k.graph.1.1.2 x hx
    rw [e _ _ hx ha,r a (k.graph.2 _ _ ha)]
    apply not_congr
    have test (y) (hy : E y R) : graphValue E F a y ↔ graphValue E G x y := by
      obtain ⟨p,hp,_⟩ := pairExists E H x y
      obtain ⟨q,hq,_⟩ := pairExists E H a y
      have ep := (hP p).mpr ⟨x,hx,y,hy,hp⟩
      rw [entry H hp,entry H hq]
      exact (eg p q ep ((hg _ _).mpr ⟨ep,x,y,a,hp,ha,hq⟩)).symm
    constructor
    · rintro ⟨y,u⟩
      obtain ⟨q,hq,hp⟩ := u
      exact ⟨y,(test y (components H hQ (subset hF q hq) hp).2).mp ⟨q,hq,hp⟩⟩
    rintro ⟨y,p,hp,hq⟩
    exact ⟨y,(test y (components H hP (sg p hp) hq).2).mpr ⟨p,hp,hq⟩⟩

theorem pullSigma (H : modelsZF E) (k : Map E w S T f) {l : ℕ}
    (h : sigma E w R l T A) (s : incl E B S.carrier) (e : Correspond E S.carrier f B A) :
    sigma E w R l S B := by
  obtain ⟨_,F,hF,r⟩ := h
  obtain ⟨G,sg,eg⟩ := pullSet H S.carrier f F k.graph.1
  refine ⟨s,G,pullPi H k hF sg eg,?_⟩
  intro x hx
  obtain ⟨a,ha,_⟩ := k.graph.1.1.2 x hx
  rw [e _ _ hx ha,eg _ _ hx ha,r _ (k.graph.2 _ _ ha)]

theorem zipExists (H : modelsZF E) (pr : Product E X w Y)
    (hx : finiteSeq E X w x) (hy : finiteSeq E w w y) :
    ∃! z, finiteSeq E Y w z ∧ Zip E x y z := by
  let r := fun i c => ∃ a b, graphValue E x i a ∧ graphValue E y i b ∧ kuratowski E a b c
  let rule : Form (Option (Option (Fin 2))) := exist (exist
    (Core.eval (L4 0) v3 v1 ⊓ (Core.eval (L4 1) v3 v0 ⊓ Core.pair v1 v0 v2)))
  have total : ∀ i, E i w → ∃! c, r i c := by
    intro i hi
    obtain ⟨a,ha,_⟩ := hx.1.1.2 i hi
    obtain ⟨b,hb,_⟩ := hy.1.1.2 i hi
    obtain ⟨c,hc,_⟩ := pairExists E H a b
    refine ⟨c,⟨a,b,ha,hb,hc⟩,?_⟩
    rintro t ⟨u,v,hu,hv,k⟩
    exact (pairEquality E H _ _ _ _ _ _ k hc).mpr ⟨single hx.1 hu ha,single hy.1 hv hb⟩
  obtain ⟨z,g,h⟩ := graphOfFormula H w r rule ![x,y] (by
    intro i c
    simp only [instanceRel,rule,satEx,satAnd,satEval,satPair]
    rfl) total
  refine ⟨z,⟨⟨g,?_⟩,?_⟩,?_⟩
  · intro i c hc
    obtain ⟨_,a,b,ha,hb,k⟩ := (h i c).mp hc
    exact (pr _).mpr ⟨a,hx.2 _ _ ha,b,hy.2 _ _ hb,k⟩
  · intro i a b ha hb
    obtain ⟨c,hc,_⟩ := pairExists E H a b
    exact ⟨c,(h _ _).mpr ⟨(hx.1.1.1 i).mpr ⟨a,ha⟩,a,b,ha,hb,hc⟩,hc⟩
  rintro t ⟨ht,zip⟩
  symm
  apply graphSame H g ht.1
  intro i c hc
  obtain ⟨_,a,b,ha,hb,k⟩ := (h i c).mp hc
  obtain ⟨d,hd,l⟩ := zip i a b ha hb
  rwa [(pairEquality E H _ _ _ _ _ _ k l).mpr ⟨rfl,rfl⟩]

theorem unzip (H : modelsZF E) (pr : Product E X w Y) (hz : finiteSeq E Y w z) :
    ∃ x y, finiteSeq E X w x ∧ finiteSeq E w w y ∧ Zip E x y z := by
  let r := fun i a b => ∃ c, graphValue E z i c ∧ kuratowski E a b c
  have total (i) (hi : E i w) : ∃ a b, r i a b := by
    obtain ⟨c,hc,_⟩ := hz.1.1.2 i hi
    obtain ⟨a,_,b,_,k⟩ := (pr c).mp (hz.2 _ _ hc)
    exact ⟨a,b,c,hc,k⟩
  have uniq {i a b u v} (h : r i a b) (k : r i u v) : a = u ∧ b = v := by
    obtain ⟨c,hc,e⟩ := h
    obtain ⟨d,hd,l⟩ := k
    exact (pairEquality E H _ _ _ _ _ _ e l).mp (single hz.1 hc hd)
  obtain ⟨x,gx,ex⟩ := graphOfFormula H w (fun i a => ∃ b, r i a b)
    (exist (exist (Core.eval (L4 0) v3 v0 ⊓ Core.pair v2 v1 v0))) ![z] (by
      intro i a
      simp only [instanceRel,satEx,satAnd,satEval,satPair]
      rfl) (by
      intro i hi
      obtain ⟨a,b,k⟩ := total i hi
      exact ⟨a,⟨b,k⟩,fun _ ⟨_,l⟩ => (uniq l k).1⟩)
  obtain ⟨y,gy,ey⟩ := graphOfFormula H w (fun i b => ∃ a, r i a b)
    (exist (exist (Core.eval (L4 0) v3 v0 ⊓ Core.pair v1 v2 v0))) ![z] (by
      intro i b
      simp only [instanceRel,satEx,satAnd,satEval,satPair]
      rfl) (by
      intro i hi
      obtain ⟨a,b,k⟩ := total i hi
      exact ⟨b,⟨a,k⟩,fun _ ⟨_,l⟩ => (uniq l k).2⟩)
  refine ⟨x,y,⟨gx,?_⟩,⟨gy,?_⟩,?_⟩
  · intro i a h
    obtain ⟨_,b,c,hc,k⟩ := (ex _ _).mp h
    exact (components H pr (hz.2 _ _ hc) k).1
  · intro i b h
    obtain ⟨_,a,c,hc,k⟩ := (ey _ _).mp h
    exact (components H pr (hz.2 _ _ hc) k).2
  intro i a b ha hb
  obtain ⟨_,v,k⟩ := (ex _ _).mp ha
  obtain ⟨_,u,l⟩ := (ey _ _).mp hb
  exact (uniq k l).2 ▸ k

theorem zipAgree (H : modelsZF E)
    (hx : graphOn E x w) (hy : graphOn E y w) (hz : graphOn E z w)
    (ha : graphOn E a w) (hb : graphOn E b w) (ht : graphOn E t w)
    (k : Zip E x y z) (l : Zip E a b t) (le : incl E n w) :
    Agree E z t n ↔ Agree E x a n ∧ Agree E y b n := by
  have test (i) (hi : E i n) :
      (∀ c, graphValue E z i c ↔ graphValue E t i c) ↔
      (∀ c, graphValue E x i c ↔ graphValue E a i c) ∧
      (∀ c, graphValue E y i c ↔ graphValue E b i c) := by
    obtain ⟨r,hr,_⟩ := hx.1.2 i (le i hi)
    obtain ⟨s,hs,_⟩ := hy.1.2 i (le i hi)
    obtain ⟨u,hu,_⟩ := ha.1.2 i (le i hi)
    obtain ⟨v,hv,_⟩ := hb.1.2 i (le i hi)
    obtain ⟨c,hc,p⟩ := k i r s hr hs
    obtain ⟨d,hd,q⟩ := l i u v hu hv
    have eq {f g a b} (gf : graphOn E f w) (gg : graphOn E g w)
        (va : graphValue E f i a) (vb : graphValue E g i b) :
        (∀ j, graphValue E f i j ↔ graphValue E g i j) ↔ a = b := by
      refine ⟨fun h => single gg ((h _).mp va) vb,?_⟩
      rintro rfl j
      exact ⟨fun h => single gf va h ▸ vb,fun h => single gg vb h ▸ va⟩
    rw [eq hz ht hc hd,eq hx ha hr hu,eq hy hb hs hv]
    exact pairEquality E H _ _ _ _ _ _ p q
  exact ⟨fun h => ⟨fun i hi => ((test i hi).mp (h i hi)).1,
    fun i hi => ((test i hi).mp (h i hi)).2⟩,
    fun h i hi => (test i hi).mpr ⟨h.1 i hi,h.2 i hi⟩⟩

theorem makeSync (C : Context E w R) (dx : Power E w X D) (pr : Product E X w Y)
    (zy : Power E w Y Z) (pp : Product E D R P) :
    ∃ f, Sync E D R P Z f := by
  let r := fun p z => E z Z ∧ ∃ x y, kuratowski E x y p ∧ Zip E x y z
  let rule : Form (Option (Option (Fin 1))) :=
    Core.mem v0 (L2 0) ⊓ exist (exist (Core.pair v1 v0 v3 ⊓
      univ (univ (univ ((Core.eval v4 v2 v1).imp ((Core.eval v3 v2 v0).imp
        (exist (Core.eval (L6 v0) v3 v0 ⊓ Core.pair v2 v1 v0))))))))
  have total : ∀ p, E p P → ∃! z, r p z := by
    intro p hp
    obtain ⟨x,hx,y,hy,e⟩ := (pp p).mp hp
    obtain ⟨z,⟨hz,k⟩,un⟩ := zipExists C.zf pr ((dx x).mp hx) ((C.2.2 y).mp hy)
    refine ⟨z,⟨(zy _).mpr hz,x,y,e,k⟩,?_⟩
    rintro t ⟨ht,a,b,l,m⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality E C.zf _ _ _ _ _ _ e l).mp rfl
    exact un t ⟨(zy _).mp ht,m⟩
  obtain ⟨f,g,h⟩ := graphOfFormula C.zf P r rule ![Z] (by
    intro p z
    simp only [instanceRel,rule,r,Zip,satEx,satAll,satImp,satAnd,satPair,satEval,satMem]
    rfl) total
  refine ⟨f,⟨g,fun p z k => ((h p z).mp k).2.1⟩,?_,?_,?_⟩
  · rintro p q z ⟨a,b⟩
    obtain ⟨hp,hz,x,y,e,k⟩ := (h _ _).mp a
    obtain ⟨hq,_,u,v,l,m⟩ := (h _ _).mp b
    obtain ⟨hx,hy⟩ := components C.zf pp hp e
    obtain ⟨hu,hv⟩ := components C.zf pp hq l
    have gx := ((dx _).mp hx).1
    have gy := ((C.2.2 _).mp hy).1
    have gz := ((zy _).mp hz).1
    have gu := ((dx _).mp hu).1
    have gv := ((C.2.2 _).mp hv).1
    obtain ⟨ag,bg⟩ := (zipAgree C.zf gx gy gz gu gv gz k m
      (n := w) (fun _ h => h)).mp (fun _ _ _ => Iff.rfl)
    apply (pairEquality E C.zf _ _ _ _ _ _ e l).mpr
    exact ⟨graphSame C.zf gx gu (fun i j v => (ag i ((gx.1.1 i).mpr ⟨j,v⟩) j).mp v),
      graphSame C.zf gy gv (fun i j v => (bg i ((gy.1.1 i).mpr ⟨j,v⟩) j).mp v)⟩
  · intro z hz
    obtain ⟨x,y,hx,hy,k⟩ := unzip C.zf pr ((zy _).mp hz)
    obtain ⟨p,e,_⟩ := pairExists E C.zf x y
    exact ⟨p,(h _ _).mpr ⟨(pp _).mpr ⟨x,(dx _).mpr hx,y,(C.2.2 _).mpr hy,e⟩,hz,x,y,e,k⟩⟩
  intro x y p z hx hy e hz
  rw [h]
  constructor
  · rintro ⟨_,_,a,b,l,k⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality E C.zf _ _ _ _ _ _ e l).mp rfl
    exact k
  exact fun k => ⟨(pp _).mpr ⟨x,hx,y,hy,e⟩,hz,x,y,e,k⟩

theorem inverse (H : modelsZF E) (s : Sync E D R P Z f) :
    ∃ g, finiteSeq E P Z g ∧ ∀ z p, graphValue E g z p ↔ graphValue E f p z := by
  obtain ⟨g,h,e⟩ := graphOfFormula H Z (fun z p => graphValue E f p z)
    (Core.eval (L2 0) v0 v1) ![f] (by intro z p; simp only [instanceRel,satEval]; rfl) (by
      intro z hz
      obtain ⟨p,hp⟩ := s.2.2.1 z hz
      exact ⟨p,hp,fun q hq => s.2.1 q p z ⟨hq,hp⟩⟩)
  exact ⟨g,⟨h,fun z p k => (s.1.1.1.1 p).mpr ⟨z,((e _ _).mp k).2⟩⟩,
    fun z p => (e _ _).trans (and_iff_right_of_imp (s.1.2 p z))⟩

theorem synchronous : Expected.synchronous.{u} := by
  intro M _ E w R C X D Y Z P dx pr zy pp
  obtain ⟨f,s⟩ := makeSync C dx pr zy pp
  have data {x y p z} (e : kuratowski E x y p) (h : graphValue E f p z) :
      graphOn E x w ∧ graphOn E y w ∧ graphOn E z w ∧ Zip E x y z := by
    obtain ⟨hx,hy⟩ := components C.zf pp ((s.1.1.1.1 p).mpr ⟨z,h⟩) e
    have hz := s.1.2 _ _ h
    exact ⟨((dx _).mp hx).1,((C.2.2 _).mp hy).1,((zy _).mp hz).1,
      (s.2.2.2 _ _ _ _ hx hy e hz).mp h⟩
  have ag {x y p z a b q t n} (e : kuratowski E x y p) (l : kuratowski E a b q)
      (h : graphValue E f p z) (k : graphValue E f q t) (hn : E n w) :
      Agree E z t n ↔ Agree E x a n ∧ Agree E y b n := by
    obtain ⟨gx,gy,gz,u⟩ := data e h
    obtain ⟨ga,gb,gt,v⟩ := data l k
    exact zipAgree C.zf gx gy gz ga gb gt u v ((omegaOrder E C.zf w C.2.1).1 n hn)
  refine ⟨f,s,fun _ _ _ _ _ _ _ _ _ => ag,?_⟩
  intro n A B sa sb corr
  obtain ⟨g,hg,ig⟩ := inverse C.zf s
  have mf : Map E w (extend E (streams E D) P) (streams E Z) f := by
    refine ⟨s.1,fun n hn => ⟨n,hn,fun _ h => h,?_⟩⟩
    rintro p q z t h k ⟨x,y,a,b,e,l,u,v⟩
    exact (ag e l h k hn).mpr ⟨u,v⟩
  have mg : Map E w (streams E Z) (extend E (streams E D) P) g := by
    refine ⟨hg,fun n hn => ⟨n,hn,fun _ h => h,?_⟩⟩
    intro z t p q h k r
    obtain ⟨x,_,y,_,e⟩ := (pp p).mp (hg.2 _ _ h)
    obtain ⟨a,_,b,_,l⟩ := (pp q).mp (hg.2 _ _ k)
    exact ⟨x,y,a,b,e,l,(ag e l ((ig _ _).mp h) ((ig _ _).mp k) hn).mp r⟩
  have back : Correspond E Z g B A :=
    fun z p _ h => (corr p z (hg.2 _ _ h) ((ig _ _).mp h)).symm
  exact ⟨⟨fun h => pullPi C.zf mg h sb back,fun h => pullPi C.zf mf h sa corr⟩,
    ⟨fun h => pullSigma C.zf mg h sb back,fun h => pullSigma C.zf mf h sa corr⟩⟩

theorem countable : Expected.countable.{u} := by
  rintro M _ E w R C X Y pr ⟨f,gf,inj⟩
  obtain ⟨P,z,k⟩ := History.setupExists C.zf C.2.1
  let r := fun p i => E i w ∧ ∃ x y a, kuratowski E x y p ∧ graphValue E f x a ∧
    History.pack E P w a y i
  let rule : Form (Option (Option (Fin 2))) := Core.mem v0 (L2 0) ⊓
    exist (exist (exist (Core.pair v2 v1 v4 ⊓ (Core.eval (L5 1) v2 v0 ⊓
      JointFoundations.FND02.Codes.call P .pair (L5 0) v0 v1 v0 v3))))
  have total : ∀ p, E p Y → ∃! i, r p i := by
    intro p hp
    obtain ⟨x,hx,y,hy,e⟩ := (pr _).mp hp
    obtain ⟨a,ha,_⟩ := gf.1.1.2 x hx
    obtain ⟨i,hi,m⟩ := k.total a y (gf.2 _ _ ha) hy
    refine ⟨i,⟨hi,x,y,a,e,ha,m⟩,?_⟩
    rintro j ⟨_,u,v,b,l,hb,t⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality E C.zf _ _ _ _ _ _ e l).mp rfl
    exact (k.bij _ _ _ _ _ _ (gf.2 _ _ hb) hy (gf.2 _ _ ha) hy t m).mpr
      ⟨single gf.1 hb ha,rfl⟩
  obtain ⟨g,h,e⟩ := graphOfFormula C.zf Y r rule ![w,f] (by
    intro p i
    simp only [instanceRel,rule,r,History.pack,satAnd,satEx,satMem,satPair,satEval,
      JointFoundations.FND02.Codes.call_clause,Option.elim]
    rfl) total
  refine ⟨g,⟨h,fun p i l => ((e _ _).mp l).2.1⟩,?_⟩
  rintro p q i ⟨u,v⟩
  obtain ⟨hp,_,x,y,a,s,ha,m⟩ := (e _ _).mp u
  obtain ⟨hq,_,b,c,d,t,hd,l⟩ := (e _ _).mp v
  obtain ⟨rfl,rfl⟩ := (k.bij _ _ _ _ _ _ (gf.2 _ _ ha) (components C.zf pr hp s).2
    (gf.2 _ _ hd) (components C.zf pr hq t).2 m l).mp rfl
  exact (pairEquality E C.zf _ _ _ _ _ _ s t).mpr ⟨inj _ _ _ ⟨ha,hd⟩,rfl⟩

theorem base (C : Context E w R) (dx : Power E w X D) (pp : Product E D R P) :
    pi E w R 0 (extend E (streams E D) P) F ↔ ClosedOn E w X D F := by
  rw [pi]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨fun x => (dx x).mp,?_,?_⟩
    · intro p hp
      obtain ⟨x,hx,y,hy,k⟩ := (pp p).mp (s p hp)
      exact ⟨x,hx,y,(C.2.2 y).mp hy,k⟩
    intro x hx y hy close
    obtain ⟨p,e,_⟩ := pairExists E C.zf x y
    apply (entry C.zf e).mpr
    apply h p ((pp _).mpr ⟨x,hx,y,(C.2.2 _).mpr hy,e⟩)
    intro n hn
    obtain ⟨a,b,⟨q,hq,l⟩,u,v⟩ := close n hn
    exact ⟨q,hq,x,y,a,b,e,l,u,v⟩
  rintro ⟨_,s,h⟩
  constructor
  · intro p hp
    obtain ⟨x,hx,y,hy,e⟩ := s p hp
    exact (pp p).mpr ⟨x,hx,y,(C.2.2 _).mpr hy,e⟩
  intro p hp close
  obtain ⟨x,hx,y,hy,e⟩ := (pp p).mp hp
  apply (entry C.zf e).mp
  apply h x hx y ((C.2.2 _).mp hy)
  intro n hn
  obtain ⟨q,hq,u,v,a,b,k,l,h₁,h₂⟩ := close n hn
  obtain ⟨rfl,rfl⟩ := (pairEquality E C.zf _ _ _ _ _ _ e k).mp rfl
  exact ⟨a,b,⟨q,hq,l⟩,h₁,h₂⟩

theorem zipProjection (H : modelsZF E) (pp : Product E D R P)
    (s : Sync E D R P Z f) (sa : incl E A P) (e : Correspond E P f A B) (hx : E x D) :
    (¬ ∃ y, graphValue E A x y) ↔ ∀ y, E y R → ∀ z, E z Z → Zip E x y z → ¬ E z B := by
  constructor
  · intro h y hy z hz k hb
    obtain ⟨p,l,_⟩ := pairExists E H x y
    have hp := (pp p).mpr ⟨x,hx,y,hy,l⟩
    have g := (s.2.2.2 _ _ _ _ hx hy l hz).mpr k
    exact h ⟨y,p,(e p z hp g).mpr hb,l⟩
  rintro h ⟨y,p,hp,l⟩
  obtain ⟨z,g,_⟩ := s.1.1.1.2 p (sa _ hp)
  have hy := (components H pp (sa _ hp) l).2
  have hz := s.1.2 _ _ g
  exact h y hy z hz ((s.2.2.2 _ _ _ _ hx hy l hz).mp g) ((e _ _ (sa _ hp) g).mp hp)

theorem imageSet (H : modelsZF E) (s : Sync E D R P Z f) (A : M) :
    ∃ B, incl E B Z ∧ Correspond E P f A B := by
  obtain ⟨g,hg,ig⟩ := inverse H s
  obtain ⟨B,sb,e⟩ := pullSet H Z g A hg.1
  exact ⟨B,sb,fun p z _ k => (e z p (s.1.2 _ _ k) ((ig _ _).mpr k)).symm⟩

omit [Nonempty M] in
theorem towerSub {k} (h : Tower E w R k X D A) : incl E A D := by
  cases k <;> rw [Tower] at h <;> exact h.1

theorem layers : Expected.layers.{u} := by
  intro M _ E w R C n
  induction n with
  | zero =>
    intro X D A dx
    rw [pi,Tower]
    constructor
    · rintro ⟨s,P,F,pp,h,e⟩
      exact ⟨s,F,(base C dx pp).mp h,e⟩
    rintro ⟨s,F,h,e⟩
    obtain ⟨P,pp,_⟩ := existsProduct E C.zf D R
    exact ⟨s,P,F,pp,(base C dx (P := P) pp).mpr h,e⟩
  | succ n ih =>
    intro X D A dx
    rw [pi,Tower]
    constructor
    · rintro ⟨s,P,F,pp,h,e⟩
      obtain ⟨Y,pr,_⟩ := existsProduct E C.zf X w
      obtain ⟨Z,zy⟩ := streamDomain C.zf w Y
      obtain ⟨f,k,_,pres⟩ := synchronous E w R C X D Y Z P dx pr zy pp
      obtain ⟨B,sb,corr⟩ := imageSet C.zf k F
      refine ⟨s,Y,Z,B,pr,zy,(ih Y Z B zy).mp ((pres _ _ _ (subset h) sb corr).1.mp h),?_⟩
      exact fun x hx => (e x hx).trans (zipProjection C.zf pp k (subset h) corr hx)
    rintro ⟨s,Y,Z,B,pr,zy,h,e⟩
    obtain ⟨P,pp,_⟩ := existsProduct E C.zf D R
    obtain ⟨f,k,_,pres⟩ := synchronous E w R C X D Y Z P dx pr zy pp
    obtain ⟨F,sf,corr⟩ := pullSet C.zf P f B k.1.1
    refine ⟨s,P,F,pp,(pres _ _ _ sf (towerSub h) corr).1.mpr ((ih Y Z B zy).mpr h),?_⟩
    exact fun x hx => (e x hx).trans (zipProjection C.zf pp k sf corr hx).symm

theorem constantRun (C : Context E w R) (hn : E n w) :
    ∃ y, E y R ∧ ∀ i, E i w → graphValue E y i n := by
  obtain ⟨y,g,e⟩ := graphOfFormula C.zf w (fun _ a => a = n)
    (Core.eq v0 (L2 0)) ![n] (by intro i a; exact Iff.rfl)
    (fun _ _ => ⟨n,rfl,fun _ h => h⟩)
  exact ⟨y,(C.2.2 _).mpr ⟨g,fun i a h => ((e i a).mp h).2.symm ▸ hn⟩,
    fun i hi => (e _ _).mpr ⟨hi,rfl⟩⟩

/-- A witness for the open complement records the length of a disjoint cylinder
in its first digit. Membership is decided by the next synchronized prefix. -/
theorem closedPi (C : Context E w R) (dx : Power E w X D)
    (h : pi E w R 0 (streams E D) A) : pi E w R 1 (streams E D) A := by
  rw [pi] at h
  obtain ⟨z,hz,h0⟩ := C.2.1.1.1
  obtain ⟨P,pp,_⟩ := existsProduct E C.zf D R
  let r := fun x y => ∃ n, graphValue E y z n ∧ ¬ ∃ a, E a A ∧ Agree E x a n
  let rule : Form (Option (Fin 2)) :=
    exist (exist (Core.pair v1 v0 v2 ⊓ exist (Core.eval v1 (L4 0) v0 ⊓
      (exist (Core.mem v0 (L5 1) ⊓ agreeF v3 v0 v1)).not)))
  obtain ⟨F,e⟩ := separate C.zf P (fun p => ∃ x y, kuratowski E x y p ∧ r x y)
    rule ![z,A] (by
      intro p
      simp only [rule,r,satEx,satAnd,satNot,satMem,satPair,satEval,satAgree]
      rfl)
  have test (x y) : graphValue E F x y ↔ E x D ∧ E y R ∧ r x y := by
    constructor
    · rintro ⟨p,hp,k⟩
      obtain ⟨l,a,b,t,u⟩ := (e _).mp hp
      obtain ⟨rfl,rfl⟩ := (pairEquality E C.zf _ _ _ _ _ _ k t).mp rfl
      exact ⟨(components C.zf pp l k).1,(components C.zf pp l k).2,u⟩
    rintro ⟨hx,hy,u⟩
    obtain ⟨p,k,_⟩ := pairExists E C.zf x y
    exact ⟨p,(e _).mpr ⟨(pp _).mpr ⟨x,hx,y,hy,k⟩,x,y,k,u⟩,k⟩
  apply (layers E w R C 0 X D A dx).mpr
  rw [Tower]
  refine ⟨h.1,F,⟨fun x => (dx x).mp,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨x,hx,y,hy,k⟩ := (pp p).mp ((e p).mp hp).1
    exact ⟨x,hx,y,(C.2.2 _).mp hy,k⟩
  · intro x hx y hy close
    obtain ⟨n,hn,_⟩ := hy.1.1.2 z hz
    have nw := hy.2 _ _ hn
    obtain ⟨m,hm,s⟩ := C.2.1.1.2 n nw
    obtain ⟨a,b,k,ag,bg⟩ := close m hm
    obtain ⟨_,hb,i,hi,no⟩ := (test _ _).mp k
    have zm := Opening.zeroIndex (show Opening.Context E w w z from ⟨C.zf,C.2.1,hz⟩)
      (.inl ⟨nw,s⟩) h0
    have eq := single hy.1 ((bg z zm i).mpr hi) hn
    subst i
    refine (test _ _).mpr ⟨hx,(C.2.2 _).mpr hy,n,hn,?_⟩
    rintro ⟨t,ht,l⟩
    exact no ⟨t,ht,fun j hj u => (ag j ((s j).mpr (.inl hj)) u).symm.trans (l j hj u)⟩
  intro x hx
  constructor
  · rintro ha ⟨y,k⟩
    obtain ⟨_,_,n,_,no⟩ := (test _ _).mp k
    exact no ⟨x,ha,fun _ _ _ => Iff.rfl⟩
  intro no
  apply h.2 x hx
  intro n hn
  obtain ⟨y,hy,k⟩ := constantRun C hn
  exact Classical.byContradiction fun bad => no ⟨y,(test _ _).mpr ⟨hx,hy,n,k z hz,bad⟩⟩

theorem raiseSigma (C : Context E w R) (dx : Power E w X D)
    (h : sigma E w R 1 (streams E D) A) : sigma E w R 2 (streams E D) A := by
  obtain ⟨s,P,F,pp,hf,e⟩ := (projection E w R C 0 _ _).mp h
  obtain ⟨Y,pr,_⟩ := existsProduct E C.zf X w
  obtain ⟨Z,zy⟩ := streamDomain C.zf w Y
  obtain ⟨f,k,_,pres⟩ := synchronous E w R C X D Y Z P dx pr zy pp
  obtain ⟨B,sb,corr⟩ := imageSet C.zf k F
  have h0 := (pres 0 F B (subset hf) sb corr).1.mp hf
  exact (projection E w R C 1 _ _).mpr ⟨s,P,F,pp,
    (pres 1 F B (subset hf) sb corr).1.mpr (closedPi C (X := Y) zy h0),e⟩

theorem dummyWitness (C : Context E w R) (h : pi E w R 1 S A) : sigma E w R 2 S A := by
  obtain ⟨P,pp,_⟩ := existsProduct E C.zf S.carrier R
  obtain ⟨f,g,e⟩ := graphOfFormula C.zf P (fun p x => ∃ y, kuratowski E x y p)
    (exist (Core.pair v1 v0 v2)) ![w] (by
      intro p x
      simp only [instanceRel,satEx,satPair]
      rfl) (by
      intro p hp
      obtain ⟨x,_,y,_,k⟩ := (pp p).mp hp
      exact ⟨x,⟨y,k⟩,fun _ ⟨_,l⟩ => ((pairEquality E C.zf _ _ _ _ _ _ l k).mp rfl).1⟩)
  have mf : Map E w (extend E S P) S f := by
    refine ⟨⟨g,?_⟩,fun n hn => ⟨n,hn,fun _ h => h,?_⟩⟩
    · intro p x k
      obtain ⟨hp,y,l⟩ := (e _ _).mp k
      exact (components C.zf pp hp l).1
    intro p q x a k l ag
    obtain ⟨_,y,u⟩ := (e _ _).mp k
    obtain ⟨_,b,v⟩ := (e _ _).mp l
    exact ((nearPair (S := S) (P := P) C.zf u v).mp ag).1
  obtain ⟨F,s,r⟩ := pullSet C.zf P f A g
  apply (projection E w R C 1 _ _).mpr
  refine ⟨subset h,P,F,pp,pullPi C.zf mf h s r,?_⟩
  intro x hx
  constructor
  · intro ha
    obtain ⟨z,hz,_⟩ := C.2.1.1.1
    obtain ⟨y,hy,_⟩ := constantRun C hz
    obtain ⟨p,k,_⟩ := pairExists E C.zf x y
    have hp := (pp p).mpr ⟨x,hx,y,hy,k⟩
    exact ⟨y,p,(r p x hp ((e _ _).mpr ⟨hp,y,k⟩)).mpr ha,k⟩
  rintro ⟨y,p,hp,k⟩
  exact (r p x (s p hp) ((e _ _).mpr ⟨s p hp,y,k⟩)).mp hp

theorem dual {l : ℕ} (H : modelsZF E) (h : sigma E w R l S B)
    (s : incl E A S.carrier) (e : ∀ x, E x S.carrier → (E x A ↔ ¬ E x B)) :
    pi E w R l S A := by
  obtain ⟨_,F,hf,k⟩ := h
  have eq : A = F := by
    apply extSet H
    intro x
    by_cases hx : E x S.carrier
    · rw [e x hx,k x hx,not_not]
    exact iff_of_false (fun a => hx (s x a)) (fun a => hx (subset hf x a))
  rwa [eq]

theorem lowest : Expected.lowest.{u} := by
  intro M _ E w R C X D A dx h
  rcases h with h|h
  · refine ⟨raiseSigma C dx h,?_⟩
    obtain ⟨s,B,k,e⟩ := h
    exact dual C.zf (dummyWitness C k) s e
  obtain ⟨B,s,e⟩ := complement C.zf D A
  have b : sigma E w R 1 (streams E D) B := ⟨s,A,h,e⟩
  exact ⟨dummyWitness C h,dual C.zf (raiseSigma C dx b) (subset h)
    (fun x hx => not_not.symm.trans (not_congr (e x hx).symm))⟩

theorem shiftAgree (K : Opening.Context E w w d) {m : M}
    (gx : graphOn E x w) (ga : graphOn E a w) (gb : graphOn E b w)
    (l : shift E w d x y) (r : shift E w d a b)
    (hn : E n w) (sn : nextSet E n m) (ag : Agree E y b m)
    (i : M) (hi : E i n) (u : M) (h : graphValue E x i u) : graphValue E a i u := by
  have iw := (omegaOrder E K.zf w K.nat).1 n hn i hi
  obtain ⟨j,_,sj,hj⟩ := l.2 _ _ h
  obtain ⟨v,hv,_⟩ := ga.1.2 i iw
  obtain ⟨k,_,sk,hk⟩ := r.2 _ _ hv
  rw [nextEq K.zf sk sj] at hk
  have jm := (Opening.succLT K iw hn sj sn).mpr hi
  rwa [single gb ((ag j jm u).mp hj) hk]

theorem dummy : Expected.dummy.{u} := by
  intro M _ E w R C n t A d full hd h
  have K : Opening.Context E w w d := ⟨C.zf,C.2.1,hd⟩
  obtain ⟨T,B,dt,pay,G,_,det⟩ := Opening.build K (Fault.fullValid C.zf C.2.1 full)
    (playersIn C.zf C.2.1) A
  obtain ⟨D,hD⟩ := separate C.zf R (branch E w w T)
    (InternalPlays.branch (some 0) (some 0) (some 1) v0) ![w,T] (by
      intro y
      rw [InternalPlays.branchReal]
      rfl)
  have body (y) : E y D ↔ branch E w w T y :=
    (hD y).trans (and_iff_right_of_imp fun k => (C.2.2 _).mpr k.1)
  refine ⟨T,B,D,dt,pay,G,body,?_,det⟩
  let r := fun y x => branch E w w t x ∧ shift E w d x y
  let rule : Form (Option (Option (Fin 3))) :=
    InternalPlays.branch (L2 0) (L2 0) (L2 1) v0 ⊓
      InternalPlays.shift (L2 0) (L2 2) v0 v1
  have total : ∀ y, E y D → ∃! x, r y x := by
    intro y hy
    have k := (body _).mp hy
    obtain ⟨x,hx,l⟩ := Opening.decodeBranch K dt k
    refine ⟨x,⟨hx,l⟩,?_⟩
    rintro a ⟨ha,m⟩
    have sub := Opening.pullIncl K ha.1.1 hx.1.1 k.1.1 m l (fun _ h => h) (fun _ h => h)
    apply graphSame C.zf ha.1.1 hx.1.1
    rintro i j ⟨z,hz,p⟩
    exact ⟨z,sub _ hz,p⟩
  obtain ⟨f,g,e⟩ := graphOfFormula C.zf D r rule ![w,t,d] (by
    intro y x
    simp only [instanceRel,rule,satAnd,InternalPlays.branchReal,InternalPlays.shiftReal]
    rfl) total
  have mf : Map E w (streams E D) (streams E R) f := by
    refine ⟨⟨g,fun y x k => (C.2.2 x).mpr ((e _ _).mp k).2.1.1⟩,?_⟩
    intro i hi
    obtain ⟨m,hm,si⟩ := C.2.1.1.2 i hi
    refine ⟨m,hm,fun j hj => (si j).mpr (.inl hj),?_⟩
    intro y b x a k l ag
    obtain ⟨hy,hx,u⟩ := (e _ _).mp k
    obtain ⟨hb,ha,v⟩ := (e _ _).mp l
    intro j hj c
    exact ⟨shiftAgree K hx.1.1 ha.1.1 ((body _).mp hb).1.1 u v hi si ag j hj c,
      shiftAgree K ha.1.1 hx.1.1 ((body _).mp hy).1.1 v u hi si (Agree.flip ag) j hj c⟩
  obtain ⟨_,F,hF,eq⟩ := h
  apply pullPi C.zf mf hF (fun y hy => (body y).mpr (G.2.2 y hy))
  intro y x hy k
  obtain ⟨_,hx,l⟩ := (e _ _).mp k
  have test := eq x ((C.2.2 _).mpr hx.1)
  constructor
  · intro hb
    obtain ⟨_,a,ha,no,m⟩ := (pay y).mp hb
    have same := single g k ((e _ _).mpr ⟨hy,ha,m⟩)
    subst a
    exact not_not.mp (mt test.mpr no)
  exact fun hf => (pay _).mpr ⟨((body y).mp hy).1,x,hx,fun ha => (test.mp ha) hf,l⟩

/-- Initial alphabet for the repeated countability step. -/
theorem integerEmbedding (C : Context E w R) : ∃ f, embedding E w w f := by
  obtain ⟨f,g,e⟩ := graphOfFormula C.zf w (fun i a => a = i)
    (Core.eq v0 v1) ![w] (by intro i a; exact Iff.rfl)
    (fun i _ => ⟨i,rfl,fun _ h => h⟩)
  refine ⟨f,⟨g,?_⟩,?_⟩
  · intro i a h
    obtain ⟨hi,rfl⟩ := (e _ _).mp h
    exact hi
  rintro i j a ⟨l,r⟩
  exact ((e _ _).mp l).2.symm.trans ((e _ _).mp r).2

/-- The terminal presentation feeds directly into the internal tree and
order construction, with a common enumeration for every payoff. -/
theorem terminalOrders (C : Context E w R) {e : M} (he : Enumeration E w e)
    (h : Tower E w R 0 X D A) :
    ∃ F U V, ClosedOn E w X D F ∧ Assignment E w e D F U V ∧
      ∀ x L, graphValue E V x L → (minimalProperty E w L ↔ E x A) := by
  rw [Tower] at h
  obtain ⟨_,F,hF,r⟩ := h
  obtain ⟨U,V,k,l⟩ := coanalyticOrders C.1 C.2.1 he A hF r
  exact ⟨F,U,V,hF,k,l⟩

end PC2D1.FND06.ProjectiveGames
