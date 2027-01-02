import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvenComparison
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalStages
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalLiftTests
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalOneStep
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.TypeArchive

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalEvenComparison
open TypeRecords LiftData ResponseTree D01_09e1 D01_09c2 PreExtender
open InternalIteration InternalOddRound InternalEvenRound
open DomainCopy ExtenderTruth TypeArchive
universe u
set_option maxHeartbeats 1200000
variable {M : Type u} [Nonempty M] {W : World M}
theorem tableOf {a : M} (H : modelsZF W.r) (C : PreExtender.Coding W.r a)
    (h : C.coded) : ∃ p, TypeArchive.Table W p a ∧
      ∀ i j, Index W p i.val j.val (C.pair i j).val := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,⟨C,?_⟩,fun i j => (hp _ _).mpr ⟨i,j,W.pairs _ _,rfl⟩⟩
  intro x y z
  constructor
  · intro hz
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩,k,e⟩ := (hp _ _).mp hz
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique k (W.pairs x y)
    exact ⟨hi,hj,e⟩
  · rintro ⟨hi,hj,e⟩
    exact (hp _ _).mpr ⟨⟨x,hi⟩,⟨y,hj⟩,W.pairs _ _,e⟩

theorem codesAgree (H : modelsZF W.r) {r s : M → M → Prop} {a b : M}
    (C : PreExtender.Coding r a) (D : PreExtender.Coding s b)
    (c : C.coded) (d : D.coded) (hr : r = W.r) (hs : s = W.r) (ab : a = b)
    (l : Below r a ≃ Below s b) (hl : ∀ x, (l x).val = x.val) (i j : Below r a) :
    l (C.pair i j) = D.pair (l i) (l j) := by
  subst r s b
  have e : ∀ x, l x = x := fun x => Subtype.ext (hl x)
  rw [e,e,e]
  obtain ⟨p,P,hp⟩ := tableOf H C c
  obtain ⟨q,Q,hq⟩ := tableOf H D d
  have o := (ordinalRealize W.r (fun _ => a) ()).2.1.mp C.ord
  apply Subtype.ext
  exact LocalIndex.agree H (P.localIndex o (fun _ => id)) (Q.localIndex o (fun _ => id))
    _ _ _ _ i.property j.property (hp i j) (hq i j)

def equivBelow {r s : M → M → Prop} {a b : M} (rs : r = s) (ab : a = b) :
    Below r a ≃ Below s b :=
  ⟨fun x => ⟨x.val,by rw [← rs,← ab]; exact x.property⟩,
   fun x => ⟨x.val,by rw [rs,ab]; exact x.property⟩,fun _ => rfl,fun _ => rfl⟩

theorem commonCodes {Q : Type u} {B : Base M Q} (H : modelsZF W.r)
    (E : Over W) (F : Short B) (G : Extender (ChangeBase.supplier B))
    (ag : ChangeBase.Agree B) (uses : ChangeBase.Uses G.toShort F)
    (sr : B.r = W.r) (crit : B.κ = E.B.κ) (sup : B.support = E.B.support)
    (gr : G.graph = E.E.graph) :
    ∃ (k : B.K ≃ E.B.K) (l : B.Lg ≃ E.B.Lg),
      (∀ x, (k x).val = x.val) ∧ (∀ x, (l x).val = x.val) ∧
      ∀ X : B.Input, ∀ Y : E.B.Input,
      (∀ i j, B.small.pair i j ∈ X.val ↔ E.B.small.pair (k i) (k j) ∈ Y.val) →
      ∀ a b, B.large.pair a b ∈ F.image X ↔ E.B.large.pair (l a) (l b) ∈ E.E.image Y := by
  let k := equivBelow (sr.trans E.ambient.symm) crit
  let l := equivBelow (sr.trans E.ambient.symm) sup
  have big := codesAgree H B.large E.B.large B.ambientCode E.B.ambientCode sr E.ambient sup l
    (fun _ => rfl)
  have little (i j) : k (B.small.pair i j) = E.B.small.pair (k i) (k j) := by
    apply Subtype.ext
    change (B.small.pair i j).val = _
    rw [B.restrictPair,E.B.restrictPair]
    exact congrArg Subtype.val (big (B.lift i) (B.lift j))
  refine ⟨k,l,fun _ => rfl,fun _ => rfl,?_⟩
  intro X Y same a b
  let X' : (ChangeBase.supplier B).Input := ⟨X.val,(ag _).mp X.property⟩
  obtain ⟨x,y,hx,hy,gv⟩ := G.codes.1 X'
  change graphValue B.r G.graph x y at gv
  rw [sr,gr,← E.ambient] at gv
  obtain ⟨Z,hz,hd⟩ := ChangeBase.graphEntry E.E.codes gv
  have eq : Z = Y := by
    apply Subtype.ext
    apply Set.ext
    intro t
    obtain ⟨s,rfl⟩ := k.surjective t
    obtain ⟨i,j,rfl⟩ := B.small.onto s
    rw [← hz.2, little,← same,← little]
    have xx : B.r (B.small.pair i j).val x ↔ B.small.pair i j ∈ X.val := hx.2 _
    rw [← xx]
    change E.B.r _ _ ↔ B.r _ _
    exact iff_of_eq (congrFun (congrFun (E.ambient.trans sr.symm) _ ) x)
  subst Z
  rw [uses X X' rfl,← big,← hd.2]
  have yy : B.r (B.large.pair a b).val y ↔ B.large.pair a b ∈ G.image X' := hy.2 _
  exact yy.symm.trans (iff_of_eq (congrFun (congrFun (sr.trans E.ambient.symm) _) y))

open JointFoundations.FND02.Reflection
def inc (S : Set M) : S ↪ M := ⟨Subtype.val,Subtype.val_injective⟩

theorem below {x a b : M} (H : modelsZF W.r) (ob : IsOrdinal W.r b)
    (lt : W.r a b) (h : ∀ z, W.r z x → inV W z a) : inV W x b := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r H Fin.elim0
  have O := D01_09c4.ord ob
  have A := ordMember O lt
  obtain ⟨K,hK⟩ := (V.2.2.1 a A).exists
  obtain ⟨L,hL⟩ := (V.2.2.1 b O).exists
  obtain ⟨c,hc⟩ := (V.1.1 x).exists
  have sub := (V.1.2 x c hc).2.2.2 a A |>.mpr fun z hz d hd =>
    ((V.2.2.2.1 _ _ hK).2.2.2.2.2 _ _ hd).mp ((inVIff H V hK _).mp (h z hz))
  apply (inVIff H V hL _).mpr
  apply ((V.2.2.2.1 _ _ hL).2.2.2.2.2 _ _ hc).mpr
  rcases (ordinalComparison _ H _ _ (V.1.2 _ _ hc).1 A).2.2.2.1.mp sub with t|t
  · exact O.1 _ lt _ t
  · rwa [t]

theorem levelAt {a : M} (H : modelsZF W.r) (oa : IsOrdinal W.r a) :
    ∃ K, (∀ z, W.r z K ↔ inV W z a) ∧ transSet W.r K := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r H Fin.elim0
  obtain ⟨K,hK⟩ := (V.2.2.1 a (D01_09c4.ord oa)).exists
  exact ⟨K,fun z => (inVIff H V hK z).symm,(V.2.2.2.1 _ _ hK).1⟩

theorem agreeSmall {S P : Set M} {l x : M} (H : modelsZF W.r)
    (ag : InternalStages.AgreeBelow W.r S P l) (h : inV W x l) : x ∈ S ↔ x ∈ P := by
  obtain ⟨r,q,hier⟩ := cumulativeHierarchy.{u}
  have V := hier W.r H Fin.elim0
  obtain ⟨K,hK⟩ := (V.2.2.1 l (D01_09c4.ord h.1)).exists
  obtain ⟨z,hz⟩ := (V.1.1 x).exists
  exact ag _ V.1 (fun i j => drel r i j) _ _ hz
    (((V.2.2.2.1 _ _ hK).2.2.2.2.2 x z hz).mp ((inVIff H V hK x).mp h))


variable {S P T : Set M} [Nonempty S] {U : World S}
def sameVal (P S : Set M) (x : P) (y : S) := x.val = y.val

theorem towers (J : Inclusion U W (inc S)) (tr : Core.transitiveClass W.r P)
    (ords : ∀ a, isOrdSet W.r a → a ∈ S)
    {B : Base S P} (E : Over U) (ps : B.s = Absolute.sub W.r P)
    (cut : B.cut.val = E.B.κ.val)
    {l : M} (dl : TypeRecords.Domain W l) (lt : W.r E.B.κ.val l)
    (ag : InternalStages.AgreeBelow W.r S P l) :
    ∃ V Y, Tower B V ∧ Tower E.B Y ∧
      (∀ i, Segment B E.B (sameVal P S) (V i) (Y i)) ∧
      (∀ x, E.B.s x (Y 0) ↔ inV U x E.B.κ) := by
  have F := J.outer
  have ol := D01_09c4.ord dl.1
  let next (i : Below W.r l) : Below W.r l :=
    ⟨(dl.2.2 _ i.property).choose,(dl.2.2 _ i.property).choose_spec.2⟩
  let a : ℕ → Below W.r l := Nat.rec ⟨E.B.κ.val,lt⟩ (fun _ => next)
  have step (n) : W.r (a n).val (a (n+1)).val := (dl.2.2 _ (a n).property).choose_spec.1
  let b (n) : S := ⟨_,ords _ (ordMember ol (a n).property)⟩
  have oa (n) : IsOrdinal W.r (a n).val :=
    (ordinalRealize W.r (fun _ => (a n).val) ()).2.1.mpr (ordMember ol (a n).property)
  have ob (n) := (InternalRecordTests.ordinal J (b n)).mpr (oa n)
  choose Y hY trans using fun n => levelAt J.ground (ob n)
  have lvl (n) (x : S) : W.r x.val (Y n).val ↔ inV W x.val (a n).val :=
    (J.mem x (Y n)).trans ((hY n x).trans (InternalRecordTests.rank J x (b n)))
  have small (n) (z) (hz : W.r z (Y n).val) : inV W z (a n).val := by
    obtain ⟨x,_,rfl⟩ := (J.members _ z).mp hz
    exact (lvl n x).mp hz
  have bound (n) (z) (hz : setIncl W.r z (Y n).val) : inV W z (a (n+1)).val :=
    below F (oa (n+1)) (step n) fun t h => small n t (hz t h)
  have existP (n) : (Y n).val ∈ P :=
    (agreeSmall F ag (below F dl.1 (a n).property (small n))).mp (Y n).property
  let V (n) : P := ⟨_,existP n⟩
  have mono (n) (z) (hz : W.r z (Y n).val) : W.r z (Y (n+1)).val := by
    obtain ⟨x,_,rfl⟩ := (J.members _ z).mp hz
    exact (lvl _ x).mpr (inVMono F (oa (n+1)) (step n) (small n _ hz))
  have start (x) (hx : W.r x E.B.κ.val) : W.r x (Y 0).val :=
    (lvl 0 ⟨x,ords x (ordMember (ordMember ol lt) hx)⟩).mpr (ordinalInV F (oa 0) hx)
  have rel (x y : S) : E.B.s x y ↔ W.r x.val y.val := by
    rw [E.ground]; exact (J.mem x y).symm
  have rp (x y : P) : B.s x y ↔ W.r x.val y.val := by rw [ps]
  have down (n) : transSet W.r (Y n).val := by
    intro x hx z hz
    obtain ⟨v,hv,rfl⟩ := (J.members _ x).mp hx
    obtain ⟨w,hw,rfl⟩ := (J.members v z).mp hz
    exact (J.mem _ _).mpr (trans n _ hv _ hw)
  refine ⟨V,Y,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩
  · exact fun x h => (rp _ _).mpr (start _ (cut ▸ (rp _ _).mp h))
  · exact fun n x h => (rp _ _).mpr (mono n _ ((rp _ _).mp h))
  · intro n x h
    have r := bound n x.val fun z hz => (rp ⟨z,tr _ _ hz x.property⟩ _).mp
      (h _ ((rp _ _).mpr hz))
    have sx := (agreeSmall F ag (inVMono F dl.1 (a (n+1)).property r)).mpr x.property
    exact (rp _ _).mpr ((lvl _ ⟨_,sx⟩).mpr r)
  · intro x h
    rw [E.cut] at h
    exact (rel _ _).mpr (start _ ((rel _ _).mp h))
  · exact fun n x h => (rel _ _).mpr (mono n _ ((rel _ _).mp h))
  · intro n x h
    apply (rel _ _).mpr
    apply (lvl _ x).mpr
    apply bound
    intro z hz
    obtain ⟨y,hy,rfl⟩ := (J.members x z).mp hz
    exact (rel _ _).mp (h y (by rw [E.ground]; exact hy))
  · exact fun n => ⟨rfl,fun x hx z hz => (rp _ _).mpr (down n _ ((rp _ _).mp hx) _ ((rp _ _).mp hz)),
      fun x hx z hz => (rel _ _).mpr (down n _ ((rel _ _).mp hx) _ ((rel _ _).mp hz))⟩
  · intro x
    rw [E.ground]
    exact hY 0 x

variable {ω c o e b κ ρ g : M}

def tracePair (W : World M) {S : Set M} {U : World S} (E : Over U)
    (ω c o : M) (a C v : S) (x y : M) :=
  ∃ (f : Fn E.B) (i : E.B.Lg), Within f a ∧ Within f v ∧
    QuotientName W.r ω c o f.val.val i.val.val x ∧
    graphValue W.r C.val (W.pair f.val.val i.val.val) y

theorem traceRigid (J : Inclusion U W (inc S)) (E : Over U)
    (sd : ∀ {α : Type} (x : α), D W.r (fun s => s x ∈ S))
    (a C v : S)
    (step : ∀ x y, tracePair W E ω c o a C v x y →
      (∀ z, W.r z x → ∃ w, W.r w y ∧ tracePair W E ω c o a C v z w) ∧
      ∀ w, W.r w y → ∃ z, W.r z x ∧ tracePair W E ω c o a C v z w) :
    ∀ x y, tracePair W E ω c o a C v x y → x = y := by
  have H := J.outer
  obtain ⟨_,_,_,uni⟩ := InternalEvaluation.uniformFormulas.{u}
  have qd {α : Type} (f i x : α) : D W.r (fun s => QuotientName W.r ω c o (s f) (s i) (s x)) :=
    (InternalStages.nameD (uni W.r) ω c (none : Option α) (some f) (some i) (some x)).sub
      (fun j => j.elim (.inr o) Sum.inl)
  let R := fun x y => ∃ f i, f ∈ S ∧ i ∈ S ∧ W.r i E.B.support.val ∧
    graphOn W.r f E.B.κ.val ∧ (∀ j z, graphValue W.r f j z → W.r z a.val ∧ W.r z v.val) ∧
    QuotientName W.r ω c o f i x ∧ ∃ p, p = W.pair f i ∧ graphValue W.r C.val p y
  have dr {α : Type} (x y : α) : D W.r (fun s => R (s x) (s y)) := by
    unfold R
    repeat' first | apply sd | apply qd | apply Codes.fnD | apply Codes.memC | apply graphD |
      apply Codes.graphC | apply dpair H | apply D.and | apply D.all | apply D.imp | apply D.ex
  have iff (x y) : R x y ↔ tracePair W E ω c o a C v x y := by
    constructor
    · rintro ⟨f,i,sf,si,hi,hf,r,n,_,rfl,gy⟩
      let F : Fn E.B := ⟨⟨f,sf⟩,by rw [E.ground,E.cut]; exact InternalLiftTests.graphBack J hf⟩
      let I : E.B.Lg := ⟨⟨i,si⟩,by rw [E.ambient]; exact (J.mem _ _).mp hi⟩
      have pair (j : E.B.K) : E.B.s (value F j) a ∧ E.B.s (value F j) v := by
        have u := readVal F j
        have u := (congrArg (fun r => graphValue r F.val (ground j) (value F j)) E.ground).mp u
        have h := r _ _ ((J.gv _ _ _).mpr u)
        exact ⟨(iff_of_eq (congrFun (congrFun E.ground _) _)).mpr ((J.mem _ _).mp h.1),
          (iff_of_eq (congrFun (congrFun E.ground _) _)).mpr ((J.mem _ _).mp h.2)⟩
      exact ⟨F,I,fun j => (pair j).1,fun j => (pair j).2,n,gy⟩
    rintro ⟨f,i,ha,hv,n,gy⟩
    have ra := (D01_09c4.repWithin (e := E) f a).mpr ha
    have rv := (D01_09c4.repWithin (e := E) f v).mpr hv
    refine ⟨_,_,f.val.property,i.val.property,(J.mem _ _).mpr (E.ambient ▸ i.property),
      J.graph ra.1,?_,n,_,rfl,gy⟩
    intro j z h
    obtain ⟨j',_,rfl⟩ := (J.members E.B.κ j).mp (((J.graph ra.1).1.1 j).mpr ⟨z,h⟩)
    obtain ⟨z',rfl⟩ := J.valuePreimage h
    have g' := (J.gv f.val j' z').mp h
    exact ⟨(J.mem _ _).mpr (ra.2 _ _ g'),(J.mem _ _).mpr (rv.2 _ _ g')⟩
  refine setInduction H ?_ ?_
  · apply D.all
    exact ((dr _ _).cong fun _ => iff _ _).imp (deq _ _ _)
  intro x ih y h
  obtain ⟨l,r⟩ := step x y h
  apply setExt H
  intro z
  constructor
  · intro hz
    obtain ⟨w,hw,k⟩ := l z hz
    rwa [ih _ hz w k]
  · intro hz
    obtain ⟨w,hw,k⟩ := r z hz
    rwa [← ih _ hw z k]

open D01_09c4
theorem restrictTwo {Q : Type u} {B : Base M Q} (H : Fragment B) (F : Short B)
    (σ : ExtenderTruth.Rep B → Ordinal.{0}) (d : Q → Fn B) (hd : ∀ q i, value (d q) i = q)
    {f : Fn B} {i : B.Lg} {x : Ult F σ} {a v : Q} (ha : Within f a) (hv : Within f v)
    (ta : Trans B.s a) (tv : Trans B.s v) (hx : edge F σ x (name F σ (f,i))) :
    ∃ g j, x = name F σ (g,j) ∧ Within g a ∧ Within g v := by
  obtain ⟨_,⟨m,b⟩,rfl⟩ := x
  obtain ⟨w,h⟩ := ((memIff H F (m,b) (f,i)).mp ((member H F σ _ _).mp hx)).point
  obtain ⟨g,j,e,hg⟩ := SeedOrdinal.restrictRep H F σ d hd f i _ hx (value m (w b))
  have bound {t} (ht : Within f t) (tr : Trans B.s t) : Within g t := by
    intro k
    rcases hg k with r|⟨l,r⟩
    · exact r.symm ▸ tr _ (ht (w i)) _ h
    exact tr _ (ht l) _ r
  exact ⟨g,j,e,bound ha ta,bound hv tv⟩

theorem collapseField (J : Inclusion U W (inc S)) (E : Over U)
    (sd : ∀ {α : Type} (x : α), D W.r (fun s => s x ∈ S))
    (un : ∀ f i x y, QuotientName W.r ω c o f i x → QuotientName W.r ω c o f i y → x = y)
    (fr : Fragment E.B) (σ : ExtenderTruth.Rep E.B → Ordinal.{0})
    (d : S → Fn E.B) (hd : ∀ q i, value (d q) i = q)
    {v a C field y : S} (tv : Trans E.B.s v)
    (cv : Cover U E a C field)
    (diag : Diagram (edge E.E.toShort σ) U.r (links E σ a C))
    {L : Ult E.E.toShort σ → M → Prop} (dl : Diagram (edge E.E.toShort σ) W.r L)
    (reads : ∀ f : Fn E.B, Within f v → ∀ i : E.B.Lg,
      ∃ x, QuotientName W.r ω c o f.val.val i.val.val x ∧ L (name E.E.toShort σ (f,i)) x)
    {x : M} {q : Ult E.E.toShort σ} (hx : L q x) (hy : links E σ a C q y)
    (hfield : E.B.s field v) (eq : ∀ i, q = name E.E.toShort σ (d field,i)) : x = y.val := by
  have ta : Trans E.B.s a := by rw [E.ground]; exact cv.2.1
  have both {z : Ult E.E.toShort σ} {X : M} {Y : S} (l : L z X) (r : links E σ a C z Y)
      (f : Fn E.B) (i) (e : z = name E.E.toShort σ (f,i)) (ha : Within f a) (hv : Within f v) :
      tracePair W E ω c o a C v X Y.val := by
    subst z
    obtain ⟨x',nx,l'⟩ := reads f hv i
    obtain ⟨y',gy⟩ := (cv.2.2 _ ((repWithin (e := E) f a).mpr ha) i).1.exists
    have r' : links E σ a C (name E.E.toShort σ (f,i)) y' := ⟨_,_,ha,rfl,gy⟩
    obtain rfl := (dl.eq l l').mp rfl
    obtain rfl := (diag.eq r r').mp rfl
    have h := (J.gv _ _ _).mpr gy
    rw [J.pair] at h
    exact ⟨f,i,ha,hv,nx,h⟩
  refine traceRigid J E sd a C v ?_ x y.val
    (both hx hy _ ⟨_,E.B.lt⟩ (eq _) (fun i => by rw [hd,E.ground]; exact cv.1)
      (fun i => by rw [hd]; exact hfield))
  rintro X Y ⟨f,i,ha,hv,n,gy⟩
  obtain ⟨X',nn,ll⟩ := reads f hv i
  obtain rfl := un _ _ _ _ n nn
  obtain ⟨Y',rfl⟩ := J.valuePreimage (g := C) gy
  have rr : links E σ a C (name E.E.toShort σ (f,i)) Y' := by
    refine ⟨_,_,ha,rfl,(J.gv _ _ _).mp ?_⟩
    rw [J.pair]
    exact gy
  constructor
  · intro z hz
    obtain ⟨u,lu⟩ := dl.right ll z hz
    have h := (dl.mem lu ll).mpr hz
    obtain ⟨w,rw⟩ := diag.left rr u h
    obtain ⟨g,j,eg,ga,gv⟩ := restrictTwo fr _ σ d hd ha hv ta tv h
    exact ⟨_,(J.mem _ _).mpr ((diag.mem rw rr).mp h),both lu rw g j eg ga gv⟩
  intro w hw
  obtain ⟨w',hw',rfl⟩ := (J.members Y' w).mp hw
  obtain ⟨u,ru⟩ := diag.right rr w' hw'
  have h := (diag.mem ru rr).mpr hw'
  obtain ⟨z,lz⟩ := dl.left ll u h
  obtain ⟨g,j,eg,ga,gv⟩ := restrictTwo fr _ σ d hd ha hv ta tv h
  exact ⟨z,(dl.mem lz ll).mp h,both lz ru g j eg ga gv⟩

open InternalEvaluation (stage)

theorem composeDiagram {X Y : Type u} {r : X → X → Prop} {s : Y → Y → Prop}
    {D : X → Y → Prop} (d : Diagram r s D) (tr : Core.transitiveClass W.r T)
    (p : X → T) (inj : Function.Injective p) (sur : Function.Surjective p)
    (mem : ∀ x y, r x y ↔ W.r (p x).val (p y).val) :
    Diagram s W.r (fun y z => ∃ x, D x y ∧ (p x).val = z) := by
  constructor
  · rintro _ _ _ _ ⟨x,h,rfl⟩ ⟨y,k,rfl⟩
    exact (d.eq h k).symm.trans ⟨fun e => e ▸ rfl,fun e => inj (Subtype.ext e)⟩
  · rintro _ _ _ _ ⟨x,h,rfl⟩ ⟨y,k,rfl⟩
    exact (d.mem h k).symm.trans (mem _ _)
  · rintro _ _ ⟨x,h,rfl⟩ z hz
    obtain ⟨y,k⟩ := d.right h _ hz
    exact ⟨_,y,k,rfl⟩
  · rintro _ _ ⟨x,h,rfl⟩ z hz
    obtain ⟨y,e⟩ := sur ⟨z,tr _ _ hz (p x).property⟩
    have h' := congrArg Subtype.val e
    obtain ⟨u,k⟩ := d.left h y ((mem _ _).mpr (by rw [h']; exact hz))
    exact ⟨u,y,k,h'⟩

variable {s : S.Nonempty} {q : P.Nonempty} {t : T.Nonempty}
theorem reprAtZero (A : Iteration.Active (stage W.r S s) (stage W.r P q) (stage W.r T t))
    (r : ExtenderTruth.Rep A.B → Ordinal.{0}) :
    ∃ p : Ult A.F r → T, Function.Injective p ∧ Function.Surjective p ∧
    (∀ x y, edge A.F r x y ↔ W.r (p x).val (p y).val) ∧
    ∀ f i, p (name A.F r (f,i)) = A.repr (name A.F A.rank (f,i)) := by
  let pick (x : Ult A.F r) := x.property.choose
  have pickEq (x : Ult A.F r) : name A.F r (pick x) = x := Subtype.ext x.property.choose_spec
  let p (x) : T := A.repr (name A.F A.rank (pick x))
  have eq (x) : p (name A.F r x) = A.repr (name A.F A.rank x) := by
    apply congrArg A.repr
    rw [(laws A.fragment _ _).equal,← (laws A.fragment A.F r).equal]
    exact pickEq _
  refine ⟨p,?_,?_,?_,fun _ _ => eq _⟩
  · intro x y h
    have w := A.repr.injective h
    rw [(laws A.fragment _ _).equal,← (laws A.fragment A.F r).equal,pickEq,pickEq] at w
    exact w
  · intro z
    obtain ⟨x,rfl⟩ := A.repr.surjective z
    obtain ⟨_,f,rfl⟩ := x
    exact ⟨_,eq f⟩
  · intro x y
    obtain ⟨_,f,rfl⟩ := x
    obtain ⟨_,g,rfl⟩ := y
    change edge A.F r (name A.F r f) (name A.F r g) ↔
      W.r (p (name A.F r f)).val (p (name A.F r g)).val
    rw [eq,eq,member A.fragment,← member A.fragment A.F A.rank]
    exact A.iso (Core.mem (0 : Fin 2) 1) ![name A.F A.rank f,name A.F A.rank g]

theorem readCommon (E : Over U) {B : Base S P} {F : Short B}
    (sh : Shared F E.E.toShort (sameVal P S)) (seeds : ∀ i, (sh.l i).val = i.val)
    {V : ℕ → P} {Y : ℕ → S} (ty : Tower E.B Y) (seg : ∀ i, Segment B E.B (sameVal P S) (V i) (Y i))
    {r : ExtenderTruth.Rep B → Ordinal.{0}} {σ : ExtenderTruth.Rep E.B → Ordinal.{0}}
    {D : Ult F r → Ult E.E.toShort σ → Prop}
    (rep : ∀ (f : Fn B) (h : Fn E.B), Within f (V 1) →
      (∀ i, sameVal P S (value f i) (value h (sh.k i))) →
      ∀ i, D (name F r (f,i)) (name E.E.toShort σ (h,sh.l i)))
    {p : Ult F r → T}
    (named : ∀ f i, QuotientName W.r ω c o f.val.val i.val.val (p (name F r (f,i))).val)
    (f : Fn E.B) (hf : Within f (Y 1)) (i : E.B.Lg) :
    ∃ x, QuotientName W.r ω c o f.val.val i.val.val x ∧
      ∃ y, D y (name E.E.toShort σ (f,i)) ∧ (p y).val = x := by
  obtain ⟨a,ha⟩ := sh.common.right (seg 4).related _ (ty.bound 1 f hf)
  let h : Fn B := ⟨a,sh.common.rev.graph ha sh.cut f.property⟩
  have val (j) : sameVal P S (value h j) (value f (sh.k j)) := by
    obtain ⟨x,y,u,v,g⟩ := sh.common.val (show sameVal P S h.val f.val from ha) (readVal h j)
    rw [(sh.common.eq u (sh.coord j)).mp rfl] at g
    rwa [← (f.property.1.2 _ (E.B.identify (sh.k j)).property).unique g (readVal f _)]
  have wh : Within h (V 1) := fun j => (sh.common.mem (val j) (seg 1).related).mpr (hf _)
  obtain ⟨j,rfl⟩ := sh.l.surjective i
  refine ⟨_,?_,_,rep h f wh val j,rfl⟩
  rw [seeds]
  rw [← show h.val.val = f.val.val from ha]
  exact named h j

def Presented (W : World M) (S P T : Set M) (ω c o b e κ ρ g : M) :=
  ∃ (s : S.Nonempty) (q : P.Nonempty) (t : T.Nonempty)
    (A : Iteration.Active (stage W.r S s) (stage W.r P q) (stage W.r T t)),
    A.Nice ∧ A.B.κ.val = κ ∧ A.B.cut.val = κ ∧ A.B.support.val = ρ ∧ A.E.graph.val = g ∧
    (∀ x, (A.B.identify x).val.val = x.val.val) ∧
    (∀ f i, QuotientName W.r ω c o f.val.val i.val.val
      (A.repr (name A.F A.rank (f,i))).val) ∧
    (∀ x y, Map W.r ω c b e x.val y.val ↔ A.map x = y) ∧
    SetTheory.elementary (stage W.r P q).r (stage W.r T t).r A.map

theorem fieldMaps (J : Inclusion U W (inc S)) (Z : SetTheory.models U.r Core.ZFC)
    (E : Over U) (sd : ∀ {α : Type} (x : α), D W.r (fun s => s x ∈ S))
    (ords : ∀ a, isOrdSet W.r a → a ∈ S)
    (tr : Core.transitiveClass W.r P) (tt : Core.transitiveClass W.r T)
    (pres : Presented W S P T ω c o b e κ ρ g)
    (un : ∀ f i x y, QuotientName W.r ω c o f i x → QuotientName W.r ω c o f i y → x = y)
    {l : M} (dl : TypeRecords.Domain W l) (lt : W.r κ l)
    (ag : InternalStages.AgreeBelow W.r S P l)
    (crit : E.B.κ.val = κ) (sup : E.B.support.val = ρ) (gr : E.E.graph.val = g)
    {R y z τ code : S} (small : ∀ x, U.r x R → inV U x E.B.κ)
    (ch : InternalOneStep.Changed.{u,u} U E E.B.κ R y z τ code) :
    Map W.r ω c b e κ y.val ∧ Map W.r ω c b e R.val z.val := by
  obtain ⟨s,q,t,A,_,ak,ac,ar,agf,idA,an,am,_⟩ := pres
  have sr : A.B.r = U.r := A.supply.trans (funext fun x => funext fun y => propext (J.mem x y))
  have ps : A.B.s = Absolute.sub W.r P := A.parent
  have cut := ac.trans crit.symm
  obtain ⟨k,h,hk,hh,images⟩ := commonCodes J.ground E A.F A.E A.agree A.uses sr
    (Subtype.ext (ak.trans crit.symm)) (Subtype.ext (ar.trans sup.symm))
    (Subtype.ext (agf.trans gr.symm))
  have rp (x y : P) : A.B.s x y ↔ W.r x.val y.val := by rw [ps]
  have rs (x y : S) : E.B.s x y ↔ W.r x.val y.val := by rw [E.ground]; exact (J.mem x y).symm
  have dg : Diagram A.B.s E.B.s (sameVal P S) := by
    constructor
    · intro x y z w a d
      change x.val = y.val at a
      change z.val = w.val at d
      exact ⟨fun h => Subtype.ext (a.symm.trans ((congrArg (fun x : P => x.val) h).trans d)),
        fun h => Subtype.ext (a.trans ((congrArg Subtype.val h).trans d.symm))⟩
    · intro x y z w a d
      refine (rp x z).trans (Iff.trans ?_ (rs y w).symm)
      rw [show x.val = y.val from a,show z.val = w.val from d]
    · intro x y a z hz
      have u := (rp _ _).mp hz
      rw [a] at u
      obtain ⟨w,_,eq⟩ := (J.members y z.val).mp u
      exact ⟨w,eq.symm⟩
    intro x y a w hw
    have u := (rs _ _).mp hw
    rw [← a] at u
    exact ⟨⟨_,tr _ _ u x.property⟩,rfl⟩
  let sh : Shared A.F E.E.toShort (sameVal P S) :=
    ⟨k,h,dg,by rw [E.cut]; exact cut,fun i =>
      (idA i).trans ((congrArg Subtype.val ((E.id (k i)).trans (hk i))).symm),images⟩
  obtain ⟨V,Y,tv,ty,seg,base⟩ := towers J tr ords E ps cut dl (crit.symm ▸ lt) ag
  obtain ⟨r,hr,run⟩ := ch sh A.fragment V Y tv ty seg base
  let r₀ : ExtenderTruth.Rep A.B → Ordinal.{0} := fun _ => 0
  let σ : ExtenderTruth.Rep E.B → Ordinal.{0} := fun _ => 0
  have fr : Fragment E.B := (classUltrapower.{u,0} (ub E)
    (by rw [E.ambient]; exact Z) E.E.toShort E.E.graph E.E.codes).1
  obtain ⟨d,j,hd,hj,_⟩ := (laws A.fragment A.F r₀).embedding
  obtain ⟨f,i,hf,hi,_⟩ := (laws fr E.E.toShort σ).embedding
  obtain ⟨D,cmp,rk,rr,tk,tr',rep⟩ := run r₀ σ d f j i hd hj hf hi
  obtain ⟨p,inj,sur,mem,np⟩ := reprAtZero A r₀
  have diag := composeDiagram cmp tt p inj sur mem
  have named (v a) : QuotientName W.r ω c o v.val.val a.val.val (p (name A.F r₀ (v,a))).val := by
    rw [np]; exact an v a
  have reads := readCommon E sh hh ty seg rep (p := p) named
  have mp (x) : Map W.r ω c b e x.val (p (j x)).val := by
    apply (am _ _).mpr
    rw [hj x ⟨_,A.B.lt⟩,np]
    unfold Iteration.Active.map
    apply congrArg A.repr
    rw [(laws A.fragment _ _).equal,eqIff A.fragment]
    exact (bigTrue A.F).mono fun w _ => (A.constant x _).trans (hd x _).symm
  obtain ⟨a,C,cv,dc,lc,_⟩ := tk
  obtain ⟨a',C',cv',dc',lc',_⟩ := tr'
  have ky := collapseField J E sd un fr σ f hf (seg 1).trans' cv dc diag reads
    ⟨_,rk,rfl⟩ lc (by rw [← E.cut]; exact ty.power 0 _ ty.start) (hi _)
  have rz := collapseField J E sd un fr σ f hf (seg 1).trans' cv' dc' diag reads
    ⟨_,rr,rfl⟩ lc' (ty.power 0 _ (fun x hx => (base x).mpr (small x (E.ground ▸ hx)))) (hi _)
  rw [← ky,← rz,← ac,← show r.val = R.val from hr]
  exact ⟨mp _,mp _⟩

theorem mkIncl (F : modelsZF W.r) (tr : Core.transitiveClass W.r S)
    (Z : SetTheory.models U.r Core.ZFC) (rel : ∀ x y, U.r x y ↔ W.r x.val y.val) :
    Inclusion U W (inc S) := by
  refine ⟨fun _ h => Z _ (.inr h),F,fun x z => ?_⟩
  constructor
  · intro h
    exact ⟨⟨z,tr _ _ h x.property⟩,(rel _ _).mpr h,rfl⟩
  rintro ⟨y,h,rfl⟩
  exact (rel _ _).mp h

theorem lowerToTarget [Nonempty T] {V : World T} (J : Inclusion U W (inc S))
    (I : Inclusion V W (inc T)) {m l τ d y z : S}
    (hy : y.val ∈ T) (hz : z.val ∈ T) (low : bareLower U m τ d l y z) :
    ∃ L N D B K Z : T, L.val = l.val ∧ N.val = m.val ∧ D.val = τ.val ∧
      K.val = y.val ∧ Z.val = z.val ∧
      (Internal.pack V N D B).val = (Internal.pack U m τ d).val ∧ bareLower V N D B L K Z := by
  obtain ⟨p,hp,h⟩ := low
  have i := (InternalRecordTests.initial J _ _ _).mp hp
  have u := (InternalRecordTests.lowerTest J _ _ _ _ _ _ _).mp h
  obtain ⟨_,_,_,_,code⟩ := u
  let K : T := ⟨_,hy⟩
  let Z : T := ⟨_,hz⟩
  obtain ⟨_,_,e⟩ := (I.members Z _).mp code
  obtain ⟨_,a,_,_,ea⟩ := InternalRecordTests.unpair I e
  obtain ⟨L,b,_,el,eb⟩ := InternalRecordTests.unpair I ea
  obtain ⟨N,c,_,en,ec⟩ := InternalRecordTests.unpair I eb
  obtain ⟨P,r,_,ep,er⟩ := InternalRecordTests.unpair I ec
  obtain ⟨v,_,_,ev,_⟩ := InternalRecordTests.unpair I er
  obtain ⟨_,w,_,_,ew⟩ := InternalRecordTests.unpair I ev
  obtain ⟨D,q,_,ed,eq⟩ := InternalRecordTests.unpair I ew
  obtain ⟨_,B,_,_,ex⟩ := InternalRecordTests.unpair I eq
  refine ⟨L,N,D,B,K,Z,el,en,ed,rfl,rfl,?_,P,?_,?_⟩
  · change inc T _ = inc S _
    rw [(InternalRecordTests.transfer I).pack,(InternalRecordTests.transfer J).pack,en,ed,ex]
  · apply (InternalRecordTests.initial I _ _ _).mpr
    rw [el,en,ep]
    exact i
  · apply (InternalRecordTests.lowerTest I _ _ _ _ _ _ _).mpr
    rw [el,en,ep,ed,ex]
    exact (InternalRecordTests.lowerTest J _ _ _ _ _ _ _).mp h

variable {D : Data M} {A L J₀ u₀ r w τ : M}

theorem switchSmall (sw : Switch W D c o L J₀ u₀ κ r w τ)
    {U : World (Carrier W D c o)} [Nonempty (Carrier W D c o)]
    (Z : SetTheory.models U.r Core.ZFC) (rel : ∀ x y, U.r x y ↔ W.r x.val y.val)
    (K R : Carrier W D c o) (ek : K.val = κ) (er : R.val = r) :
    ∀ x, U.r x R → inV U x K := by
  obtain ⟨V,_,rv,H,_,δ,B,C,h,i,j,t,l,m,p,y,x,b,d,k,z,a,_,_,_,eq,ez,
    _,_,_,_,_,_,_,_,_,_,_,_,_,real,_⟩ := sw
  have ur : U.r = V.r := funext fun x => funext fun y => propext ((rel x y).trans (rv x y).symm)
  have zv : SetTheory.models V.r Core.ZFC := by rw [← ur]; exact Z
  have sub := (ranks V zv _ _ _ (InternalOneStep.realizedRecord real)).1
  rw [show K = k from Subtype.ext (ek.trans eq.symm),show R = z from Subtype.ext (er.trans ez.symm)]
  unfold inV
  rw [ur]
  exact sub

theorem targetWorld (F : modelsZF W.r) (m : SetTheory.transitiveModel W.r T Core.ZFC) :
    ∃ (V : World T) (_ne : Nonempty T), (∀ x y, V.r x y ↔ W.r x.val y.val) ∧
      ∃ H : {C // Hierarchy V C}, Defined V H ∧ Inclusion V W (inc T) := by
  letI : Nonempty T := ⟨⟨_,m.1.choose_spec⟩⟩
  have Z : SetTheory.models (Absolute.sub W.r T) Core.ZFC := m.2.2
  obtain ⟨V,hv⟩ := D01_09c3.worldOf (r := Absolute.sub W.r T) (fun _ h => Z _ (.inr h))
  have zv : SetTheory.models V.r Core.ZFC := by rw [hv]; exact Z
  obtain ⟨H,dh⟩ := available V zv
  have rel (x y) : V.r x y ↔ W.r x.val y.val := by rw [hv]
  exact ⟨V,inferInstance,rel,H,dh,mkIncl F m.2.1 zv rel⟩

theorem lowerAligned (ass : assumptions W D A)
    {c' : M} (sw : Switch W D c' o L J₀ u₀ κ r w τ)
    (supply : Supplier W D c' o κ r w τ ρ g)
    (oe : Next W.r o e) (st : InternalEvaluation.Stable W.r D.ω c' c o)
    (fin : InternalIteration.Finite W.r D.ω c e)
    (act : Active W.r c o b κ ρ g)
    (common : ∃ l, TypeRecords.Domain W l ∧ W.r κ l ∧
      InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r D.ω c o)
        (InternalIteration.Domain W.r D.ω c b) l) :
    InternalStages.AgreeBelow W.r (InternalIteration.Domain W.r D.ω c o)
      (InternalIteration.Domain W.r D.ω c e) ρ ∧
    ∃ K y, Map W.r D.ω c b e κ K ∧ Map W.r D.ω c b e r y ∧
      AtStage W D c e fun U _ _ =>
        ∃ l m D d k z, D.val = τ ∧ k.val = K ∧ z.val = y ∧
          (Internal.pack U m D d).val = w ∧ Internal.Succ U l m ∧ bareLower U m D d l k z := by
  have F := zf ass
  have ij := (oe o).mpr (.inr rfl)
  have res := InternalStages.stages W.r (zfc ass) D.ω (omega ass) c e (.inl fin.1) fin.2
  have success := res.active _ _ _ _ _ _ ij oe act
  refine ⟨success.agreement,?_⟩
  let S : Set M := InternalIteration.Domain W.r D.ω c' o
  let P : Set M := InternalIteration.Domain W.r D.ω c b
  let T : Set M := InternalIteration.Domain W.r D.ω c e
  have se : (InternalIteration.Domain W.r D.ω c o : Set M) = S :=
    Set.ext fun x => ((st.1 o (.inr rfl)).1 x).symm
  have nodes := InternalStages.indexFacts F fin.2 (.inl fin.1)
  have no := nodes.2.2.1 o ij
  have nb := nodes.2.2.1 b ((oe b).mpr (InternalStages.activeData fin.2 ij act).1)
  have ne := nodes.2.2.2.2 fin.1
  have ms := res.models o no
  have ords := res.ordinals o no
  have pr : Presented W (InternalIteration.Domain W.r D.ω c o) P T D.ω c o b e κ ρ g :=
    success.presentation
  obtain ⟨l,dl,lt,ag⟩ := common
  rw [se] at ms pr ag
  have os : ∀ a, isOrdSet W.r a → a ∈ S := by rw [← se]; exact ords
  obtain ⟨U,nu,rel,Z,E,δ,K,R,m,B,d,n,p,y,z,t,_,ek,er,et,ew,succ,_,crit,sup,graph,
    _,_,_,_,_,low,_,ch⟩ := supply
  letI : Nonempty S := nu
  have J := mkIncl F ms.2.1 Z rel
  have sub := switchSmall sw Z rel K R ek er
  obtain ⟨_,_,_,uni⟩ := InternalEvaluation.uniformFormulas.{u}
  have un := success.realizes.extended.1.functional o ij
  rw [← crit] at sub ch
  obtain ⟨my,mz⟩ := fieldMaps (S := S) (P := P) (T := T) J Z E (InternalStages.Lists.domDef (uni W.r) D.ω c' o)
    os (res.models b nb).2.1 (res.models e ne).2.1 pr un dl lt ag
    ((congrArg Subtype.val crit).trans ek) sup graph sub ch
  rw [er] at mz
  obtain ⟨V,nv,rv,H,dh,I⟩ := targetWorld F (res.models e ne)
  letI : Nonempty T := nv
  obtain ⟨N,M',D',B',K',Z',en,em,ed,ey,ez,ep,test⟩ :=
    lowerToTarget (S := S) (T := T) J I (InternalStages.mapIn my).2 (InternalStages.mapIn mz).2 low
  refine ⟨_,_,my,mz,V,nv,rv,H,dh,N,M',D',B',K',Z',ed.trans et,ey,ez,ep.trans ew,?_,test⟩
  apply (InternalRecordTests.succ I _ _).mpr
  change Internal.Succ W N.val M'.val
  rw [en,em]
  exact (InternalRecordTests.succ J _ _).mp succ

/-- The comparison works for either predecessor, including the duplicate root. -/
theorem lower : Expected.lower.{u} := by
  intro M ne W P A H T L L₁ R Γ ass _ _ _ _ n s c a q G c' o g u₀ κ r J w τ ρ f e C b
    _ _ sw supply _ _ oe _ st fin _ _ _ act common
  exact lowerAligned ass sw supply oe st fin act common

/-- The zero-slot injection already meets the initial-slot requirement at
arity two, and its test uses no old slots. -/
theorem emptySlots (F : modelsZF W.r) :
    initialSlots W (W.num 0) (W.num 2) (W.num 0) ∧
    Internal.labels W (W.num 0) (W.num 0) ∧
    ¬ Internal.Succ W (W.num 0) (W.num 2) := by
  have v : Internal.Vec W (W.num 0) (W.num 0) := vectorVec F (Fin.elim0 : Fin 0 → M)
  refine ⟨⟨⟨numNat F _,numNat F _,v,fun i h => (W.zero i h).elim,
    fun i _ _ h => (W.zero i h).elim⟩,fun i h => (W.zero i h).elim⟩,
    ⟨v,fun i h => (W.zero i h).elim⟩,?_⟩
  intro h
  exact ((h _).mp ((W.succ 1 _).mpr (.inr rfl))).elim (W.zero _)
    (fun eq => Nat.one_ne_zero (W.num_injective eq))

end PC2D1.FND06.InternalEvenComparison
