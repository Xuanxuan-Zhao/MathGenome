import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PrefixAgreement
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FixedDelta
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.TypeRecords

open JointFoundations.FND02
namespace PC2D1.FND06.PrefixAgreement
open Iteration PreExtender ExtenderTruth FixedDelta Core Reflection ExtenderTruth.Codes

universe u
namespace Interface
def History := @PrefixAgreement.History.{u}
def Rounds := @PrefixAgreement.Rounds.{u}
end Interface

variable {M : Type u} [Nonempty M] {W : TypeRecords.World M}
  {S T : Stage.{u}} {p : S.X → M} {q : T.X → M}

abbrev ambient (W : TypeRecords.World M) : Stage.{u} := ⟨M,inferInstance,W.r⟩

private def chart (v : View (ambient W) S p)
    (d : D W.r (fun s : Unit → M => ∃ x, p x = s ())) : D01_09b1.Internal.Chart W.r S where
  code := p
  inj := v.inj
  domain := d
  mem := by
    have e : (fun x y => ∃ a b, p a = x ∧ p b = y ∧ S.r a b) =
        (fun x y => W.r x y ∧ ∃ b, p b = y) := by
      funext x y
      apply propext
      constructor
      · rintro ⟨a,b,rfl,rfl,h⟩
        exact ⟨v.mem.mpr h,b,rfl⟩
      · rintro ⟨h,b,rfl⟩
        obtain ⟨a,m,rfl⟩ := (v.members _ _).mp h
        exact ⟨a,b,rfl,rfl,m⟩
    rw [e]
    exact fun {_} i j => (D.mem W.r i j).and (d.sub (fun _ => .inl j))
  setLike := fun b => ⟨p b,v.members b⟩

open ExtenderTruth.Ambient D01_09b1.Internal

private theorem initialGraph (v : FixedDelta.View (ambient W) S p)
    (w : FixedDelta.View (ambient W) T q) {a : S.X} {b : T.X}
    (h : W.r (p a) (q b)) :
    ∃ c, T.r c b ∧ ∃ e : Below S.r a ≃ Below T.r c,
      (∀ i j, S.r i.val j.val ↔ T.r (e i).val (e j).val) ∧
      Def₂ W.r (fun x y => ∃ i, p i.val = x ∧ q (e i).val = y) := by
  obtain ⟨c,hc,ec⟩ := (w.members _ _).mp h
  have matchCoord (i : Below S.r a) : ∃ j : Below T.r c, q j.val = p i.val := by
    have m := v.mem.mpr i.property
    rw [← ec] at m
    obtain ⟨z,hz,e⟩ := (w.members _ _).mp m
    exact ⟨⟨z,hz⟩,e⟩
  choose f hf using matchCoord
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      exact Subtype.ext (v.inj (by rw [← hf,← hf,e]))
    · intro j
      have m := w.mem.mpr j.property
      rw [ec] at m
      obtain ⟨z,hz,e⟩ := (v.members _ _).mp m
      exact ⟨⟨z,hz⟩,Subtype.ext (w.inj ((hf _).trans e))⟩
  refine ⟨c,hc,Equiv.ofBijective f bij,fun i j => ?_,?_⟩
  · change S.r i.val j.val ↔ T.r (f i).val (f j).val
    rw [← v.mem,← w.mem,hf,hf]
  · intro α i j
    apply ((memC W.r i (p a)).and (eqD W.r i j)).cong
    intro s
    constructor
    · rintro ⟨m,l⟩
      obtain ⟨z,hz,e⟩ := (v.members _ _).mp m
      exact ⟨⟨z,hz⟩,e,(hf _).trans (e.trans l)⟩
    · rintro ⟨t,e,l⟩
      exact ⟨e ▸ v.mem.mpr t.property,e.symm.trans ((hf t).symm.trans l)⟩

theorem earlier {c : Chart W.r S} {d : Chart W.r T}
    (v : FixedDelta.View (ambient W) S c.code) (w : FixedDelta.View (ambient W) T d.code)
    {a : S.X} {b : T.X} (h : W.r (c.code a) (d.code b)) : Earlier c d a b :=
  initialGraph v w h

private theorem initial (v : FixedDelta.View (ambient W) S p)
    (w : FixedDelta.View (ambient W) T q) {a : S.X} {b : T.X}
    (h : W.r (p a) (q b)) : Smaller (S := S) (T := T) a b := by
  obtain ⟨c,hc,e,order,_⟩ := initialGraph v w h
  exact ⟨c,hc,e,order⟩

private theorem parentLe {n k : ℕ} {P : Stage.{u}} (e : Step n k S P T) : k ≤ n := by
  cases e with
  | pad => exact le_rfl
  | use h => exact h

theorem presentation : Expected.presentation.{u} := by
  intro M _ W Z h t p H
  have within (i) (a : t.Act i) (ha : t.At i a) : i ≤ h := ha.choose.le
  refine ⟨⟨H.nice,?_⟩,?_,?_⟩
  · intro i j lt a b ha hb
    exact initial (H.view i (within i a ha)) (H.view j (within j b hb))
      (H.increasing i j lt a b ha hb)
  · intro j b hb lt
    obtain ⟨i,le,l,a,ha,first,m⟩ := H.jump j b hb lt
    exact ⟨i,le,l,a,ha,first,initial (H.view j (within j b hb)) (H.view i (within i a ha)) m⟩
  let C := fun i hi => chart (W := W) (H.view i hi) (H.domain i hi)
  intro i hi
  refine ⟨C i hi,rfl,?_⟩
  suffices StageResult (C i hi) from this.2
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero =>
      exact ⟨H.zfc 0 hi,root (fun φ hφ => Z φ (.inr hφ)) _ H.root
        (fun _ _ => (H.view 0 hi).mem.symm)⟩
    | succ n =>
      have hn : n < h := hi
      have le := parentLe (t.step n hn)
      have hp := le.trans hn.le
      refine nextStage Z (t.step n hn) (C n hn.le) (C _ hp) (C _ hi)
        (ih n (Nat.lt_succ_self _) hn.le) (fun _ => ih _ (Nat.lt_succ_of_le le) hp) ?_ ?_
      · intro pad α i j
        have d : D W.r (fun s : α → M => ∃ a, p (t.parent n) a = s i) :=
          (H.domain _ hp).sub (fun _ => .inl i)
        apply (d.and (eqD W.r i j)).cong
        intro s
        change _ ↔ ∃ a, p (t.parent n) a = s i ∧ p (n+1) ((t.step n hn).map a) = s j
        simp only [H.pads n hn pad]
        exact ⟨fun ⟨⟨a,e⟩,l⟩ => ⟨a,e,e.trans l⟩,fun ⟨a,e,l⟩ => ⟨⟨a,e⟩,e.symm.trans l⟩⟩
      · intro a e
        have ha : t.At n a := ⟨hn,e⟩
        refine ⟨H.nice n a ha,H.names n a ha,?_⟩
        intro α i j
        apply ((memC W.r i (p n a.B.κ)).and (eqD W.r i j)).cong
        intro s
        constructor
        · rintro ⟨m,l⟩
          obtain ⟨x,hx,ex⟩ := ((H.view n hn.le).members _ _).mp m
          let b : a.B.K := ⟨x,by rw [a.supply]; exact hx⟩
          exact ⟨b,ex,((H.real n a ha).coord b).trans (ex.trans l)⟩
        · rintro ⟨b,ex,ey⟩
          have m : (t.M n).r b.val a.B.κ := by rw [← a.supply]; exact b.property
          exact ⟨ex ▸ (H.view n hn.le).mem.mpr m,
            ex.symm.trans (((H.real n a ha).coord b).symm.trans ey)⟩

open FiniteClosure ClassRec
open private minimal calculate identify from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
open private stageSubset from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut
open private Hartogs.inverse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C03_01

private theorem zf {r : M → M → Prop} (Z : SetTheory.models r Core.ZFC) :
    modelsZF r := fun φ h => Z φ (.inr h)

private theorem extensional {r : M → M → Prop} (Z : SetTheory.models r Core.ZFC) :
    ∀ x y, (∀ z, r z x ↔ r z y) → x = y :=
  (extensionalitySemantics _).mp (Z _ (.inr (.inl (.inl (by simp)))))

private theorem listed (Z : SetTheory.models S.r Core.ZFC) {k a : S.X}
    (ok : isOrdSet S.r k) (no : ¬ Local.LongInjection S a k) :
    ∃ d f, S.r d k ∧ Local.ListsSet S a d f := by
  have H := zf Z
  obtain ⟨d,⟨⟨od,⟨f,g,r,j⟩,_⟩,_⟩,_⟩ := cardinalExists _ H (Z _ (.inl rfl)) a
  obtain ⟨b,hb,e⟩ := Hartogs.inverse H r j
  have rg : isRange S.r b a := by
    intro x
    exact (g.1.1 x).trans (exists_congr fun i => (e i x).symm)
  refine ⟨d,b,?_,hb,rg⟩
  by_contra bad
  have sub : setIncl S.r k d := by
    rcases (ordinalComparison _ H k d ok od).1 with h|h|h
    · exact od.1 _ h
    · subst d; exact fun _ => id
    · exact (bad h).elim
  exact no (injectionTrans H (inclusionInjection H sub)
    (sizeInjections H (show sameSize S.r a d from ⟨f,g,r,j⟩)).2)

-- Use internal Foundation on the set of bad indices. The supplier may
-- be externally ill-founded, so induction on its membership relation is unavailable.
private theorem table (Z : SetTheory.models S.r Core.ZFC) {k : S.X}
    (ia : Inaccessible S k) (C : Coding S.r k) (cg : C.coded) :
    ∃ f, graphOn S.r f k ∧ ∀ i A, graphValue S.r f i A →
      Core.transSet S.r A ∧ (∃ d g, S.r d k ∧ Local.ListsSet S A d g) ∧
      ∀ j B, S.r j i → graphValue S.r f j B → ∀ x, setIncl S.r x B → S.r x A := by
  have H := zf Z
  have ok := (ordinalRealize S.r (fun _ => k) ()).2.1.mp ia.1
  obtain ⟨r,q,h⟩ := cumulativeHierarchy.{u}
  have L := h S.r H Fin.elim0
  obtain ⟨f,hf,v⟩ := (exactGraph _ H q Fin.elim0 k
    (fun i hi => L.2.2.1 _ (ordMember ok hi))).exists
  have down (i A) (e : graphValue S.r f i A) (j B) (lt : S.r j i)
      (d : graphValue S.r f j B) (x) (sub : setIncl S.r x B) : S.r x A :=
    stageSubset H L ((v _ _).mp d).2 ((v _ _).mp e).2 lt x sub
  have hier : Local.Hierarchy S k f := by
    refine ⟨hf,fun i A e x => ⟨?_,?_⟩⟩
    · intro hx
      obtain ⟨j,hj,_⟩ := L.1.1 x
      have lt := ((L.2.2.2.1 _ _ ((v _ _).mp e).2).2.2.2.2.2 x j hj).mp hx
      obtain ⟨B,d⟩ := (hf.1.1 j).mp (ok.1 _ ((v _ _).mp e).1 _ lt)
      refine ⟨j,B,lt,d,fun y hy => ?_⟩
      obtain ⟨z,hz,_⟩ := L.1.1 y
      exact ((L.2.2.2.1 _ _ ((v _ _).mp d).2).2.2.2.2.2 y z hz).mpr
        (((L.1.2 _ _ hj).2.1 z).mpr ⟨y,hy,z,hz,.inr rfl⟩)
    · rintro ⟨j,B,lt,d,sub⟩
      exact down _ _ e _ _ lt d x sub
  have op := Local.opsOf (S := S) (extensional Z) (localOfZFC Z k)
  have pack := Local.packing op C cg
  let bad := fun i => ∃ A, graphValue S.r f i A ∧
    ¬ ∃ d g, S.r d k ∧ Local.ListsSet S A d g
  have db : D S.r (fun s : Unit → S.X => bad (s ())) := by
    unfold bad
    repeat' first | apply Local.listsSetD | apply memC | apply graphC | apply D.and | apply D.neg | apply D.ex
  have good : ¬ ∃ i, S.r i k ∧ bad i := by
    intro ex
    obtain ⟨i,hi,⟨A,e,no⟩,mn⟩ := minimal H k bad db ex
    apply no
    apply listed Z ok
    apply Local.noInjection op ia
    apply Local.levelIndex op pack ia hier i hi A e
    intro j lt B d
    by_contra fail
    exact mn _ lt (ok.1 _ hi _ lt) ⟨B,d,fail⟩
  refine ⟨f,hf,fun i A e => ⟨(L.2.2.2.1 _ _ ((v _ _).mp e).2).1,?_,down i A e⟩⟩
  by_contra fail
  exact good ⟨i,((v _ _).mp e).1,A,e,fail⟩


section
variable {P : Stage.{u}} (A : Active S P T) (I : Fn A.B) (hi : ∀ i, value I i = ground i)
  {m : P.X → M} (H : RealStep (V := ambient W) A p m q)
  (Z : SetTheory.models W.r Core.ZFC) (zs : SetTheory.models S.r Core.ZFC)
  (zt : SetTheory.models T.r Core.ZFC)
-- Transfer the membership relation on enumeration indices. Internal.calculate
-- allows repeated entries, and Internal.identify recovers their root coordinates.
include hi H Z zs zt in
private theorem commonEnumeration (nice : A.Nice) (a : A.B.Lg) {g B : S.X}
    (tr : Core.transSet S.r B) (ls : Local.ListsSet S B a.val g) :
    ∃ f, graphOn T.r f (seed A I a) ∧ ∀ i : A.B.Lg, S.r i.val a.val →
      ∀ x, graphValue S.r g i.val x → ∃ y, graphValue T.r f (seed A I i) y ∧ q y = p x := by
  let R := fun i j => ∃ x y, graphValue S.r g i x ∧ graphValue S.r g j y ∧ S.r x y
  obtain ⟨r,hr⟩ := D01_09c1.relationSet (zf zs) a.val (R := R) (by
    intro α i j
    unfold R
    repeat' first | apply graphC | apply D.mem | apply D.ex | apply D.and)
  obtain ⟨U,du,u⟩ := transferRelation A I hi nice zs a r
  obtain ⟨e,he⟩ := D01_09c1.relationSet (zf zt) (seed A I a) du
  have sf := seedFacts A I hi
  have idx (t : Below T.r (seed A I a)) :
      ∃ i : A.B.Lg, S.r i.val a.val ∧ t.val = seed A I i :=
    (sf.2.1 a _).mp t.property
  choose i li ei using idx
  choose n hn using fun t => (ls.1.1.1 _).mp (li t)
  have ort (j : A.B.Lg) (hj : S.r j.val a.val) :
      ∃ t, i t = j := by
    let t : Below T.r (seed A I a) := ⟨seed A I j,(sf.2.1 _ _).mpr ⟨j,hj,rfl⟩⟩
    exact ⟨t,sf.1 (ei t).symm⟩
  have range (x) : S.r x B ↔ ∃ t, n t = x := by
    rw [ls.2]
    constructor
    · rintro ⟨j,hj⟩
      have l := (ls.1.1.1 _).mpr ⟨_,hj⟩
      have lt := SeedOrdinal.transitive nice.1.1 _ (show S.r a.val A.B.support by
        rw [← A.supply]; exact a.property) j l
      obtain ⟨t,et⟩ := ort ⟨j,by rw [A.supply]; exact lt⟩ l
      exact ⟨t,(ls.1.1.2 _ (li t)).unique (hn t) (by rw [et];exact hj)⟩
    · rintro ⟨t,rfl⟩
      exact ⟨_,hn t⟩
  have ev : CopyCut.Evaluation T.r (seed A I a) e S.r B n := by
    refine ⟨?_,range,fun t y hy => (range y).mp (tr _ ((range _).mpr ⟨t,rfl⟩) y hy)⟩
    intro t w
    rw [he _ _ t.property w.property,u,ei,ei]
    constructor
    · rintro ⟨b,c,hb,hc,v,l,k⟩
      obtain rfl := sf.1 l
      obtain rfl := sf.1 k
      obtain ⟨x,y,hx,hy,mxy⟩ := (hr _ _ hb hc).mp v
      rwa [← (ls.1.1.2 _ hb).unique (hn t) hx,← (ls.1.1.2 _ hc).unique (hn w) hy] at mxy
    · intro mxy
      exact ⟨_,_,li t,li w,(hr _ _ (li t) (li w)).mpr ⟨_,_,hn t,hn w,mxy⟩,rfl,rfl⟩
  have L : CopyCut.Collapses T.r S.r W.r q p :=
    ⟨extensional Z,H.target.members,H.supplier.members⟩
  have idc (t) : q t.val = p (i t).val := by rw [ei]; exact H.seeds I hi _
  have d : Def₂ W.r (fun x y => ∃ t, q t.val = x ∧ p (n t) = y) := by
    intro α j k
    apply ((memC W.r j (q (seed A I a))).and (graphC W.r (p g) j k)).cong
    intro s
    constructor
    · rintro ⟨l,v⟩
      obtain ⟨z,hz,ez⟩ := (H.target.members _ _).mp l
      let t : Below T.r (seed A I a) := ⟨z,hz⟩
      obtain ⟨b,c,eb,ec,hbc⟩ := H.supplier.pull v
      have eq := H.supplier.inj (eb.trans (ez.symm.trans (idc t)))
      subst b
      exact ⟨t,ez,(congrArg p ((ls.1.1.2 _ (li t)).unique (hn t) hbc)).trans ec⟩
    · rintro ⟨t,et,en⟩
      rw [← et,← en]
      exact ⟨H.target.mem.mpr t.property,by rw [idc]; exact H.supplier.graph (hn t)⟩
  obtain ⟨f,hf⟩ := calculate (zf Z) L H.target.inj ev d (zf zt)
  refine ⟨f,hf.1,fun j hj x hx => ?_⟩
  obtain ⟨t,et⟩ := ort j hj
  obtain ⟨y,hy⟩ := (hf.1.1.1 _).mp t.property
  have ex := (ls.1.1.2 _ (li t)).unique (hn t) (show graphValue S.r g (i t).val x by rwa [et])
  exact ⟨y,by rwa [ei,et] at hy, (identify (zf Z) L H.target.inj ev d hf t y hy).symm.trans (congrArg p ex)⟩


open private supplierColumn columns seedTest extractColumn from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure

-- Exact strength supplies each bounded trace. In the other direction a
-- membership test against identity seeds reads a column of the extender.
include hi zs zt in
private theorem traces (nice : A.Nice) (a : A.B.Lg) (R : A.B.Lg → Prop) :
    (∃ x, ∀ i : A.B.Lg, S.r i.val a.val → (S.r i.val x ↔ R i)) ↔
    (∃ y, ∀ i : A.B.Lg, S.r i.val a.val → (T.r (seed A I i) y ↔ R i)) := by
  have test (f : Fn A.B) (b i : A.B.Lg) :
      T.r (seed A I i) (A.repr (name A.F A.rank (f,b))) ↔
      atom A.F A.B.s (I,i) (f,b) :=
    (A.iso (Core.mem (0 : Fin 2) 1) ![name A.F A.rank (I,i),name A.F A.rank (f,b)]).symm.trans
      (member A.fragment A.F A.rank _ _)
  have sameR (x y) : A.B.r x y ↔ S.r x y := by rw [A.supply]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨u,hu⟩ := Factor.Tree.subset (zf zs) a.val (fun z => S.r z x) (memC _ () x)
    have ha : S.r a.val A.B.support := by rw [← A.supply]; exact a.property
    have pr : Present A.E.toShort u := by
      by_contra no
      apply nice.2.2 _ ha
      refine ⟨u,?_,no⟩
      change ∀ z, A.B.r z u → A.B.r z a.val
      exact fun z h => (sameR _ _).mpr ((hu z).mp ((sameR _ _).mp h)).1
    by_cases ex : ∃ i : A.B.Lg, A.B.r i.val u
    · obtain ⟨X,b,col⟩ := supplierColumn A u pr ex
      obtain ⟨f,hf⟩ := columns A.fragment X
      refine ⟨A.repr (name A.F A.rank (f,b)),fun i h => ?_⟩
      rw [test,seedTest A.F I f hi X hf,← col,sameR,hu,and_iff_right h,hx i h]
    · obtain ⟨y,hy⟩ := (emptySetSemantics T.r).mp (zt _ (.inr (.inl (.inl (by simp)))))
      refine ⟨y,fun i h => iff_of_false (hy _) (fun r => ex ⟨i,?_⟩)⟩
      rw [sameR]
      exact (hu _).mpr ⟨h,(hx i h).mpr r⟩
  · rintro ⟨y,hy⟩
    obtain ⟨⟨_,⟨f,b⟩,rfl⟩,rfl⟩ := A.repr.surjective y
    obtain ⟨D,X,hx,_⟩ := mapsAll A.fragment A.F (Core.mem (0 : Fin 2) 1) ![I,f]
    have col (i j : A.B.K) : A.B.s (ground i) (value f j) ↔ A.B.small.pair i j ∈ X.val := by
      rw [← hi]
      exact hx ![i,j]
    obtain ⟨x,_,h⟩ := extractColumn A (localOfZFC zs _) X b
    exact ⟨x,fun i l => (h i).trans (((test f b i).trans
      (seedTest A.F I f hi X col i b)).symm.trans (hy i l))⟩

private theorem byIndices (Z : SetTheory.models W.r Core.ZFC)
    (v : FixedDelta.View (ambient W) S p) (zs : SetTheory.models S.r Core.ZFC)
    {a g : S.X} (hg : graphOn S.r g a) {x : M}
    (cov : ∀ z, W.r z x → ∃ i y, graphValue S.r g i y ∧ p y = z) :
    (∃ y, p y = x) ↔
    ∃ d, ∀ i y, graphValue S.r g i y → (S.r i d ↔ W.r (p y) x) := by
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨d,e⟩ := Factor.Tree.subset (zf zs) a (fun i => ∃ y, graphValue S.r g i y ∧ S.r y w)
      (by apply D.ex; apply D.and; apply graphC; apply memC)
    refine ⟨d,fun i y h => ?_⟩
    have hi := (hg.1.1 _).mpr ⟨_,h⟩
    rw [e,and_iff_right hi]
    exact ⟨fun ⟨z,hz,l⟩ => v.mem.mpr ((hg.1.2 _ hi).unique hz h ▸ l),
      fun l => ⟨_,h,v.mem.mp l⟩⟩
  · rintro ⟨d,e⟩
    obtain ⟨u,hu⟩ := Local.rangeBound (Local.opsOf (S := S) (extensional zs) (localOfZFC zs a)) g
    obtain ⟨w,hw⟩ := Factor.Tree.subset (zf zs) u (fun y => ∃ i, S.r i d ∧ graphValue S.r g i y)
      (by apply D.ex; apply D.and; apply memC; apply graphC)
    refine ⟨w,extensional Z _ _ (fun z => ?_)⟩
    refine (v.members _ _).trans ?_
    constructor
    · rintro ⟨y,m,rfl⟩
      obtain ⟨_,i,l,h⟩ := (hw _).mp m
      exact (e _ _ h).mp l
    · intro h
      obtain ⟨i,y,r,rfl⟩ := cov z h
      exact ⟨y,(hw _).mpr ⟨hu _ _ r,i,(e _ _ r).mpr h,r⟩,rfl⟩


-- A subset of an enumerated level is determined by its trace on indices.
include H Z zs zt in
private theorem subsets (nice : A.Nice) {B : S.X} (tr : Core.transSet S.r B)
    (small : ∃ d g, S.r d A.B.support ∧ Local.ListsSet S B d g)
    {x} (sub : setIncl W.r x (p B)) : (∃ y, p y = x) ↔ ∃ z, q z = x := by
  obtain ⟨I,hi⟩ := SeedOrdinal.identityFn A.fragment
  obtain ⟨d,g,hd,ls⟩ := small
  let a : A.B.Lg := ⟨d,by rw [A.supply]; exact hd⟩
  obtain ⟨f,hf,matching⟩ := commonEnumeration A I hi H Z zs zt nice a tr ls
  have lift (j) (hj : S.r j d) : ∃ i : A.B.Lg, i.val = j :=
    ⟨⟨j,by rw [A.supply]; exact SeedOrdinal.transitive nice.1.1 _ hd _ hj⟩,rfl⟩
  have cov (z) (hz : W.r z x) : ∃ i y, graphValue S.r g i y ∧ p y = z := by
    obtain ⟨y,l,rfl⟩ := (H.supplier.members _ _).mp (sub z hz)
    obtain ⟨i,m⟩ := (ls.2 _).mp l
    exact ⟨i,y,m,rfl⟩
  have cov' (z) (hz : W.r z x) : ∃ i y, graphValue T.r f i y ∧ q y = z := by
    obtain ⟨j,y,v,rfl⟩ := cov z hz
    have l := (ls.1.1.1 _).mpr ⟨_,v⟩
    obtain ⟨i,rfl⟩ := lift j l
    exact ⟨_,matching i l y v⟩
  let R := fun i : A.B.Lg => ∃ y, graphValue S.r g i.val y ∧ W.r (p y) x
  have checkS (i : A.B.Lg) (y) (e : graphValue S.r g i.val y) : R i ↔ W.r (p y) x := by
    exact ⟨fun ⟨z,hz,l⟩ => (ls.1.1.2 _ ((ls.1.1.1 _).mpr ⟨_,e⟩)).unique hz e ▸ l,
      fun h => ⟨_,e,h⟩⟩
  have checkT (i : A.B.Lg) (l : S.r i.val a.val) (y) (e : graphValue T.r f (seed A I i) y) :
      R i ↔ W.r (q y) x := by
    obtain ⟨w,h⟩ := (ls.1.1.1 _).mp l
    obtain ⟨u,v,m⟩ := matching i l w h
    rw [(hf.1.2 _ ((hf.1.1 _).mpr ⟨_,e⟩)).unique e v,m]
    exact checkS i w h
  rw [byIndices Z H.supplier zs ls.1 cov,byIndices Z H.target zt hf cov']
  refine Iff.trans ?_ ((traces A I hi zs zt nice a R).trans ?_)
  · apply exists_congr
    intro u
    constructor
    · intro h i l
      obtain ⟨y,e⟩ := (ls.1.1.1 _).mp l
      exact (h _ _ e).trans (checkS i y e).symm
    · intro h j y e
      have l := (ls.1.1.1 _).mpr ⟨_,e⟩
      obtain ⟨i,rfl⟩ := lift j l
      exact (h i l).trans (checkS i y e)
  · apply exists_congr
    intro u
    constructor
    · intro h j y e
      obtain ⟨i,l,rfl⟩ := ((seedFacts A I hi).2.1 a j).mp ((hf.1.1 _).mpr ⟨_,e⟩)
      exact (h i l).trans (checkT i l y e)
    · intro h i l
      obtain ⟨y,e⟩ := (hf.1.1 _).mp (((seedFacts A I hi).2.1 a _).mpr ⟨i,l,rfl⟩)
      exact (h _ _ e).trans (checkT i l y e).symm


-- On the transitive set witnessing inV, take a minimal counterexample to
-- containment in the supplier level at the assigned rank. Each member then
-- lies in both views by subset transfer at its own, strictly smaller rank.
include H Z zs zt in
theorem activeAgreement (nice : A.Nice)
    (ds : D W.r (fun s : Unit → M => ∃ y, p y = s ()))
    (dt : D W.r (fun s : Unit → M => ∃ y, q y = s ()))
    (x : M) (hx : TypeRecords.inV W x (p A.B.support)) :
    (∃ y, p y = x) ↔ ∃ y, q y = x := by
  obtain ⟨_,a,f,xa,hf,tr,rk,b,xb,bk⟩ := hx
  have code : ∃ C : Coding S.r A.B.support, C.coded := by
    rw [← A.supply]
    exact ⟨A.B.large,A.B.ambientCode⟩
  obtain ⟨C,cg⟩ := code
  obtain ⟨F,hF,levels⟩ := table zs nice.1 C cg
  let present := fun y => (∃ u, p u = y) ∨ ∃ u, q u = y
  have dp {α : Type} (j : α) : D W.r (fun s => present (s j)) :=
    orD (ds.sub (fun _ => .inl j)) (dt.sub (fun _ => .inl j))
  have closed (y) (hy : present y) (z) (hz : W.r z y) : present z := by
    rcases hy with ⟨u,rfl⟩|⟨u,rfl⟩
    · obtain ⟨w,_,e⟩ := (H.supplier.members _ _).mp hz
      exact .inl ⟨w,e⟩
    · obtain ⟨w,_,e⟩ := (H.target.members _ _).mp hz
      exact .inr ⟨w,e⟩
  let bad := fun y => present y ∧ ∃ i B, graphValue W.r f y i ∧
    graphValue W.r (p F) i B ∧ ¬ setIncl W.r y B
  have db : D W.r (fun s : Unit → M => bad (s ())) := by
    unfold bad setIncl
    repeat' first | apply dp | apply graphC | apply D.mem | apply D.neg | apply D.imp | apply D.all |
      apply D.and | apply D.ex
  have good : ¬ ∃ y, W.r y a ∧ bad y := by
    intro ex
    obtain ⟨y,ya,⟨hy,i,B,yi,vB,no⟩,mn⟩ := minimal (zf Z) a bad db ex
    obtain ⟨l,L,rfl,rfl,e⟩ := H.supplier.pull vB
    have lk := (hF.1.1 _).mpr ⟨_,e⟩
    apply no
    intro z zy
    have za := tr _ ya _ zy
    obtain ⟨j,zj⟩ := (hf.1.1 _).mp za
    have jl := ((rk y _ yi).2 j).mpr ⟨z,j,zy,zj,.inr rfl⟩
    obtain ⟨s,sl,rfl⟩ := (H.supplier.members _ _).mp jl
    have sk := SeedOrdinal.transitive nice.1.1 _ lk _ sl
    obtain ⟨B,v⟩ := (hF.1.1 _).mp sk
    have hz := closed y hy z zy
    have sub : setIncl W.r z (p B) := by
      by_contra fail
      exact mn _ zy za ⟨hz,_,_,zj,H.supplier.graph v,fail⟩
    obtain ⟨t,small,_⟩ := levels _ _ v
    obtain ⟨w,rfl⟩ : ∃ w, p w = z :=
      hz.elim id (subsets A H Z zs zt nice t small sub).mpr
    apply H.supplier.mem.mpr
    exact (levels _ _ e).2.2 s B sl v w fun u hu =>
      H.supplier.mem.mp (sub _ (H.supplier.mem.mpr hu))
  obtain ⟨i,ik,rfl⟩ := (H.supplier.members _ _).mp bk
  obtain ⟨B,v⟩ := (hF.1.1 _).mp ik
  by_cases h : present x
  · have sub : setIncl W.r x (p B) := by
      by_contra no
      exact good ⟨x,xa,h,_,_,xb,H.supplier.graph v,no⟩
    exact subsets A H Z zs zt nice (levels _ _ v).1 (levels _ _ v).2.1 sub
  · exact iff_of_false (fun l => h (.inl l)) (fun l => h (.inr l))
end


private theorem padFacts {n k : ℕ} {P : Stage.{u}} (e : Step n k S P T)
    (h : e.data = none) : k = n ∧ Function.Surjective e.map := by
  cases e with
  | pad => exact ⟨rfl,fun x => ⟨x,rfl⟩⟩
  | use => cases h

-- Chronological induction needs only adjacent agreement. In particular
-- the parent need not be the supplier, nor an ancestor of the earlier vertex.
theorem overlap : Expected.overlap.{u} := by
  intro M _ W Z h t p H j c hc k jk kh x hx
  have oneStep (n) (hn : n < h) (jn : j ≤ n) :
      (∃ y, p n y = x) ↔ ∃ z, p (n+1) z = x := by
    cases e : (t.step n hn).data with
    | none =>
      obtain ⟨eq,onto⟩ := padFacts _ e
      have same : (∃ y, p (t.parent n) y = x) ↔ ∃ z, p (n+1) z = x := by
        constructor
        · rintro ⟨y,l⟩
          exact ⟨_,(H.pads n hn e y).trans l⟩
        · rintro ⟨z,l⟩
          obtain ⟨y,rfl⟩ := onto z
          exact ⟨y,(H.pads n hn e y).symm.trans l⟩
      rwa [eq] at same
    | some d =>
      have hd : t.At n d := ⟨hn,e⟩
      refine activeAgreement d (H.real n d hd) Z (H.zfc n hn.le) (H.zfc _ hn)
        (H.nice n d hd) (H.domain _ hn.le) (H.domain _ hn) x ?_
      rcases jn.eq_or_lt with rfl|lt
      · have eq : c = d := Option.some.inj (hc.choose_spec.symm.trans e)
        rwa [← eq]
      have o : IsOrdinal W.r (p n d.B.support) :=
        (ordinalRealize W.r (fun _ => p n d.B.support) ()).2.1.mpr
          ((H.view n hn.le).ord (zf Z)
            ((ordinalRealize (t.M n).r (fun _ => d.B.support) ()).2.1.mp (H.nice n d hd).1.1))
      obtain ⟨_,a,f,u,v,w,r,b,z,l⟩ := hx
      exact ⟨o,a,f,u,v,w,r,b,z,SeedOrdinal.transitive o _ (H.increasing j n lt c d hc hd) _ l⟩
  suffices ∀ n, j ≤ n → n ≤ h → ((∃ y, p j y = x) ↔ ∃ z, p n z = x) from this k jk.le kh
  intro n jn
  induction n, jn using Nat.le_induction with
  | base => exact fun _ => Iff.rfl
  | succ n jn ih =>
    intro nh
    exact (ih (Nat.le_of_succ_le nh)).trans (oneStep n nh jn)

end PC2D1.FND06.PrefixAgreement

