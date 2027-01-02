import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EvenLists
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.EvenBase

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.EvenLists
open TypeRecords LiftData ResponseTree D01_09e1 PreExtender OddRound FixedDelta Iteration ExtenderTruth EvenRound
open EvenBase ExtenderTruth.Codes
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
universe u
set_option maxHeartbeats 1200000
variable {M : Type u} [Nonempty M] {W : World M} {S P Y : Iteration.Stage.{u}}
  {s : S.X → M} {p : P.X → M} {y : Y.X → M} {o : M}

def Holds (W : World M) (o : M) (S : Iteration.Stage.{u}) (s : S.X → M) (a : S.X) :=
  s a = o ∧ ∀ t, graphOn W.r t o →
    (∀ i z, graphValue W.r t i z → ∃ x, s x = z) →
    ∃ g, graphOn S.r g a ∧ ∀ i z, graphValue S.r g i z → graphValue W.r t (s i) (s z)

theorem root (v : View (base W) S s) (j : M → S.X) (h : ∀ x, s (j x) = x) :
    Holds W o S s (j o) := by
  refine ⟨h _, fun t ht _ => ⟨j t,?_,?_⟩⟩
  · exact (diagram v vid).rev.graph (h t) (h o) ht
  · intro i z hz
    rw [← h t]
    exact (vg v).mpr hz

theorem uniqueO {r : M → M → Prop} (F : modelsZF r) {a b}
    (h : Omega.leastInductive r a) (k : Omega.leastInductive r b) : a = b :=
  extSet F fun i => ⟨h.2 _ k.1 i,k.2 _ h.1 i⟩

theorem omegaImage (el : SetTheory.elementary W.r S.r j) (h : Omega.leastInductive W.r o) :
    Omega.leastInductive S.r (j o) :=
  (UP.omegaReal _).mp ((ChangeBase.elementaryFinite el (Core.omegaSet ()) (fun _ => o)).mp
    ((UP.omegaReal _).mpr h))

theorem zfcImage {j : M → S.X} (Z : SetTheory.models W.r Core.ZFC)
    (el : SetTheory.elementary W.r S.r j) : SetTheory.models S.r Core.ZFC := by
  intro σ h
  have q := ChangeBase.elementaryFinite el σ default
  rw [Subsingleton.elim (j ∘ default : Empty → S.X) default] at q
  exact q.mp (Z σ h)

variable {e : Active S P Y}

theorem mapGraph (e : Active S P Y) {g a} (h : graphOn P.r g a) :
    graphOn Y.r (e.map g) (e.map a) := by
  have q := FiniteClosure.activeElementary e (Core.functionGraph (0 : Fin 2) 1) ![g,a]
  exact (graphFormulas Y.r (e.map ∘ ![g,a]) 0 1 1).2.2.1.mp
    (q.mp ((graphFormulas P.r ![g,a] 0 1 1).2.2.1.mpr h))

theorem seedFacts (r : RealStep (V := base W) e s p y) :
    (∀ i : e.B.K, y (e.map (ground i)) = p (ground i)) ∧
    ∀ z, ∃ (a : P.X) (b : S.X), S.r b e.B.support ∧
      graphOn W.r (y (e.map a)) (y (e.map e.B.cut)) ∧
      graphValue W.r (y (e.map a)) (s b) (y z) := by
  obtain ⟨c,j,hc,hj,_,_⟩ := (laws e.fragment e.F e.rank).embedding
  obtain ⟨I,H⟩ := SeedOrdinal.seeds e.fragment e.F e.rank c j hc hj
  have eq (x) : e.map x = e.repr (j x) := by
    unfold Active.map
    rw [hj x ⟨e.B.κ,e.B.lt⟩]
    apply congrArg e.repr
    rw [same e.fragment,eqIff e.fragment]
    exact (bigTrue e.F).mono fun w _ => (e.constant x _).trans (hc x _).symm
  constructor
  · intro i
    rw [eq,H.fixed,r.seeds I H.identity,r.coord]
    rfl
  · intro z
    obtain ⟨w,rfl⟩ := e.repr.surjective z
    obtain ⟨f,b,h⟩ := H.generated w
    refine ⟨f.val,b.val,by rw [← e.supply]; exact b.property,?_,?_⟩
    · apply (diagram r.target vid).graph (f := e.map f.val) (x := e.map e.B.cut) rfl rfl
      exact mapGraph e (by rw [← e.parent]; exact f.property)
    rw [eq,← r.seeds I H.identity b,vg r.target]
    let : Nonempty (Ult e.F e.rank) := ⟨w⟩
    have q := e.iso (Core.eval (0 : Fin 3) 1 2) ![j f.val,name e.F e.rank (I,b),w]
    simp only [Core.truth,evalReal] at q
    exact q.mp h

theorem representatives (Z : SetTheory.models W.r Core.ZFC)
    (r : RealStep (V := base W) e s p y)
    (df : Def₂ W.r (fun x z => ∃ a, p a = x ∧ y (e.map a) = z))
    {t} (ht : graphOn W.r t o) (ran : ∀ i z, graphValue W.r t i z → ∃ x, y x = z) :
    ∃ B F, graphOn W.r B o ∧ graphOn W.r F o ∧
      (∀ i b, graphValue W.r B i b → W.r b (s e.B.support)) ∧
      ∀ i a, graphValue W.r F i a →
        ∃ x b z, p x = a ∧ graphValue W.r B i b ∧ graphValue W.r t i z ∧
          graphOn W.r (y (e.map x)) (y (e.map e.B.cut)) ∧ graphValue W.r (y (e.map x)) b z := by
  have G : modelsZF W.r := fun _ h => Z _ (.inr h)
  have ac := Z _ (.inl rfl)
  let R := fun i b => W.r b (s e.B.support) ∧ ∃ a c z, (∃ x, p x = a ∧ y (e.map x) = c) ∧
    graphValue W.r t i z ∧ graphOn W.r c (y (e.map e.B.cut)) ∧ graphValue W.r c b z
  have dr : Def₂ W.r R := by
    intro α i b
    unfold R
    repeat' first | apply df | apply fnD | apply memC | apply graphC | apply graphD | apply D.and | apply D.ex
  have tot (i) (hi : W.r i o) : ∃ b, R i b := by
    obtain ⟨z,hz⟩ := (ht.1.1 i).mp hi
    obtain ⟨u,rfl⟩ := ran i z hz
    obtain ⟨a,b,hb,h⟩ := (seedFacts r).2 u
    exact ⟨_,(vm r.supplier).mpr hb,_,_,_,⟨a,rfl,rfl⟩,hz,h⟩
  obtain ⟨B,hB,bv⟩ := Factor.Tree.select G ac o R dr tot
  let L := fun i a => ∃ b c z, (∃ x, p x = a ∧ y (e.map x) = c) ∧ graphValue W.r B i b ∧
    graphValue W.r t i z ∧ graphOn W.r c (y (e.map e.B.cut)) ∧ graphValue W.r c b z
  have dl : Def₂ W.r L := by
    intro α i a
    unfold L
    repeat' first | apply df | apply fnD | apply graphC | apply graphD | apply D.and | apply D.ex
  have lt (i) (hi : W.r i o) : ∃ a, L i a := by
    obtain ⟨b,hb⟩ := (hB.1.1 i).mp hi
    obtain ⟨_,a,c,z,h,hz,hv⟩ := bv i b hb
    exact ⟨a,b,c,z,h,hb,hz,hv⟩
  obtain ⟨F,hF,fv⟩ := Factor.Tree.select G ac o L dl lt
  refine ⟨B,F,hB,hF,fun i b h => (bv i b h).1,?_⟩
  intro i a h
  obtain ⟨b,c,z,⟨x,rfl,rfl⟩,hb,hz,hv⟩ := fv i a h
  exact ⟨x,b,z,rfl,hb,hz,hv⟩

theorem seedGraph (r : RealStep (V := base W) e s p y) (nice : e.Nice)
    (Z : SetTheory.models S.r Core.ZFC) (G : modelsZF Y.r)
    {a : S.X} (ha : Omega.leastInductive S.r a) (hs : Holds W o S s a)
    {d : Y.X} (hd : y d = o) {B} (hB : graphOn W.r B o)
    (small : ∀ i b, graphValue W.r B i b → W.r b (s e.B.support)) :
    ∃ g l, ∀ i, Y.r i d →
      (∃ j, Y.r j l ∧ graphValue Y.r g i j) ∧
      ∀ j, Y.r j l → graphValue Y.r g i j → graphValue W.r B (y i) (y j) := by
  have H : modelsZF S.r := fun _ h => Z _ (.inr h)
  obtain ⟨f,hf,vf⟩ := hs.2 B hB (by
    intro i z h
    obtain ⟨x,_,ex⟩ := (r.supplier.members _ _).mp (small i z h)
    exact ⟨x,ex⟩)
  obtain ⟨w,hw,hw'⟩ := nice.1.2.1
  have ar : S.r a e.B.support := uniqueO H hw ha ▸ hw'
  obtain ⟨b,hb,bound⟩ := nice.1.2.2.1 a ar f hf
    (fun i z _ h => (vm r.supplier).mp (small _ _ (vf i z h)))
  have ord := (ordinalRealize S.r (fun _ => e.B.support) ()).2.1.mp nice.1.1
  have common : ∃ k, S.r k e.B.support ∧ setIncl S.r a k ∧ setIncl S.r b k := by
    rcases ord.2.2.2.1 _ ar _ hb with h|h|h
    · subst b; exact ⟨a,ar,fun _ => id,fun _ => id⟩
    · exact ⟨b,hb,fun i u => (ordMember ord hb).1 _ h _ u,fun _ => id⟩
    · exact ⟨a,ar,fun _ => id,fun i u => (ordMember ord ar).1 _ h _ u⟩
  obtain ⟨k,hk,ak,bk⟩ := common
  obtain ⟨U,ur⟩ := D01_09c3.worldOf H
  obtain ⟨V,vr⟩ := D01_09c3.worldOf G
  obtain ⟨l,br⟩ := indexBridge r U V ur vr (ur.symm ▸ Z) (vr.symm ▸ G) nice k (ur.symm ▸ hk)
  have lift := br.lift
  rw [ur,vr] at lift
  obtain ⟨g,hg⟩ := lift (graphValue S.r f) (fun i j => graphC _ _ i j)
  refine ⟨g,l,?_⟩
  intro i hi
  have m : W.r (y i) (s a) := by rw [hs.1,← hd]; exact (vm r.target).mpr hi
  obtain ⟨x,hx,ex⟩ := (r.supplier.members _ _).mp m
  constructor
  · obtain ⟨z,hz⟩ := (hf.1.1 x).mp hx
    have zk := bk _ (bound x z hx hz)
    have zl : W.r (s z) (y l) := br.eq ▸ (vm r.supplier).mpr zk
    obtain ⟨j,hj,ej⟩ := (r.target.members _ _).mp zl
    exact ⟨j,hj,(hg x z i j (ak _ hx) zk ex ej.symm).mpr hz⟩
  · intro j hj h
    have jl : W.r (y j) (s k) := by rw [br.eq]; exact (vm r.target).mpr hj
    obtain ⟨z,hz,ez⟩ := (r.supplier.members _ _).mp jl
    rw [← ex,← ez]
    exact vf x z ((hg x z i j (ak _ hx) hz ex ez).mp h)

theorem active (Z : SetTheory.models W.r Core.ZFC)
    (ZS : SetTheory.models S.r Core.ZFC) (ZY : SetTheory.models Y.r Core.ZFC)
    (r : RealStep (V := base W) e s p y) (nice : e.Nice)
    (df : Def₂ W.r (fun x z => ∃ a, p a = x ∧ y (e.map a) = z))
    {a : S.X} {c : P.X} (ha : Omega.leastInductive S.r a) (hs : Holds W o S s a)
    (hp : Holds W o P p c) (low : W.r o (s e.B.κ)) :
    Holds W o Y y (e.map c) := by
  have G : modelsZF Y.r := fun _ h => ZY _ (.inr h)
  have fix (x) (hx : W.r (p x) (s e.B.κ)) : y (e.map x) = p x := by
    obtain ⟨b,hb,eq⟩ := (r.supplier.members _ _).mp hx
    let i : e.B.K := ⟨b,e.supply.symm ▸ hb⟩
    have ex : ground (B := e.B) i = x := r.parent.inj ((r.coord i).trans eq)
    rw [← ex]
    exact (seedFacts r).1 i
  have hd : y (e.map c) = o := (fix c (hp.1.symm ▸ low)).trans hp.1
  refine ⟨hd,?_⟩
  intro t ht ran
  obtain ⟨B,F,hB,hF,small,ev⟩ := representatives Z r df ht ran
  obtain ⟨g,l,hg⟩ := seedGraph r nice ZS G ha hs hd hB small
  obtain ⟨f,hf,vf⟩ := hp.2 F hF (by
    intro i z h
    obtain ⟨x,_,_,ex,_⟩ := ev i z h
    exact ⟨x,ex⟩)
  let R := fun i z => ∃ b u, Y.r b l ∧ graphValue Y.r g i b ∧
    graphValue Y.r (e.map f) i u ∧ graphValue Y.r u b z
  have dr : Def₂ Y.r R := by
    intro α i j
    unfold R
    repeat' first | apply memC | apply graphC | apply graphD | apply D.ex | apply D.and
  have atIndex (i) (hi : Y.r i (e.map c)) :
      ∃ u z, graphValue Y.r (e.map f) i u ∧ graphValue W.r t (y i) z ∧
        ∀ b, Y.r b l → graphValue Y.r g i b →
          graphOn W.r (y u) (y (e.map e.B.cut)) ∧ graphValue W.r (y u) (y b) z := by
    have sub : W.r (y i) (p c) := by rw [hp.1,← hd]; exact (vm r.target).mpr hi
    obtain ⟨j,hj,ej⟩ := (r.parent.members _ _).mp sub
    have smallj : W.r (p j) (s e.B.κ) := by
      obtain ⟨k,hk,ek⟩ := (r.supplier.members _ _).mp low
      have m : W.r (p j) (s k) := by rw [ek,← hp.1]; exact (vm r.parent).mpr hj
      obtain ⟨w,hw,ew⟩ := (r.supplier.members _ _).mp m
      rw [← ew]
      exact (vm r.supplier).mpr (SeedOrdinal.transitive (e.supply ▸ e.B.small.ord) _ hk _ hw)
    have ji := r.target.inj ((fix j smallj).trans ej)
    obtain ⟨x,hx⟩ := (hf.1.1 j).mp hj
    obtain ⟨w,b,z,ew,hb,hz,funct,val⟩ := ev _ _ (vf j x hx)
    have wx := r.parent.inj ew
    subst w
    rw [ej] at hb hz
    refine ⟨e.map x,z,?_,hz,?_⟩
    · rw [← ji]
      have q := FiniteClosure.activeElementary e (Core.eval (0 : Fin 3) 1 2) ![f,j,x]
      simp only [Core.satisfies,evalReal] at q
      exact q.mp hx
    · intro v hv h
      rw [vals hB ((hg i hi).2 v hv h) hb]
      exact ⟨funct,val⟩
  have total (i) (hi : Y.r i (e.map c)) : ∃ z, R i z := by
    obtain ⟨u,z,hu,_,hz⟩ := atIndex i hi
    obtain ⟨b,hb,v⟩ := (hg i hi).1
    obtain ⟨_,h⟩ := hz b hb v
    obtain ⟨k,w,ek,_,h'⟩ := (diagram r.target vid).rev.val (f := y u) (g := u) rfl h
    rw [r.target.inj ek] at h'
    exact ⟨w,b,u,hb,v,hu,h'⟩
  obtain ⟨L,hL,vl⟩ := Factor.Tree.select G (ZY _ (.inl rfl)) _ R dr total
  refine ⟨L,hL,?_⟩
  intro i z h
  have hi := (hL.1.1 i).mpr ⟨_,h⟩
  obtain ⟨b,u,hb,v,hu,hz⟩ := vl i z h
  obtain ⟨w,q,hw,hq,hv⟩ := atIndex i hi
  have eq := ((mapGraph e hf).1.2 i hi).unique hu hw
  subst w
  obtain ⟨funct,val⟩ := hv b hb v
  rw [vals funct ((vg r.target).mpr hz) val]
  exact hq

theorem used {i k} (a : Step i k S P Y) (h : a.data = some e) :
    k ≤ i ∧ a.map = e.map := by
  cases a with
  | pad => contradiction
  | use le b =>
    have eq : b = e := Option.some.inj h
    exact ⟨le,congrArg Active.map eq⟩

theorem belowCut {T : Data M} {A} (h : assumptions W T A)
    (r : RealStep (V := base W) e s p y) (above : W.r T.θ (s e.B.κ)) :
    W.r T.ω (s e.B.κ) := by
  have b : bounds W T := h.2.2.2.2.2.2.2.2.2
  obtain ⟨w,hw,lt⟩ := b.1.2
  have eq := uniqueO (zf h) ((UP.omegaReal _).mp hw) (D01_09e1.omega h)
  subst w
  have low := SeedOrdinal.transitive b.2.2.1 _ b.2.2.2.2.1 _ lt
  obtain ⟨a,ha,ea⟩ := (r.supplier.members _ _).mp above
  rw [← ea] at low
  obtain ⟨i,hi,ei⟩ := (r.supplier.members _ _).mp low
  rw [← ei]
  exact (vm r.supplier).mpr (SeedOrdinal.transitive (e.supply ▸ e.B.small.ord) _ ha _ hi)

theorem stages {T : Data M} {A} (h : assumptions W T A)
    {n} (D : ThroughOdd W T n) (j : ℕ) (hj : j ≤ 2*n+1) :
    Holds W T.ω (D.t.M j) (D.p j) (D.j j T.ω) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact root (D.view 0 hj) (D.j 0) D.root
    | succ i =>
      by_cases hi : i = 0
      · subst i
        exact root (D.view 1 hj) (D.j 1) D.duplicate
      obtain ⟨e,he⟩ := D.active i (Nat.pos_of_ne_zero hi) hj
      obtain ⟨r,above,_,df⟩ := D.steps i e he
      obtain ⟨di,data⟩ := he
      obtain ⟨le,map⟩ := used (D.t.step i di) data
      have eq := D.coherent i di T.ω
      rw [map] at eq
      rw [← eq]
      have il : i ≤ 2*n+1 := Nat.le_of_lt di
      exact active (zfc h)
        (zfcImage (S := D.t.M i) (zfc h) (D.elem i il))
        (zfcImage (S := D.t.M (i+1)) (zfc h) (D.elem _ hj))
        r (D.nice.1 _ _ ⟨di,data⟩) df
        (omegaImage (S := D.t.M i) (D.elem i il) (D01_09e1.omega h))
        (ih i (Nat.lt_succ_self i) il)
        (ih _ (Nat.lt_succ_of_le le) (le.trans il)) (belowCut h r above)

theorem closed : closedExpected.{u} := by
  intro M _ W T A h n D j hj o ho
  have v := D.view j hj
  have Z := zfcImage (S := D.t.M j) (zfc h) (D.elem j hj)
  have F : modelsZF (D.t.M j).r := fun _ u => Z _ (.inr u)
  have eq := uniqueO F ho (omegaImage (S := D.t.M j) (D.elem j hj) (D01_09e1.omega h))
  have H : Holds W T.ω (D.t.M j) (D.p j) o := eq.symm ▸ stages h D j hj
  rw [H.1]
  refine ⟨D01_09e1.omega h,?_⟩
  intro t ht f hf
  have ran (i z) (hz : graphValue W.r t i z) : ∃ x, D.p j x = z := by
    have m := (ht.1.1 i).mpr ⟨_,hz⟩
    rw [← H.1] at m
    obtain ⟨k,hk,rfl⟩ := (v.members _ _).mp m
    exact ⟨_,vals ht (hf ⟨k,hk⟩) hz⟩
  obtain ⟨g,hg,vg'⟩ := H.2 t ht ran
  refine ⟨g,hg,?_⟩
  intro i
  obtain ⟨z,hz⟩ := (hg.1.1 i.val).mp i.property
  rw [← v.inj (vals ht (vg' _ _ hz) (hf i))]
  exact hz

end PC2D1.FND06.EvenLists
