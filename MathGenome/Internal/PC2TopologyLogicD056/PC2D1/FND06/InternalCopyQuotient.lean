import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalCopyQuotient
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1
import Batteries.Tactic.OpenPrivate

open JointFoundations.FND02 JointFoundations.FND02.Core Reflection
universe u
namespace PC2D1.FND06.InternalCopyQuotient
open InternalIteration InternalCuts InternalDescentDiagram InternalDescentCopy ExtenderTruth.Codes
open private imageRule imageSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_04
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {M : Type u} [Nonempty M] {E : M → M → Prop}

theorem recursiveImage (Z : modelsZF E) {d R : M}
    (wf : Recursion.minimalProperty E d R) :
    ∃ W, graphOn E W d ∧ ∀ i x, graphValue E W i x →
      ∀ y, E y x ↔ ∃ j, E j d ∧ graphValue E R j i ∧ graphValue E W j y := by
  let v : Fin 0 → M := Fin.elim0
  have total : Recursion.totalRule E (imageRule 0) v d R := by
    intro i _ b _ g _
    obtain ⟨y,hy,u⟩ := existsRange E Z g
    exact ⟨y,(imageSpec v i g y).mpr hy,fun z hz => u z ((imageSpec v i g z).mp hz)⟩
  obtain ⟨W,⟨_,tab,rule⟩,_⟩ := (setRecursion E Z _ _ d R wf total).2
  refine ⟨W,tab,?_⟩
  intro i x hx y
  have hi := (tab.1.1 i).mpr ⟨_,hx⟩
  obtain ⟨b,hb,g,hg,z,hz,eq⟩ := rule i hi
  rw [(tab.1.2 i hi).unique hx hz, (imageSpec v i g z |>.mp eq) y]
  constructor
  · rintro ⟨j,t,ht,k⟩
    obtain ⟨tw,u,hu,w,q⟩ := (hg t).mp ht
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique k q
    exact ⟨j,((hb j).mp hu).1,((hb j).mp hu).2,t,tw,k⟩
  · rintro ⟨j,hj,r,t,ht,k⟩
    exact ⟨j,t,(hg t).mpr ⟨ht,j,(hb j).mpr ⟨hj,r⟩,y,k⟩,k⟩

open private minimal from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1

/-- On the unquotiented domain, equality must be precisely equality of
predecessor sets, and substitution must hold in the first argument. -/
structure Congruent (E : M → M → Prop) (d : M) (Q R : M → M → Prop) : Prop where
  ext : ∀ i j, E i d → E j d → (Q i j ↔ ∀ k, E k d → (R k i ↔ R k j))
  subst : ∀ i j k, E i d → E j d → E k d → Q i j → (R i k ↔ R j k)

theorem identify (Z : modelsZF E) {d W : M} {Q R : M → M → Prop}
    (dq : Def₂ E Q) (laws : Congruent E d Q R)
    (tab : graphOn E W d)
    (rule : ∀ i x, graphValue E W i x →
      ∀ y, E y x ↔ ∃ j, E j d ∧ R j i ∧ graphValue E W j y) :
    ∀ i j x y, graphValue E W i x → graphValue E W j y →
      (x = y ↔ Q i j) ∧ (E x y ↔ R i j) := by
  have dom {i x} (h : graphValue E W i x) := (tab.1.1 i).mpr ⟨_,h⟩
  let bad := fun x => ∃ i j, graphValue E W i x ∧ graphValue E W j x ∧ ¬ Q i j
  have db : D E (fun s : Unit → M => bad (s ())) := by
    unfold bad
    repeat' first | apply graphC | apply dq | apply D.ex | apply D.neg | apply D.and
  obtain ⟨a,ha,_⟩ := existsRange E Z W
  have good (x) (hx : E x a) : ¬ bad x := by
    intro fail
    obtain ⟨z,_,⟨i,j,vi,vj,h⟩,mn⟩ := minimal Z a bad db ⟨x,hx,fail⟩
    have move {l m k} (vl : graphValue E W l z) (vm : graphValue E W m z)
        (hk : E k d) (r : R k l) : R k m := by
      obtain ⟨u,vu⟩ := (tab.1.1 k).mp hk
      have uz := (rule l z vl u).mpr ⟨k,hk,r,vu⟩
      obtain ⟨t,ht,rt,vt⟩ := (rule m z vm u).mp uz
      have eq : Q k t := Classical.byContradiction fun no =>
        mn u uz ((ha u).mpr ⟨_,vu⟩) ⟨k,t,vu,vt,no⟩
      exact (laws.subst k t m hk ht (dom vm) eq).mpr rt
    exact h ((laws.ext i j (dom vi) (dom vj)).mpr fun k hk =>
      ⟨move vi vj hk,move vj vi hk⟩)
  have same {i j x} (vi : graphValue E W i x) (vj : graphValue E W j x) : Q i j :=
    Classical.byContradiction fun no => good x ((ha x).mpr ⟨_,vi⟩) ⟨i,j,vi,vj,no⟩
  intro i j x y vi vj
  refine ⟨⟨by rintro rfl; exact same vi vj,?_⟩,?_⟩
  · intro h
    apply extSet Z
    intro z
    rw [rule i x vi,rule j y vj]
    exact exists_congr fun k => and_congr_right fun hk =>
      and_congr ((laws.ext i j (dom vi) (dom vj)).mp h k hk) Iff.rfl
  · rw [rule j y vj]
    refine ⟨?_,fun r => ⟨i,dom vi,r,vi⟩⟩
    rintro ⟨k,hk,r,vk⟩
    exact (laws.subst k i j hk (dom vi) (dom vj) (same vk vi)).mp r

theorem separate (Z : modelsZF E) (a : M) (P : M → Prop)
    (d : D E (fun s : Unit → M => P (s ()))) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ P x := by
  obtain ⟨n,p,v,h⟩ := one (P := P) d
  obtain ⟨b,hb⟩ := (separationSemantics E p).mp (Z _ (.inl (.inr ⟨n,p,rfl⟩))) a v
  exact ⟨b,fun x => (hb x).trans (and_congr_right fun _ => h x)⟩

theorem relationSet (Z : modelsZF E) (d : M) {R : M → M → Prop} (dr : Def₂ E R) :
    ∃ r, (∀ z, E z r → ∃ x, E x d ∧ ∃ y, E y d ∧ kuratowski E x y z) ∧ ∀ x y, E x d → E y d → (graphValue E r x y ↔ R x y) := by
  obtain ⟨a,ha,_⟩ := existsProduct E Z d d
  obtain ⟨r,hr⟩ := separate Z a (fun z => ∃ x y, kuratowski E x y z ∧ R x y) (by
    repeat' first | apply pairD | apply dr | apply D.ex | apply D.and)
  refine ⟨r,fun z hz => (ha z).mp ((hr z).mp hz).1,?_⟩
  intro x y hx hy
  constructor
  · rintro ⟨z,hz,p⟩
    obtain ⟨_,i,j,q,h⟩ := (hr z).mp hz
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique p q
    exact h
  · intro h
    obtain ⟨z,p,_⟩ := pairExists E Z x y
    exact ⟨z,(hr z).mpr ⟨(ha z).mpr ⟨x,hx,y,hy,p⟩,x,y,p,h⟩,p⟩

open private dcReal SerialOn Path from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02

def Descends (E : M → M → Prop) (o d : M) (R : M → M → Prop) (f : M) :=
  graphOn E f o ∧ ∀ n, E n o → ∃ m, E m o ∧ Next E n m ∧
    ∃ x y, E x d ∧ E y d ∧ graphValue E f n x ∧ graphValue E f m y ∧ R y x

theorem founded (Z : SetTheory.models E Core.ZFC) {o d r : M}
    (ho : Omega.leastInductive E o) {R : M → M → Prop} (dr : Def₂ E R)
    (edges : ∀ x y, E x d → E y d → (graphValue E r x y ↔ R x y))
    (stop : ∀ f, ¬ Descends E o d R f) : Recursion.minimalProperty E d r := by
  have H : modelsZF E := fun _ h => Z _ (.inr h)
  intro b sub ne
  by_contra fail
  obtain ⟨g,hg,eq⟩ := relationSet H b (R := fun x y => R y x) (fun x y => dr y x)
  have serial : SerialOn E b g := by
    refine ⟨hg,?_⟩
    intro x hx
    by_contra no
    exact fail ⟨x,hx,fun y hy h => no ⟨y,hy,(eq x y hx hy).mpr
      ((edges y x (sub _ hy) (sub _ hx)).mp h)⟩⟩
  obtain ⟨a,ha⟩ := ne
  obtain ⟨f,tab,_,path⟩ := dcReal.mp (acImpliesDC E H (Z _ (.inl rfl))) o ho b g
    ⟨⟨a,ha⟩,serial⟩ a ha
  refine stop f ⟨tab,?_⟩
  intro n hn
  obtain ⟨m,hm,s,x,hx,y,hy,v,w,t⟩ := path n hn
  exact ⟨m,hm,s,x,y,sub _ hx,sub _ hy,v,w,(eq x y hx hy).mp t⟩

def DomainOf (E : M → M → Prop) (P k r d : M) :=
  ∀ z, E z d ↔ ∃ f a, Rep E P k r f a ∧ kuratowski E f a z

theorem domainExists (Z : modelsZF E) (P k r : M) : ∃ d, DomainOf E P k r d := by
  obtain ⟨a,ha,_⟩ := existsProduct E Z P r
  obtain ⟨d,hd⟩ := separate Z a (fun z => ∃ f b, Rep E P k r f b ∧ kuratowski E f b z)
    (by
      unfold Rep
      repeat' first | apply pairD | apply fnD | apply memC | apply D.ex | apply D.and)
  refine ⟨d,fun z => (hd z).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨f,b,h,q⟩ := h
  exact (ha z).mpr ⟨f,h.1,b,h.2.2,q⟩

def Test (E : M → M → Prop) (p k g : M) (R : M → M → Prop) (x y : M) :=
  ∃ f a h b, kuratowski E f a x ∧ kuratowski E h b y ∧ Atom E p k g R f a h b

theorem testDef (p k g : M) {R : M → M → Prop} (d : Def₂ E R) :
    Def₂ E (Test E p k g R) := by
  intro α x y
  unfold Test Atom Binary Pair
  repeat' first | apply graphD | apply graphC | apply pairD | apply D.mem | apply memC
                | apply d | apply D.ex | apply D.all | apply D.and | apply D.imp | apply iffD

omit [Nonempty M] in
theorem testPair {p k g f a h b x y : M} {R : M → M → Prop}
    (u : kuratowski E f a x) (v : kuratowski E h b y) :
    Test E p k g R x y ↔ Atom E p k g R f a h b := by
  refine ⟨?_,fun t => ⟨_,_,_,_,u,v,t⟩⟩
  rintro ⟨_,_,_,_,q,w,t⟩
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique u q
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique v w
  exact t

/-- Assemble the collapse on every representative, without first choosing
a transversal. Only internal chains occur in the well-foundedness premise. -/
theorem collapseOfTests (Z : SetTheory.models E Core.ZFC) {o P k r g p d : M}
    (ho : Omega.leastInductive E o) (ck : Coding E p k) (cr : Coding E p r)
    (hd : DomainOf E P k r d)
    (laws : Congruent E d (Test E p k g Eq) (Test E p k g E))
    (stop : ∀ f, ¬ Descends E o d (Test E p k g E) f) :
    ∃ W, InternalIteration.Collapse E P k r g W := by
  have H : modelsZF E := fun _ h => Z _ (.inr h)
  have dr : Def₂ E (Test E p k g E) := testDef p k g (E := E) (R := E) (fun i j => D.mem E i j)
  have dq : Def₂ E (Test E p k g Eq) := testDef p k g (E := E) (R := Eq) (fun i j => ExtenderTruth.Ambient.eqD E i j)
  obtain ⟨R,_,edges⟩ := relationSet H d dr
  obtain ⟨W,tab,c⟩ := recursiveImage H (founded Z ho dr edges stop)
  have rule (i x) (v : graphValue E W i x) (y) :
      E y x ↔ ∃ j, E j d ∧ Test E p k g E j i ∧ graphValue E W j y :=
    (c i x v y).trans (exists_congr fun j => and_congr_right fun hj =>
      and_congr (edges j i hj ((tab.1.1 i).mpr ⟨_,v⟩)) Iff.rfl)
  have exactTests := identify H dq laws tab rule
  refine ⟨W,p,d,ck,cr,hd,tab,?_⟩
  rintro f a x ⟨i,u,v⟩
  constructor
  · rintro h b y ⟨j,w,t⟩
    obtain ⟨q,m⟩ := exactTests i j x y v t
    exact ⟨q.trans (testPair u w),m.trans (testPair u w)⟩
  · intro y hy
    obtain ⟨j,hj,_,t⟩ := (rule i x v y).mp hy
    obtain ⟨h,b,_,w⟩ := (hd j).mp hj
    exact ⟨h,b,j,w,t⟩

section FoldConstruction
open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open ExtenderTruth.Ambient

private theorem gon {α : Type} (E : M → M → Prop) (x y : α) :
    D E (fun s => graphOn E (s x) (s y)) :=
  FiniteClosure.Local.graphOnD (⟨M,inferInstance,E⟩ : Iteration.Stage) x y

private theorem nextD {α : Type} (E : M → M → Prop) (x y : α) :
    D E (fun s => Next E (s x) (s y)) := by
  unfold Next
  repeat' first | apply D.all | apply iffD | apply orD | apply eqD | apply D.mem

omit [Nonempty M] in
private theorem unique {f d a x y : M} (h : graphOn E f d)
    (p : graphValue E f a x) (q : graphValue E f a y) : x = y :=
  (h.1.2 a ((h.1.1 a).mpr ⟨x,p⟩)).unique p q

private theorem predUnique (H : modelsZF E) {o i j m : M}
    (ho : Omega.leastInductive E o) (hi : E i o)
    (a : Next E j i) (b : Next E m i) : j = m := by
  have ji := (a j).mpr (.inr rfl)
  have mi := (b m).mpr (.inr rfl)
  rcases (b j).mp ji with l | h
  · rcases (a m).mp mi with r | h
    · obtain ⟨tr,no,_⟩ := (omegaOrder E H o ho).2 j ((omegaOrder E H o ho).1 i hi j ji)
      exact (no (tr m r j l)).elim
    · exact h.symm
  · exact h

private def Update (E : M → M → Prop) (p a f h y : M) :=
  E y a ∧ ∀ i j x z, graphOn E h i → Next E j i → graphValue E f i x →
    graphValue E h j z → (E z a → Pair E p z x y) ∧ (¬ E z a → y = x)

private theorem updateDef (E : M → M → Prop) (p a f : M) : Def₂ E (Update E p a f) := by
  intro α h y
  unfold Update Pair
  repeat' first | apply gon | apply nextD | apply graphC | apply graphD | apply memC
                | apply pairD | apply eqD | apply D.all | apply D.ex | apply D.neg | apply D.imp
                | apply D.and

theorem foldExists (H : modelsZF E) {o p a f : M}
    (ho : Omega.leastInductive E o) (ca : Coding E p a) (hf : Into E f o a) :
    ∃ c, Fold E p a f o c := by
  obtain ⟨n,q,v,defn⟩ := D.binary (R := Update E p a f) (updateDef E p a f true false)
  have total (i) (hi : E i o) (nz : ¬ Omega.voidSet E i) (h) (hh : graphOn E h i) :
      ∃! y, instanceRel E q v h y := by
    simp_rw [defn]
    obtain ⟨j,_,s⟩ := ((omegaOrder E H o ho).2 i hi).2.2.1.resolve_left nz
    obtain ⟨x,hx⟩ := (hf.1.1.1 i).mp hi
    obtain ⟨z,hz⟩ := (hh.1.1 j).mp ((s j).mpr (.inr rfl))
    have ex : ∃! y, E y a ∧ (E z a → Pair E p z x y) ∧ (¬ E z a → y = x) := by
      by_cases za : E z a
      · obtain ⟨y,py,u⟩ := ca.2.1 z x za (hf.2 i x hx)
        exact ⟨y,⟨ca.2.2.2.1 _ _ _ za (hf.2 i x hx) py,fun _ => py,
          fun no => (no za).elim⟩,fun t ht => u t (ht.2.1 za)⟩
      · exact ⟨x,⟨hf.2 i x hx,fun h => (za h).elim,fun _ => rfl⟩,fun t ht => ht.2.2 za⟩
    obtain ⟨y,hy,u⟩ := ex
    refine ⟨y,⟨hy.1,?_⟩,fun t ht => u t ⟨ht.1,ht.2 i j x z hh s hx hz⟩⟩
    intro m l b w hm sl hb hw
    have e : i = m := extSet H fun t => (hh.1.1 t).trans (hm.1.1 t).symm
    subst m
    obtain rfl := predUnique H ho hi s sl
    obtain rfl := unique hf.1 hx hb
    obtain rfl := unique hh hz hw
    exact hy.2
  obtain ⟨b,hb,zb⟩ := ho.1.1
  obtain ⟨x,hx⟩ := (hf.1.1.1 b).mp hb
  obtain ⟨c,⟨tab,step⟩,_⟩ := (omegaRecursion E H o ho q v x total).2.1
  have inside (i y) (hy : graphValue E c i y) : E y a := by
    obtain ⟨t,ht,h,_,r⟩ := step i ((tab.1.1 i).mpr ⟨_,hy⟩)
    obtain rfl := unique tab hy ht
    rcases r with ⟨_,rfl⟩ | ⟨_,w⟩
    · exact hf.2 _ _ hx
    · exact ((defn _ _).mp w).1
  refine ⟨c,⟨tab,inside⟩,?_⟩
  intro i hi
  obtain ⟨u,hu⟩ := (hf.1.1.1 i).mp hi
  obtain ⟨y,hy,h,rh,r⟩ := step i hi
  refine ⟨u,y,hu,hy,?_,?_⟩
  · intro zi
    have ib : i = b := extSet H fun t => iff_of_false (zi t) (zb t)
    subst i
    exact (r.resolve_right fun w => w.1 zb).2.trans (unique hf.1 hx hu)
  · intro j s
    have ji := (s j).mpr (.inr rfl)
    have gh := restrOn H tab ((omegaOrder E H o ho).1 i hi) rh
    obtain ⟨z,w⟩ := (gh.1.1 j).mp ji
    have vz : graphValue E c j z := by
      obtain ⟨t,ht,q⟩ := w
      exact ⟨t,((rh t).mp ht).1,q⟩
    have up := (defn _ _).mp (r.resolve_left fun t => t.1 j ji).2
    exact ⟨z,vz,(up.2 i j u z gh s hu w).1 (inside _ _ vz)⟩
end FoldConstruction

section Chains
variable {o P k r g p d l : M}

def Reads (E : M → M → Prop) (l t i x : M) :=
  ∃ w f a b, graphValue E l i w ∧ kuratowski E f a w ∧
    graphValue E t i b ∧ graphValue E f b x

def Pass (E : M → M → Prop) (o k p g l s i X : M) :=
  setIncl E X k ∧ (∃ Y z, graphValue E g X Y ∧ graphValue E s i z ∧ E z Y) ∧
  ∀ j, Next E j i → ∀ t c z, Into E t o k → Fold E p k t o c →
    graphValue E c i z → E z X → ∀ x y, Reads E l t i x → Reads E l t j y → E x y

private theorem readsD {α : Type} (E : M → M → Prop) (l : M) (t i x : α) :
    D E (fun s => Reads E l (s t) (s i) (s x)) := by
  unfold Reads
  repeat' first | apply graphD | apply graphC | apply pairD | apply D.ex | apply D.and

private theorem intoD {α : Type} (E : M → M → Prop) (o k : M) (t : α) :
    D E (fun s => Into E (s t) o k) := by
  unfold Into
  repeat' first | apply fnD | apply graphD | apply memC | apply D.all | apply D.and | apply D.imp

private theorem foldD {α : Type} (E : M → M → Prop) (o p k : M) (t c : α) :
    D E (fun s => Fold E p k (s t) o (s c)) := by
  unfold Fold InternalIteration.Zero Pair
  repeat' first | apply intoD | apply nextD | apply ExtenderTruth.Ambient.eqD | apply graphD
                | apply graphC | apply pairD | apply D.mem | apply memC | apply D.all
                | apply D.ex | apply D.and | apply D.neg | apply D.imp

private theorem passD (E : M → M → Prop) (o k p g l s : M) : Def₂ E (Pass E o k p g l s) := by
  intro α i X
  unfold Pass setIncl
  repeat' first | apply readsD | apply intoD | apply foldD | apply nextD | apply graphD
                | apply graphC | apply D.mem | apply memC | apply D.all | apply D.ex
                | apply D.and | apply D.imp

/-- Pull the meeting branch back once, then apply Foundation to the
internal range of the graph of evaluated representatives. -/
theorem impossiblePass (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (hd : DomainOf E P k r d) (hl : Descends E o d (Test E p k g E) l)
    (complete : Complete E (fun _ => True) o p k r g)
    {f s : M} (hf : Into E f o r) (hs : Fold E p r f o s)
    (all : ∀ i, E i o → ∃ X, Pass E o k p g l s i X) : False := by
  have H : modelsZF E := fun _ h => Z _ (.inr h)
  obtain ⟨A,ga,sa⟩ := D01_09b1.Internal.selectGraph Z o _ (passD E o k p g l s) all
  have small (i X) (v : graphValue E A i X) : setIncl E X k := by
    obtain ⟨Y,w,h⟩ := sa i ((ga.1.1 i).mpr ⟨_,v⟩)
    exact unique ga w v ▸ h.1
  have meet : Meets E (fun _ => True) o p r A
      (fun X y => ∃ Y, graphValue E g X Y ∧ E y Y) := by
    refine ⟨f,s,trivial,trivial,hf,hs,?_⟩
    intro i hi
    obtain ⟨X,v,_,⟨Y,z,w,hz,m⟩,_⟩ := sa i hi
    exact ⟨X,z,v,hz,Y,w,m⟩
  obtain ⟨t,c,_,_,ht,hc,branch⟩ := complete A trivial ga small meet
  have dr : Def₂ E (Reads E l t) := by
    intro α i x
    unfold Reads
    repeat' first | apply graphD | apply graphC | apply pairD | apply D.ex | apply D.and
  obtain ⟨u,gu,su⟩ := D01_09b1.Internal.selectGraph Z o _ dr (by
    intro i hi
    obtain ⟨_,_,_,w,_,hw,_,vw,_⟩ := hl.2 i hi
    obtain ⟨h,a,rep,q⟩ := (hd w).mp hw
    obtain ⟨b,vb⟩ := (ht.1.1.1 i).mp hi
    obtain ⟨x,vx⟩ := (rep.2.1.1.1 b).mp (ht.2 _ _ vb)
    exact ⟨x,w,h,a,b,vw,q,vb,vx⟩)
  obtain ⟨a,ha,_⟩ := existsRange E H u
  obtain ⟨b,hb,_⟩ := ho.1.1
  obtain ⟨x,vx,_⟩ := su b hb
  obtain ⟨y,hy,minimalY⟩ := (foundationSemantics E).mp (H _ ((memZF _).mpr (by simp)))
    a ⟨x,(ha x).mpr ⟨_,vx⟩⟩
  obtain ⟨j,vj⟩ := (ha y).mp hy
  have hj := (gu.1.1 j).mpr ⟨_,vj⟩
  obtain ⟨i,hi,succ⟩ := ho.1.2 j hj
  obtain ⟨w,vw,rw⟩ := su j hj
  obtain rfl := unique gu vw vj
  obtain ⟨z,vz,rz⟩ := su i hi
  obtain ⟨X,vX,_,_,check⟩ := sa i hi
  obtain ⟨Y,b,vY,vb,m⟩ := branch i hi
  obtain rfl := unique ga vX vY
  exact minimalY z (check j succ t c b ht hc vb m z w rz rw) ((ha z).mpr ⟨_,vz⟩)
end Chains

section FiniteInputs
open private firstCoord from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {o N k n f : M}

/-- Closure under full sequences implies closure under short sequences,
even for nonstandard lengths. Separate the initial segment by recognizing
the first coordinate in the transitive model. -/
theorem finiteIn (Z : SetTheory.models E Core.ZFC)
    (frag : Fragment E (fun x => E x N) N k) (cl : Closed E o N)
    (hn : E n N) (sub : setIncl E n o) (hf : Into E f n N) : E f N := by
  have H : modelsZF E := fun _ h => Z _ (.inr h)
  let R := fun i y => E y N ∧ ∀ x, graphValue E f i x → y = x
  have dr : Def₂ E R := by
    intro α i y
    unfold R
    repeat' first | apply graphC | apply memC | apply ExtenderTruth.Ambient.eqD
                  | apply D.and | apply D.imp | apply D.all
  obtain ⟨g,gg,sel⟩ := D01_09b1.Internal.selectGraph Z o R dr (by
    intro i _
    by_cases hi : E i n
    · obtain ⟨x,hx⟩ := (hf.1.1.1 i).mp hi
      exact ⟨x,hf.2 i x hx,fun _ h => unique hf.1 hx h⟩
    exact ⟨n,hn,fun _ h => (hi ((hf.1.1.1 i).mpr ⟨_,h⟩)).elim⟩)
  have spec {i y} (h : graphValue E g i y) : R i y := by
    obtain ⟨x,v,t⟩ := sel i ((gg.1.1 i).mpr ⟨_,h⟩)
    exact unique gg v h ▸ t
  have gn := cl g ⟨gg,fun _ _ h => (spec h).1⟩
  obtain ⟨tr,_,_,hk,_,sep⟩ := frag
  let T := {x // E x N}
  let e := fun x y : T => E x.val y.val
  let : Nonempty T := ⟨⟨k,hk⟩⟩
  let A := fun z : T => ∃ i : T, e i ⟨n,hn⟩ ∧ ∀ t, e t z → e i t
  have da : D e (fun s : Unit → T => A (s ())) := by
    unfold A
    repeat' first | apply memC | apply D.mem | apply D.and | apply D.all | apply D.imp | apply D.ex
  obtain ⟨m,q,v,hq⟩ := one (P := A) da
  obtain ⟨d,hd⟩ := (separationSemantics e q).mp (sep m q) ⟨g,gn⟩ v
  have read (z : T) : E z.val d.val ↔ E z.val g ∧ A z :=
    (hd z).trans (and_congr_right fun _ => hq z)
  have same : f = d.val := by
    apply extSet H
    intro z
    constructor
    · intro hz
      obtain ⟨i,hi,y,p⟩ := hf.1.2 _ hz
      obtain ⟨x,hx,_,eq⟩ := sel i (sub i hi)
      obtain rfl := eq y ⟨z,hz,p⟩
      obtain ⟨w,hw,pw⟩ := hx
      obtain rfl := (pairExists E H i x).unique p pw
      exact (read ⟨z,tr _ gn _ hw⟩).mpr ⟨hw,⟨i,tr _ hn _ hi⟩,hi,
        fun t ht => (firstCoord p i).mpr rfl t.val ht⟩
    · intro hz
      obtain ⟨hg,i,hi,all⟩ := (read ⟨z,tr _ d.property _ hz⟩).mp hz
      obtain ⟨j,_,y,p⟩ := gg.2 _ hg
      have ij : i.val = j := (firstCoord p _).mp fun t ht =>
        all ⟨t,tr z (tr _ gn _ hg) t ht⟩ ht
      subst j
      obtain ⟨x,hx⟩ := (hf.1.1.1 i.val).mp hi
      have gy : graphValue E g i.val y := ⟨z,hg,p⟩
      obtain rfl := (spec gy).2 x hx
      obtain ⟨w,hw,pw⟩ := hx
      have wz : w = z := (pairExists E H i.val y).unique pw p
      exact wz ▸ hw
  exact same.symm ▸ d.property
end FiniteInputs

section Tuples
open private restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {o k N p a i m f c z b t : M}

private theorem restrictInput (H : modelsZF E) (hf : Into E f o a) (sub : setIncl E m o) :
    ∃ u, Into E u m a ∧ ∀ j x, graphValue E u j x ↔ E j m ∧ graphValue E f j x := by
  obtain ⟨u,r,_⟩ := existsRestriction E H f m
  refine ⟨u,⟨restrOn H hf.1 sub r,?_⟩,?_⟩
  · rintro j x ⟨w,hw,q⟩
    exact hf.2 j x ⟨w,((r w).mp hw).1,q⟩
  intro j x
  constructor
  · rintro ⟨w,hw,q⟩
    obtain ⟨h,l,hl,y,v⟩ := (r w).mp hw
    obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique q v
    exact ⟨hl,w,h,q⟩
  · rintro ⟨hj,w,hw,q⟩
    exact ⟨w,(r w).mpr ⟨hw,j,hj,x,q⟩,q⟩

theorem prefixTuple (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (frag : Fragment E (fun x => E x N) N k) (cl : Closed E o N) (on' : E o N)
    (an : E a N) (hf : Into E f o a) (hc : Fold E p a f o c)
    (hm : E m o) (s : Next E i m) (hz : graphValue E c i z) :
    ∃ u, E u N ∧ Tuple E p a m u z ∧
      ∀ j x, graphValue E u j x ↔ E j m ∧ graphValue E f j x := by
  have H : modelsZF E := fun _ h => Z _ (.inr h)
  have sub := (omegaOrder E H o ho).1 m hm
  obtain ⟨u,hu,v⟩ := restrictInput H hf sub
  obtain ⟨w,hw,r⟩ := restrictInput H hc.1 sub
  refine ⟨u,finiteIn Z frag cl (frag.1 _ on' _ hm) sub
    ⟨hu.1,fun j x h => frag.1 _ an _ (hu.2 j x h)⟩,
    ⟨hu,w,i,s,⟨hw,?_⟩,(r i z).mpr ⟨(s i).mpr (.inr rfl),hz⟩⟩,v⟩
  intro j hj
  obtain ⟨x,y,hx,hy,h0,hs⟩ := hc.2 j (sub j hj)
  refine ⟨x,y,(v j x).mpr ⟨hj,hx⟩,(r j y).mpr ⟨hj,hy⟩,h0,?_⟩
  intro l sl
  obtain ⟨q,hq,pq⟩ := hs l sl
  exact ⟨q,(r l q).mpr ⟨((omegaOrder E H o ho).2 m hm).1 j hj l
    ((sl l).mpr (.inr rfl)),hq⟩,pq⟩

structure Two (E : M → M → Prop) (o z b t : M) : Prop where
  zero : InternalIteration.Zero E z
  one : Next E z b
  two : Next E b t
  nat : E t o

omit [Nonempty M] in
theorem Two.cases (h : Two E o z b t) (j) (hj : E j t) : j = z ∨ j = b :=
  ((h.two j).mp hj).imp_left fun e => ((h.one j).mp e).resolve_left (h.zero j)

omit [Nonempty M] in
theorem Two.left (h : Two E o z b t) : E z t :=
  (h.two z).mpr (.inl ((h.one z).mpr (.inr rfl)))

omit [Nonempty M] in
theorem Two.right (h : Two E o z b t) : E b t := (h.two b).mpr (.inr rfl)

private theorem eqConst {α : Type} (E : M → M → Prop) (x : α) (a : M) :
    D E (fun s => s x = a) :=
  (ExtenderTruth.Ambient.eqD E true false).sub (fun b => if b then .inl x else .inr a)

theorem twoGraph (Z : SetTheory.models E Core.ZFC) (h : Two E o z b t)
    {x y : M} (hx : E x a) (hy : E y a) :
    ∃ u, Into E u t a ∧ graphValue E u z x ∧ graphValue E u b y := by
  let R := fun i w => (i = z → w = x) ∧ (i = b → w = y)
  have dr : Def₂ E R := by
    intro α i w
    unfold R
    repeat' first | apply eqConst | apply D.and | apply D.imp
  have ne : z ≠ b := by
    rintro rfl
    exact h.zero _ ((h.one _).mpr (.inr rfl))
  obtain ⟨u,tab,v⟩ := D01_09b1.Internal.selectGraph Z t R dr (by
    intro i hi
    rcases h.cases i hi with rfl | rfl
    · exact ⟨x,fun _ => rfl,fun e => (ne e).elim⟩
    · exact ⟨y,fun e => (ne e.symm).elim,fun _ => rfl⟩)
  obtain ⟨w,hw,e,_⟩ := v z h.left
  obtain rfl := e rfl
  obtain ⟨l,hl,_,q⟩ := v b h.right
  obtain rfl := q rfl
  refine ⟨u,⟨tab,?_⟩,hw,hl⟩
  intro i j hj
  rcases h.cases i ((tab.1.1 i).mpr ⟨_,hj⟩) with rfl | rfl
  · exact unique tab hw hj ▸ hx
  · exact unique tab hl hj ▸ hy

theorem twoTuple (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (h : Two E o z b t) (ca : Coding E p a) {x y w u : M}
    (hu : Into E u t a) (hx : graphValue E u z x) (hy : graphValue E u b y) :
    Tuple E p a t u w ↔ Pair E p x y w := by
  constructor
  · rintro ⟨_,c,j,s,⟨gc,steps⟩,last⟩
    obtain rfl := predUnique (fun _ h => Z _ (.inr h)) ho h.nat h.two s
    obtain ⟨x',v,hx',hv,eq,_⟩ := steps z h.left
    obtain ⟨y',w',hy',hw',_,next⟩ := steps b h.right
    obtain ⟨l,hl,q⟩ := next z h.one
    rw [unique hu.1 hx' hx] at eq
    rwa [← unique gc.1 hv hl,eq h.zero,unique hu.1 hy' hy,unique gc.1 hw' last] at q
  · intro pair
    have xa := hu.2 _ _ hx
    have wa := ca.2.2.2.1 _ _ _ xa (hu.2 _ _ hy) pair
    obtain ⟨c,g,v,w'⟩ := twoGraph Z h xa wa
    refine ⟨hu,c,b,h.two,⟨g,?_⟩,w'⟩
    intro j hj
    rcases h.cases j hj with rfl | rfl
    · exact ⟨x,x,hx,v,fun _ => rfl,fun j s => (h.zero j ((s j).mpr (.inr rfl))).elim⟩
    · refine ⟨y,w,hy,w',fun a => (a z ((h.one z).mpr (.inr rfl))).elim,?_⟩
      intro j s
      have H : modelsZF E := fun _ h => Z _ (.inr h)
      obtain rfl := predUnique H ho ((omegaOrder E H o ho).1 _ h.nat _ h.right) h.one s
      exact ⟨x,v,pair⟩

/-- Read the effect of a binary coordinate substitution on any coded tuple. -/
theorem readSub (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (h : Two E o z b t) (frag : Fragment E (fun x => E x N) N k)
    (cl : Closed E o N) (on' : E o N) (ca : Coding E p a) (an : E a N)
    {u X Y j v w x y : M} (gu : Into E u t m) (ui : graphValue E u z i)
    (uj : graphValue E u b j)
    (sub : Substitution E (fun x => E x N) p a t m u X Y)
    (vn : E v N) (tv : Tuple E p a m v w)
    (vx : graphValue E v i x) (vy : graphValue E v j y) :
    E w Y ↔ ∃ q, Pair E p x y q ∧ E q X := by
  rw [sub v w vn tv]
  constructor
  · rintro ⟨l,q,_,tq,hq,eq⟩
    exact ⟨q,(twoTuple Z ho h ca tq.1 (eq _ _ _ ui vx) (eq _ _ _ uj vy)).mp tq,hq⟩
  · rintro ⟨q,pq,hq⟩
    obtain ⟨l,gl,hx,hy⟩ := twoGraph Z h (tv.1.2 _ _ vx) (tv.1.2 _ _ vy)
    have H : modelsZF E := fun _ h => Z _ (.inr h)
    have ln := finiteIn Z frag cl (frag.1 _ on' _ h.nat)
      ((omegaOrder E H o ho).1 _ h.nat)
      (f := l) ⟨gl.1,fun _ _ w => frag.1 _ an _ (gl.2 _ _ w)⟩
    refine ⟨l,q,ln,(twoTuple Z ho h ca gl hx hy).mpr pq,hq,?_⟩
    intro e d s ed ds
    rcases h.cases e ((gu.1.1.1 e).mpr ⟨_,ed⟩) with rfl | rfl
    · obtain rfl := unique gu.1 ui ed
      exact unique tv.1.1 vx ds ▸ hx
    · obtain rfl := unique gu.1 uj ed
      exact unique tv.1.1 vy ds ▸ hy

omit [Nonempty M] in
theorem twoExists (ho : Omega.leastInductive E o) : ∃ z b t, Two E o z b t := by
  obtain ⟨z,hz,zero⟩ := ho.1.1
  obtain ⟨b,hb,one⟩ := ho.1.2 z hz
  obtain ⟨t,ht,two⟩ := ho.1.2 b hb
  exact ⟨z,b,t,zero,one,two,ht⟩

theorem substituteTwo (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (frag : Fragment E (fun x => E x N) N k)
    (cl : Closed E o N) (on' : E o N) {r g X Y j : M}
    (pres : Preserves E (fun x => E x N) o p k r g) (gv : graphValue E g X Y)
    (hm : E m o) (hi : E i m) (hj : E j m) :
    ∃ z b t u A B, Two E o z b t ∧ Into E u t m ∧ graphValue E u z i ∧
      graphValue E u b j ∧ graphValue E g A B ∧
      Substitution E (fun x => E x N) p k t m u X A ∧
      Substitution E (fun x => E x N) p r t m u Y B := by
  obtain ⟨z,b,t,h⟩ := twoExists ho
  obtain ⟨u,gu,ui,uj⟩ := twoGraph Z h hi hj
  have H : modelsZF E := fun _ h => Z _ (.inr h)
  have un := finiteIn Z frag cl (frag.1 _ on' _ h.nat)
    ((omegaOrder E H o ho).1 _ h.nat) (f := u)
    ⟨gu.1,fun _ _ w => frag.1 _ (frag.1 _ on' _ hm) _ (gu.2 _ _ w)⟩
  obtain ⟨A,B,v,s,t'⟩ := ((pres.2.2.2.2.2.2 X Y gv).2.2 t h.nat
    (fun zero => zero _ h.left)).1 m u hm un gu
  exact ⟨z,b,t,u,A,B,h,gu,ui,uj,v,s,t'⟩
end Tuples

structure Context (E : M → M → Prop) (o N P k r p g : M) : Prop where
  zfc : SetTheory.models E Core.ZFC
  omega : Omega.leastInductive E o
  supplier : Fragment E (fun x => E x N) N k
  parent : Fragment E (fun x => E x P) P k
  closed : Closed E o N
  on' : E o N
  kn : E k N
  rn : E r N
  kp : E k P
  pn : E p N
  ck : Coding E p k
  cr : Coding E p r
  pres : Preserves E (fun x => E x N) o p k r g
  common : ∀ X, setIncl E X k → (E X N ↔ E X P)
  shared : ∀ f, graphOn E f k → (∀ i y, graphValue E f i y → setIncl E y k) →
    (E f P ↔ E f N)

namespace Context
variable {o N P k r p g d l : M} (C : Context E o N P k r p g)
include C

theorem zf : modelsZF E := fun _ h => C.zfc _ (.inr h)

theorem small {X Y : M} (v : graphValue E g X Y) : setIncl E X k := by
  obtain ⟨a,ha,h⟩ := C.pres.1
  exact ((ha X).mp ((h.1.1 X).mpr ⟨_,v⟩)).2

theorem noChain (hd : DomainOf E P k r d)
    (comp : Complete E (fun _ => True) o p k r g) :
    ¬ Descends E o d (Test E p k g E) l := by
  intro hl
  let R := fun i a => ∃ w h, graphValue E l i w ∧ kuratowski E h a w
  have dr : Def₂ E R := by
    intro α i a
    unfold R
    repeat' first | apply graphC | apply pairD | apply D.ex | apply D.and
  obtain ⟨f,tab,sel⟩ := D01_09b1.Internal.selectGraph C.zfc o R dr (by
    intro i hi
    obtain ⟨_,_,_,w,_,hw,_,vw,_⟩ := hl.2 i hi
    obtain ⟨h,a,_,q⟩ := (hd w).mp hw
    exact ⟨a,w,h,vw,q⟩)
  have seed {i w h a} (v : graphValue E l i w) (q : kuratowski E h a w) :
      graphValue E f i a := by
    obtain ⟨b,vb,y,u,vy,pu⟩ := sel i ((hl.1.1.1 i).mpr ⟨_,v⟩)
    obtain rfl := unique hl.1 v vy
    exact (ChangeBase.pairUnique pu q).2 ▸ vb
  have hf : Into E f o r := by
    refine ⟨tab,?_⟩
    intro i a va
    obtain ⟨_,_,_,w,_,hw,_,vw,_⟩ := hl.2 i ((tab.1.1 i).mpr ⟨_,va⟩)
    obtain ⟨h,b,rep,q⟩ := (hd w).mp hw
    exact unique tab (seed vw q) va ▸ rep.2.2
  obtain ⟨s,hs⟩ := foldExists C.zf C.omega C.cr hf
  apply impossiblePass C.zfc C.omega hd hl comp hf hs
  intro i hi
  obtain ⟨w,vw⟩ := (hs.1.1.1.1 i).mp hi
  rcases ((omegaOrder E C.zf o C.omega).2 i hi).2.2.1 with zero | ⟨j,hj,sj⟩
  · exact ⟨k,(fun _ => id),⟨r,w,C.pres.2.2.1,vw,hs.1.2 _ _ vw⟩,
      fun j s => (zero j ((s j).mpr (.inr rfl))).elim⟩
  obtain ⟨i',_,sj',u,v,du,dv,vu,vv,edge⟩ := hl.2 j hj
  have ii : i = i' := extSet C.zf fun x => (sj x).trans (sj' x).symm
  subst i'
  obtain ⟨h,a,rh,qh⟩ := (hd v).mp dv
  obtain ⟨b,e,rb,qb⟩ := (hd u).mp du
  obtain ⟨X,Y,q,gv,pq,mem,bin⟩ := (testPair qh qb).mp edge
  obtain ⟨m,hm,sm⟩ := C.omega.1.2 i hi
  have im := (sm i).mpr (.inr rfl)
  have jm := (sm j).mpr (.inl ((sj j).mpr (.inr rfl)))
  obtain ⟨z,b1,t,σ,A,B,two,gs,si,sjv,gab,sk,sr⟩ :=
    substituteTwo C.zfc C.omega C.supplier C.closed C.on' C.pres gv hm im jm
  obtain ⟨vs,ns,ts,rs⟩ := prefixTuple C.zfc C.omega C.supplier C.closed C.on' C.rn hf hs hm sm vw
  have hit := (readSub C.zfc C.omega two C.supplier C.closed C.on' C.cr C.rn gs si sjv sr ns ts
    ((rs i a).mpr ⟨im,seed vv qh⟩) ((rs j e).mpr ⟨jm,seed vu qb⟩)).mpr ⟨q,pq,mem⟩
  refine ⟨A,C.small gab,⟨B,w,gab,vw,hit⟩,?_⟩
  intro j' pred
  obtain rfl := predUnique C.zf C.omega hi sj pred
  rintro f' c y hf' hc vy hy x x' ⟨v',_,_,a',vv',q1,va',vx⟩ ⟨u',_,_,e',vu',q2,ve',vx'⟩
  obtain rfl := unique hl.1 vv vv'
  obtain rfl := unique hl.1 vu vu'
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique qh q1
  obtain ⟨rfl,rfl⟩ := ChangeBase.pairUnique qb q2
  obtain ⟨v0,n0,t0,r0⟩ := prefixTuple C.zfc C.omega C.supplier C.closed C.on' C.kn hf' hc hm sm vy
  obtain ⟨q',pair,yes⟩ := (readSub C.zfc C.omega two C.supplier C.closed C.on' C.ck C.kn
    gs si sjv sk n0 t0 ((r0 _ _).mpr ⟨im,va'⟩) ((r0 _ _).mpr ⟨jm,ve'⟩)).mp hy
  obtain ⟨_,_,w1,w2,lt⟩ := (bin _ _ _ (hf'.2 _ _ va') (hf'.2 _ _ ve') pair).mp yes
  rwa [unique rh.2.1 w1 vx,unique rb.2.1 w2 vx'] at lt
end Context

section Local
variable {A k : M}
private abbrev At (E : M → M → Prop) (A : M) := {x // E x A}
private abbrev rel (E : M → M → Prop) (A : M) (x y : At E A) := E x.val y.val

omit [Nonempty M] in
private theorem down (tr : Core.transSet E A) : Absolute.Down E {x | E x A} :=
  fun x y h hy => tr y hy x h

omit [Nonempty M] in
private theorem chooseIn (frag : Fragment E (fun x => E x A) A k) (hk : E k A)
    (R : At E A → At E A → Prop)
    (dr : let _ : Nonempty (At E A) := ⟨⟨k,hk⟩⟩
          Def₂ (rel E A) R)
    (ex : ∀ i, E i.val k → ∃ y, R i y) :
    ∃ f, E f A ∧ graphOn E f k ∧ ∀ i, E i.val k → ∃ y, graphValue E f i.val y.val ∧ R i y := by
  let _ : Nonempty (At E A) := ⟨⟨k,hk⟩⟩
  obtain ⟨n,q,v,e⟩ := D.binary (R := R) (dr true false)
  obtain ⟨_,ins,_⟩ := frag.2.2.2
  obtain ⟨f,hf,w⟩ := (ins n q v).2 (fun i hi => by
    obtain ⟨y,hy⟩ := ex i hi
    exact ⟨y,(e i y).mpr hy⟩)
  refine ⟨_,f.property,(Absolute.graphIff (down frag.1) f ⟨k,hk⟩).mp hf,?_⟩
  intro i hi
  obtain ⟨y,hy,u⟩ := w i hi
  exact ⟨y,(Absolute.valueIff (down frag.1) f i y).mp hy,(e i y).mp u⟩

omit [Nonempty M] in
private theorem cutIn (frag : Fragment E (fun x => E x A) A k) (hk : E k A)
    (R : At E A → Prop)
    (dr : let _ : Nonempty (At E A) := ⟨⟨k,hk⟩⟩
          D (rel E A) (fun s : Unit → At E A => R (s ()))) :
    ∃ X, E X A ∧ setIncl E X k ∧ ∀ i, E i.val k → (E i.val X ↔ R i) := by
  let _ : Nonempty (At E A) := ⟨⟨k,hk⟩⟩
  obtain ⟨n,q,v,e⟩ := one (P := R) dr
  obtain ⟨_,_,sep⟩ := frag.2.2.2
  obtain ⟨x,hx⟩ := (separationSemantics (rel E A) q).mp (sep n q) ⟨k,hk⟩ v
  exact ⟨_,x.property,fun i hi => ((hx ⟨i,frag.1 _ x.property i hi⟩).mp hi).1,
    fun i hi => (hx i).trans ⟨fun h => (e i).mp h.2,fun h => ⟨hi,(e i).mpr h⟩⟩⟩
end Local

namespace Context
variable {o N P k r p g : M} (C : Context E o N P k r p g)
include C

private theorem projection (first : Bool) :
    ∃ f, E f P ∧ graphOn E f k ∧ ∀ i j z, E i k → E j k → Pair E p i j z →
      graphValue E f z (if first then i else j) := by
  let _ : Nonempty (At E N) := ⟨⟨k,C.kn⟩⟩
  let e := rel E N
  let b : At E N := ⟨k,C.kn⟩
  let c : At E N := ⟨p,C.pn⟩
  let R := fun z x : At E N => ∃ i j, e i b ∧ e j b ∧ Pair e c i j z ∧
    x = if first then i else j
  have dr : Def₂ e R := by
    intro α z x
    unfold R Pair
    cases first <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      repeat' first | apply graphC | apply pairD | apply memC | apply ExtenderTruth.Ambient.eqD
                    | apply D.ex | apply D.and
  have tr := C.supplier.1
  obtain ⟨f,fn',gf,sel⟩ := chooseIn C.supplier C.kn R dr (by
    intro z hz
    obtain ⟨i,j,hi,hj,w,q,v⟩ := C.ck.2.2.1 z.val hz
    let I : At E N := ⟨i,tr _ C.kn _ hi⟩
    let J : At E N := ⟨j,tr _ C.kn _ hj⟩
    let W : At E N := ⟨w,(Absolute.valueMem (down tr) (f := c) v).1⟩
    exact ⟨_,I,J,hi,hj,⟨W,Absolute.pairDown (down tr) (i := I) (j := J) (z := W) q,
      (Absolute.valueIff (down tr) c W z).mpr v⟩,rfl⟩)
  have spec (i j z) (hi : E i k) (hj : E j k) (q : Pair E p i j z) :
      graphValue E f z (if first then i else j) := by
    have hz := C.ck.2.2.2.1 _ _ _ hi hj q
    let Z : At E N := ⟨z,tr _ C.kn _ hz⟩
    obtain ⟨x,v,I,J,hI,hJ,⟨w,u,t⟩,rfl⟩ := sel Z hz
    have q' : Pair E p I.val J.val z := ⟨w.val,Absolute.pairUp (down tr) u,
      (Absolute.valueIff (down tr) c w Z).mp t⟩
    obtain ⟨rfl,rfl⟩ := (C.ck.2.2.2.2 _ _ _ _ _ _ hI hJ hi hj q' q).1.mp rfl
    cases first <;> exact v
  refine ⟨f,(C.shared f gf ?_).mpr fn',gf,spec⟩
  intro z x v
  obtain ⟨i,j,hi,hj,q⟩ := C.ck.2.2.1 z ((gf.1.1 z).mpr ⟨_,v⟩)
  rw [unique gf v (spec i j z hi hj q)]
  split
  · exact C.ck.1.1 _ hi
  · exact C.ck.1.1 _ hj
end Context

namespace Context
variable {o N P k r p g f h a b : M} (C : Context E o N P k r p g)
include C

private theorem decode (first : Bool) (hf : Rep E P k r f a) :
    ∃ L : At E P → At E P → Prop,
      (let _ : Nonempty (At E P) := ⟨⟨k,C.kp⟩⟩
       Def₂ (rel E P) L) ∧
      ∀ i j (z : At E P), E i k → E j k → Pair E p i j z.val →
        ∀ x, L z x ↔ graphValue E f (if first then i else j) x.val := by
  obtain ⟨u,up,gu,val⟩ := C.projection first
  let e := rel E P
  let U : At E P := ⟨u,up⟩
  let F : At E P := ⟨f,hf.1⟩
  let tr := down C.parent.1
  let L := fun z x => ∃ w, graphValue e U z w ∧ graphValue e F w x
  refine ⟨L,?_,?_⟩
  · intro inst α z x
    unfold L
    repeat' first | apply graphC | apply D.ex | apply D.and
  intro i j z hi hj q x
  have v := val i j _ hi hj q
  constructor
  · rintro ⟨w,vw,vx⟩
    rw [unique gu v ((Absolute.valueIff tr U z w).mp vw)]
    exact (Absolute.valueIff tr F w x).mp vx
  · intro vx
    let w : At E P := ⟨_,(Absolute.valueMem tr (f := U) v).2⟩
    exact ⟨w,(Absolute.valueIff tr U z w).mpr v,(Absolute.valueIff tr F w x).mpr vx⟩

private theorem binaryTest (hf : Rep E P k r f a) (hh : Rep E P k r h b)
    (R : M → M → Prop) (S : At E P → At E P → Prop)
    (ds : let _ : Nonempty (At E P) := ⟨⟨k,C.kp⟩⟩
          Def₂ (rel E P) S)
    (abs : ∀ x y, S x y ↔ R x.val y.val) :
    ∃ X Y, graphValue E g X Y ∧ Binary E p k X
      (fun i j => ∃ x y, graphValue E f i x ∧ graphValue E h j y ∧ R x y) := by
  let _ : Nonempty (At E P) := ⟨⟨k,C.kp⟩⟩
  obtain ⟨L,dl,left⟩ := C.decode true hf
  obtain ⟨T,dt,right⟩ := C.decode false hh
  let D0 := fun z => ∃ x y, L z x ∧ T z y ∧ S x y
  obtain ⟨X,hX,sub,cut⟩ := cutIn C.parent C.kp D0 (by
    unfold D0
    repeat' first | apply dl | apply dt | apply ds | apply D.ex | apply D.and)
  obtain ⟨d,hd,gg⟩ := C.pres.1
  obtain ⟨Y,v⟩ := (gg.1.1 X).mp ((hd X).mpr ⟨(C.common _ sub).mpr hX,sub⟩)
  refine ⟨X,Y,v,?_⟩
  intro i j z hi hj q
  have hz := C.ck.2.2.2.1 _ _ _ hi hj q
  let Z : At E P := ⟨z,C.parent.1 _ C.kp _ hz⟩
  have l := left i j Z hi hj q
  have t := right i j Z hi hj q
  refine (cut Z hz).trans ⟨?_,?_⟩
  · rintro ⟨x,y,vx,vy,xy⟩
    exact ⟨_,_,(l x).mp vx,(t y).mp vy,(abs x y).mp xy⟩
  · rintro ⟨x,y,vx,vy,xy⟩
    let u : At E P := ⟨x,(Absolute.valueMem (down C.parent.1) (f := ⟨f,hf.1⟩) vx).2⟩
    let w : At E P := ⟨y,(Absolute.valueMem (down C.parent.1) (f := ⟨h,hh.1⟩) vy).2⟩
    exact ⟨u,w,(l u).mpr vx,(t w).mpr vy,(abs u w).mpr xy⟩

/-- Choose one element of the symmetric difference whenever it is nonempty. -/
theorem distinguish (hf : Rep E P k r f a) (hh : Rep E P k r h b)
    {c : M} (hc : E c r) :
    ∃ u, Rep E P k r u c ∧ ∀ i j z x y w, E i k → E j k → Pair E p i j z →
      graphValue E f i x → graphValue E h j y → graphValue E u z w →
      (E w x ↔ E w y) → x = y := by
  let _ : Nonempty (At E P) := ⟨⟨k,C.kp⟩⟩
  obtain ⟨L,dl,left⟩ := C.decode true hf
  obtain ⟨T,dt,right⟩ := C.decode false hh
  let e := rel E P
  let R := fun z w => ∀ x y, L z x → T z y → (e w x ↔ e w y) → x = y
  have dr : Def₂ e R := by
    intro α z w
    unfold R
    repeat' first | apply dl | apply dt | apply ExtenderTruth.Ambient.eqD | apply iffD
                  | apply D.mem | apply D.all | apply D.imp
  obtain ⟨u,up,gu,sel⟩ := chooseIn C.parent C.kp R dr (by
    intro z hz
    obtain ⟨i,j,hi,hj,q⟩ := C.ck.2.2.1 _ hz
    obtain ⟨x,vx⟩ := (hf.2.1.1.1 i).mp hi
    obtain ⟨y,vy⟩ := (hh.2.1.1.1 j).mp hj
    have ex : ∃ w : At E P, (E w.val x ↔ E w.val y) → x = y := by
      by_contra no
      apply no
      refine ⟨z,fun _ => extSet C.zf ?_⟩
      intro w
      by_cases wp : E w P
      · by_contra fail
        exact no ⟨⟨w,wp⟩,fun e => (fail e).elim⟩
      · have xp := (Absolute.valueMem (down C.parent.1) (f := ⟨f,hf.1⟩) vx).2
        have yp := (Absolute.valueMem (down C.parent.1) (f := ⟨h,hh.1⟩) vy).2
        exact iff_of_false (fun h => wp (C.parent.1 _ xp _ h)) (fun h => wp (C.parent.1 _ yp _ h))
    obtain ⟨w,hw⟩ := ex
    refine ⟨w,?_⟩
    intro X Y l t eq
    have ex' : X.val = x := unique hf.2.1 ((left _ _ z hi hj q X).mp l) vx
    have ey' : Y.val = y := unique hh.2.1 ((right _ _ z hi hj q Y).mp t) vy
    apply Subtype.ext
    rw [ex',ey']
    apply hw
    rwa [← ex',← ey'])
  refine ⟨u,⟨up,gu,hc⟩,?_⟩
  intro i j z x y w hi hj q vx vy vw eq
  have hz := C.ck.2.2.2.1 _ _ _ hi hj q
  let Z : At E P := ⟨z,C.parent.1 _ C.kp _ hz⟩
  let X : At E P := ⟨x,(Absolute.valueMem (down C.parent.1) (f := ⟨f,hf.1⟩) vx).2⟩
  let Y : At E P := ⟨y,(Absolute.valueMem (down C.parent.1) (f := ⟨h,hh.1⟩) vy).2⟩
  obtain ⟨W,v,s⟩ := sel Z hz
  have we : W.val = w := unique gu v vw
  subst w
  exact congrArg Subtype.val (s X Y ((left i j Z hi hj q X).mpr vx)
    ((right i j Z hi hj q Y).mpr vy) eq)
end Context

namespace Context
variable {o N P k r p g z b t m a : M} (C : Context E o N P k r p g)
include C

private theorem tripleGraph (h : Two E o z b t) (s : Next E t m)
    {x y l : M} (hx : E x a) (hy : E y a) (hl : E l a) :
    ∃ u, Into E u m a ∧ graphValue E u z x ∧ graphValue E u b y ∧ graphValue E u t l := by
  have zb : z ≠ b := by
    rintro rfl
    exact h.zero _ ((h.one _).mpr (.inr rfl))
  have nt := ((omegaOrder E C.zf o C.omega).2 t h.nat).2.1
  have zt : z ≠ t := fun e => nt (e ▸ h.left)
  have bt : b ≠ t := fun e => nt (e ▸ h.right)
  let R := fun i w => E w a ∧ (i = z → w = x) ∧ (i = b → w = y) ∧ (i = t → w = l)
  have dr : Def₂ E R := by
    intro α i w
    unfold R
    repeat' first | apply memC | apply eqConst | apply D.and | apply D.imp
  obtain ⟨u,tab,v⟩ := D01_09b1.Internal.selectGraph C.zfc m R dr (by
    intro i hi
    rcases (s i).mp hi with hi | rfl
    · rcases h.cases i hi with rfl | rfl
      · exact ⟨x,hx,fun _ => rfl,fun e => (zb e).elim,fun e => (zt e).elim⟩
      · exact ⟨y,hy,fun e => (zb e.symm).elim,fun _ => rfl,fun e => (bt e).elim⟩
    · exact ⟨l,hl,fun e => (zt e.symm).elim,fun e => (bt e.symm).elim,fun _ => rfl⟩)
  obtain ⟨_,vx,_,ex,_⟩ := v z ((s z).mpr (.inl h.left))
  obtain ⟨_,vy,_,_,ey,_⟩ := v b ((s b).mpr (.inl h.right))
  obtain ⟨_,vl,_,_,_,el⟩ := v t ((s t).mpr (.inr rfl))
  refine ⟨u,⟨tab,?_⟩,ex rfl ▸ vx,ey rfl ▸ vy,el rfl ▸ vl⟩
  intro i w vw
  obtain ⟨_,v',hw,_⟩ := v i ((tab.1.1 i).mpr ⟨_,vw⟩)
  exact unique tab v' vw ▸ hw

private theorem triple (h : Two E o z b t) (s : Next E t m) (hm : E m o)
    (an : E a N) (ca : Coding E p a) {x y l q w : M}
    (hx : E x a) (hy : E y a) (hl : E l a) (pq : Pair E p x y q) (pw : Pair E p q l w) :
    ∃ u, E u N ∧ Tuple E p a m u w ∧ graphValue E u z x ∧ graphValue E u b y ∧
      graphValue E u t l := by
  have hq := ca.2.2.2.1 _ _ _ hx hy pq
  have hw := ca.2.2.2.1 _ _ _ hq hl pw
  obtain ⟨u,gu,vx,vy,vl⟩ := C.tripleGraph h s hx hy hl
  obtain ⟨c,gc,ux,uq,uw⟩ := C.tripleGraph h s hx hq hw
  have ord := omegaOrder E C.zf o C.omega
  have un := finiteIn C.zfc C.supplier C.closed (C.supplier.1 _ C.on' _ hm)
    (ord.1 _ hm) (f := u) ⟨gu.1,fun _ _ v => C.supplier.1 _ an _ (gu.2 _ _ v)⟩
  refine ⟨u,un,⟨gu,c,t,s,⟨gc,?_⟩,uw⟩,vx,vy,vl⟩
  intro i hi
  rcases (s i).mp hi with hi | rfl
  · rcases h.cases i hi with rfl | rfl
    · exact ⟨x,x,vx,ux,fun _ => rfl,fun j n => (h.zero j ((n j).mpr (.inr rfl))).elim⟩
    · refine ⟨y,q,vy,uq,fun no => (no _ ((h.one _).mpr (.inr rfl))).elim,?_⟩
      intro j n
      obtain rfl := predUnique C.zf C.omega (ord.1 _ h.nat _ h.right) h.one n
      exact ⟨x,ux,pq⟩
  · refine ⟨l,w,vl,uw,fun no => (no _ h.left).elim,?_⟩
    intro j n
    obtain rfl := predUnique C.zf C.omega h.nat h.two n
    exact ⟨q,uq,pw⟩


private def Large (E : M → M → Prop) (g w : M) (R : M → Prop) :=
  ∃ X Y, graphValue E g X Y ∧ E w Y ∧ ∀ i, E i X → R i

variable {w : M}

private theorem inter {R S : M → Prop} (h : Large E g w R) (l : Large E g w S) :
    Large E g w (fun i => R i ∧ S i) := by
  obtain ⟨X,Y,v,e,u⟩ := h
  obtain ⟨A,B,t,f,j⟩ := l
  obtain ⟨_,_,q,a,b⟩ := (C.pres.2.2.2.2.2.2 _ _ v).2.1 _ _ t
  exact ⟨_,_,q,(b w).mpr ⟨e,f⟩,fun i hi =>
    ⟨u i ((a i).mp hi).1,j i ((a i).mp hi).2⟩⟩

private theorem realize {R : M → Prop} (h : Large E g w R) : ∃ i, E i k ∧ R i := by
  obtain ⟨X,Y,v,e,u⟩ := h
  by_contra no
  obtain ⟨A,B,v',a,b⟩ := (C.pres.2.2.2.2.2.2 _ _ v).1
  have eq : A = k := extSet C.zf fun i =>
    (a i).trans ⟨And.left,fun hi => ⟨hi,fun t => no ⟨i,hi,u i t⟩⟩⟩
  subst A
  obtain ⟨_,_,gg⟩ := C.pres.1
  have br := unique gg v' C.pres.2.2.1
  subst B
  exact ((b w).mp ((C.pres.2.1 _ _ v).2.1 w e)).2 e

private theorem matchSet {X Y : M} (v : graphValue E g X Y) (wr : E w r) :
    Large E g w (fun i => E i X ↔ E w Y) := by
  by_cases h : E w Y
  · exact ⟨X,Y,v,h,fun i e => iff_of_true e h⟩
  obtain ⟨A,B,v',a,b⟩ := (C.pres.2.2.2.2.2.2 _ _ v).1
  exact ⟨A,B,v',(b w).mpr ⟨wr,h⟩,fun i e => iff_of_false ((a i).mp e).2 h⟩

variable {f h c : M}

private def OnPair (E : M → M → Prop) (f h : M) (R : M → M → Prop) (i j : M) :=
  ∃ x y, graphValue E f i x ∧ graphValue E h j y ∧ R x y

private theorem atomAt {X Y q : M} {R : M → M → Prop}
    (ar : E a r) (cr : E c r) (pq : Pair E p a c q)
    (v : graphValue E g X Y) (bin : Binary E p k X (OnPair E f h R)) :
    E q Y ↔ Atom E p k g R f a h c := by
  refine ⟨fun e => ⟨X,Y,q,v,pq,e,bin⟩,?_⟩
  rintro ⟨A,B,u,v',pu,e,bin'⟩
  have xa : X = A := by
    apply extSet C.zf
    intro i
    by_cases hi : E i k
    · obtain ⟨x,y,hx,hy,t⟩ := C.ck.2.2.1 _ hi
      exact (bin x y i hx hy t).trans (bin' x y i hx hy t).symm
    exact iff_of_false (fun t => hi (C.small v i t)) (fun t => hi (C.small v' i t))
  subst A
  obtain ⟨_,_,gg⟩ := C.pres.1
  rw [unique gg v v', (C.cr.2.2.2.2 _ _ _ _ _ _ ar cr ar cr pq pu).1.mpr ⟨rfl,rfl⟩]
  exact e


private theorem liftAtom {v i j : M} {R : M → M → Prop}
    (hf : Rep E P k r f a) (hh : Rep E P k r h c)
    (bin : ∃ X Y, graphValue E g X Y ∧ Binary E p k X (OnPair E f h R))
    (hm : E m o) (hi : E i m) (hj : E j m)
    (vn : E v N) (tv : Tuple E p r m v w)
    (vi : graphValue E v i a) (vj : graphValue E v j c) :
    Large E g w (fun d => ∀ u, E u N → Tuple E p k m u d →
      ∀ l n x y, graphValue E u i l → graphValue E u j n →
        graphValue E f l x → graphValue E h n y →
        (R x y ↔ Atom E p k g R f a h c)) := by
  obtain ⟨X,Y,gv,bs⟩ := bin
  obtain ⟨z',b',t',σ,A,B,two,gs,si,sj,gab,sk,sr⟩ :=
    substituteTwo C.zfc C.omega C.supplier C.closed C.on' C.pres gv hm hi hj
  have img := readSub C.zfc C.omega two C.supplier C.closed C.on' C.cr C.rn
    gs si sj sr vn tv vi vj
  have wr : E w r := by
    obtain ⟨_,_,_,_,fold,last⟩ := tv
    exact fold.1.2 _ _ last
  obtain ⟨U,V,v',yes,agree⟩ := C.matchSet gab wr
  refine ⟨U,V,v',yes,?_⟩
  intro d hd u un tu l n x y vl vn' vx vy
  have src := readSub C.zfc C.omega two C.supplier C.closed C.on' C.ck C.kn
    gs si sj sk un tu vl vn'
  have hl := tu.1.2 _ _ vl
  have hn := tu.1.2 _ _ vn'
  refine Iff.trans ?_ ((agree d hd).trans (img.trans ?_))
  · rw [src]
    constructor
    · intro e
      obtain ⟨q,pq,_⟩ := C.ck.2.1 _ _ hl hn
      exact ⟨q,pq,(bs _ _ _ hl hn pq).mpr ⟨x,y,vx,vy,e⟩⟩
    · rintro ⟨q,pq,tq⟩
      obtain ⟨_,_,v1,v2,e⟩ := (bs _ _ _ hl hn pq).mp tq
      rwa [unique hf.2.1 v1 vx,unique hh.2.1 v2 vy] at e
  · constructor
    · rintro ⟨q,pq,e⟩
      exact (C.atomAt hf.2.2 hh.2.2 pq gv bs).mp e
    · intro e
      obtain ⟨q,pq,_⟩ := C.cr.2.1 _ _ hf.2.2 hh.2.2
      exact ⟨q,pq,(C.atomAt hf.2.2 hh.2.2 pq gv bs).mpr e⟩


private theorem memTest (hf : Rep E P k r f a) (hh : Rep E P k r h c) :
    ∃ X Y, graphValue E g X Y ∧ Binary E p k X (OnPair E f h E) :=
  C.binaryTest hf hh E (rel E P) (by
    intro inst α i j
    exact D.mem _ i j) (fun _ _ => Iff.rfl)

private theorem eqTest (hf : Rep E P k r f a) (hh : Rep E P k r h c) :
    ∃ X Y, graphValue E g X Y ∧ Binary E p k X (OnPair E f h Eq) :=
  C.binaryTest hf hh Eq Eq (by
    intro inst α i j
    exact ExtenderTruth.Ambient.eqD _ i j) (fun _ _ => ⟨fun e => congrArg Subtype.val e,Subtype.ext⟩)

/-- Realize five atomic truth values and the pairing constraint simultaneously.
The diagonal on the folded triple tests whether the last coordinate codes
the first two. -/
private theorem simultaneous {u : M} (hf : Rep E P k r f a) (hh : Rep E P k r h b)
    (hu : Rep E P k r u c) :
    ∃ i j l x y w, E i k ∧ E j k ∧ (Pair E p a b c → Pair E p i j l) ∧
      graphValue E f i x ∧ graphValue E h j y ∧ graphValue E u l w ∧
      (x = y ↔ Atom E p k g Eq f a h b) ∧
      (E w x ↔ Atom E p k g E u c f a) ∧ (E w y ↔ Atom E p k g E u c h b) ∧
      (E x w ↔ Atom E p k g E f a u c) ∧ (E y w ↔ Atom E p k g E h b u c) := by
  obtain ⟨z,n,t,two⟩ := twoExists C.omega
  obtain ⟨m,hm,s⟩ := C.omega.1.2 _ two.nat
  have zm := (s z).mpr (.inl two.left)
  have nm := (s n).mpr (.inl two.right)
  have tm := (s t).mpr (.inr rfl)
  obtain ⟨q,pq,uq⟩ := C.cr.2.1 a b hf.2.2 hh.2.2
  have qr := C.cr.2.2.2.1 _ _ _ hf.2.2 hh.2.2 pq
  obtain ⟨w,pw,_⟩ := C.cr.2.1 q c qr hu.2.2
  obtain ⟨v,vn,tv,va,vb,vc⟩ := C.triple two s hm C.rn C.cr hf.2.2 hh.2.2 hu.2.2 pq pw
  have eq := C.liftAtom hf hh (C.eqTest hf hh) hm zm nm vn tv va vb
  have l1 := C.liftAtom hu hf (C.memTest hu hf) hm tm zm vn tv vc va
  have l2 := C.liftAtom hu hh (C.memTest hu hh) hm tm nm vn tv vc vb
  have r1 := C.liftAtom hf hu (C.memTest hf hu) hm zm tm vn tv va vc
  have r2 := C.liftAtom hh hu (C.memTest hh hu) hm nm tm vn tv vb vc
  obtain ⟨X,Y,gv,dx,dy⟩ := C.pres.2.2.2.2.1
  have diag := C.matchSet gv (C.cr.2.2.2.1 _ _ _ qr hu.2.2 pw)
  obtain ⟨d,hd,dd,e,lx,ly,rx,ry⟩ :=
    C.realize (C.inter diag (C.inter eq (C.inter l1 (C.inter l2 (C.inter r1 r2)))))
  obtain ⟨q',l,hq,hl,pd⟩ := C.ck.2.2.1 _ hd
  obtain ⟨i,j,hi,hj,pq'⟩ := C.ck.2.2.1 _ hq
  obtain ⟨v',un,tu,vi,vj,vl⟩ := C.triple two s hm C.kn C.ck hi hj hl pq' pd
  obtain ⟨x,vx⟩ := (hf.2.1.1.1 _).mp hi
  obtain ⟨y,vy⟩ := (hh.2.1.1.1 _).mp hj
  obtain ⟨w',vw⟩ := (hu.2.1.1.1 _).mp hl
  refine ⟨i,j,l,x,y,w',hi,hj,?_,vx,vy,vw,e _ un tu _ _ _ _ vi vj vx vy,
    lx _ un tu _ _ _ _ vl vi vw vx,ly _ un tu _ _ _ _ vl vj vw vy,
    rx _ un tu _ _ _ _ vi vl vx vw,ry _ un tu _ _ _ _ vj vl vy vw⟩
  intro pc
  have eql := (dx _ _ _ hq hl pd).mp (dd.mpr ((dy _ _ _ qr hu.2.2 pw).mpr (uq _ pc).symm))
  exact eql ▸ pq'


theorem congruence {d : M} (hd : DomainOf E P k r d) :
    Congruent E d (Test E p k g Eq) (Test E p k g E) := by
  constructor
  · intro i j hi hj
    obtain ⟨f,a,hf,qi⟩ := (hd i).mp hi
    obtain ⟨h,b,hh,qj⟩ := (hd j).mp hj
    rw [testPair qi qj]
    constructor
    · intro eq l hl
      obtain ⟨u,c,hu,ql⟩ := (hd l).mp hl
      obtain ⟨_,_,_,x,y,w,_,_,_,_,_,_,e,lx,ly,_⟩ := C.simultaneous hf hh hu
      rw [testPair ql qi,testPair ql qj,← lx,← ly,e.mpr eq]
    · intro same
      obtain ⟨c,pair,_⟩ := C.cr.2.1 _ _ hf.2.2 hh.2.2
      obtain ⟨u,hu,sep⟩ := C.distinguish hf hh (C.cr.2.2.2.1 _ _ _ hf.2.2 hh.2.2 pair)
      obtain ⟨l,ql,_⟩ := pairExists E C.zf u c
      have rel := same l ((hd l).mpr ⟨u,c,hu,ql⟩)
      rw [testPair ql qi,testPair ql qj] at rel
      obtain ⟨x,y,z,_,_,_,hx,hy,pair',vx,vy,vz,e,lx,ly,_⟩ := C.simultaneous hf hh hu
      exact e.mp (sep x y z _ _ _ hx hy (pair' pair) vx vy vz
        (lx.trans (rel.trans ly.symm)))
  · intro i j l hi hj hl eq
    obtain ⟨f,a,hf,qi⟩ := (hd i).mp hi
    obtain ⟨h,b,hh,qj⟩ := (hd j).mp hj
    obtain ⟨u,c,hu,ql⟩ := (hd l).mp hl
    obtain ⟨_,_,_,x,y,w,_,_,_,_,_,_,e,_,_,rx,ry⟩ := C.simultaneous hf hh hu
    rw [testPair qi ql,testPair qj ql,← rx,← ry,e.mpr ((testPair qi qj).mp eq)]

theorem collapse (comp : Complete E (fun _ => True) o p k r g) :
    ∃ W, InternalIteration.Collapse E P k r g W := by
  obtain ⟨d,hd⟩ := domainExists C.zf P k r
  exact collapseOfTests C.zfc C.omega C.ck C.cr hd (C.congruence hd)
    (fun _ => C.noChain hd comp)
end Context

theorem quotient : Expected.quotient.{u} := by
  intro V inst e Z o ho tree rows _ _ I prog _ _ _ v H T q t D _ i j P σ _ _ _
    b k r g β A C U J γ B Y Z' O d Q G X M N P' s π _ _ _ _ _ _ _ _
    l φ F _ _ _ _ _ target _ supplier parent legal _ _ shared complete
  obtain ⟨p,pn,ck,cr,pres,comp⟩ := complete
  obtain ⟨kn,rn,_,kp,_,common,inacc,_⟩ := legal
  have ctx : Context e o N P' l φ p F :=
    ⟨Z,ho,supplier,parent,target.2.1,supplier.1 _ rn _ inacc.2.1,
      kn,rn,kp,pn,ck,cr,pres,common,shared⟩
  exact ctx.collapse comp

end PC2D1.FND06.InternalCopyQuotient
