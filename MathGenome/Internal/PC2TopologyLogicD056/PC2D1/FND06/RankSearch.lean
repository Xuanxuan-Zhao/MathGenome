import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RankSearch
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.AbsoluteTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.KBOrder

namespace PC2D1.FND06.RankSearch
open FND05 Lightface SequenceTrees C05_01 StringCodes
noncomputable section
universe u

private theorem same {D : Type u} {x y : Stream D} {n : ℕ} :
    initial x n = initial y n ↔ ∀ i < n, x i = y i := by
  unfold initial
  rw [List.ofFn_inj]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h _ i.isLt⟩

private theorem shorten {D : Type u} {x y : Stream D} {n m : ℕ} (h : initial x n = initial y n)
    (hm : m ≤ n) : initial x m = initial y m :=
  same.mpr fun i hi => same.mp h i (hi.trans_le hm)

private theorem pref {D : Type u} (x : Stream D) {n m : ℕ} (h : n ≤ m) :
    List.IsPrefix (initial x n) (initial x m) :=
  List.prefix_iff_getElem.mpr ⟨by simpa [initial] using h, by intros; simp [initial]⟩

private theorem cutInitial {D : Type u} {x : Stream D} {s t : Word D} (h : List.IsPrefix s t)
    (ht : t = initial x t.length) : s = initial x s.length := by
  have p := pref x h.length_le
  rw [← ht] at p
  exact (List.prefix_iff_eq_take.mp h).trans (by
    simpa [initial] using (List.prefix_iff_eq_take.mp p).symm)

private theorem tripleEq {x y w x' y' w' : Baire} {n}
    (h : initial x n = initial x' n) (k : initial y n = initial y' n)
    (e : initial w n = initial w' n) :
    initial (triple x y w) n = initial (triple x' y' w') n := by
  apply same.mpr
  intro i hi
  funext j
  fin_cases j
  · exact same.mp e i hi
  · exact same.mp k i hi
  · exact same.mp h i hi

theorem synchronous : Expected.synchronous := by
  intro T x y
  constructor
  · intro s t p
    rintro ⟨w,hw,h⟩
    exact ⟨w,(cutInitial p hw.symm).symm,(T Fin.elim0).property (pref _ p.length_le) h⟩
  · intro s x' y' h k
    exact ⟨fun ⟨w,hw,b⟩ => ⟨w,hw,tripleEq h k (rfl (a := initial w s.length)) ▸ b⟩,
      fun ⟨w,hw,b⟩ => ⟨w,hw,tripleEq h.symm k.symm (rfl (a := initial w s.length)) ▸ b⟩⟩

private theorem path (T : Test) (x y w : Baire) :
    (∀ n, initial w n ∈ sectionSet T x y) ↔ triple x y w ∈ body (T Fin.elim0) := by
  constructor
  · intro h n
    obtain ⟨v,hv,b⟩ := h n
    simp only [initial,List.length_ofFn] at hv b
    exact tripleEq (x := x) (y := y) (w := v) (w' := w) (n := n) rfl rfl hv ▸ b
  · intro h n
    exact ⟨w,by simp [initial],by simpa [initial] using h n⟩

theorem branches : Expected.branches := by
  intro T a _ fixed
  constructor
  · intro s t h
    rintro ⟨x,y,l,e,f,d⟩
    exact ⟨x,y,l,cutInitial h e,fun z hz => shorten (f z hz) h.length_le,
      fun u hu v hv p k b i j => d u hu v hv p k (b.trans h.length_le)
        (i.trans_le h.length_le) (j.trans_le h.length_le)⟩
  intro x y l
  constructor
  · intro h
    have stage (n) := h n
    simp only [search,Set.mem_ofPred_eq,show ∀ (D : Type 1) (x : Stream D) n,
      (initial x n).length = n from fun _ _ _ => List.length_ofFn] at stage
    constructor
    · intro z hz
      funext i
      obtain ⟨u,v,k,e,f,_⟩ := stage (i+1)
      exact (congrArg (fun p => p.1.1) (same.mp e i (by omega))).trans
        (same.mp (f z hz) i (by omega))
    · intro s hs t ht p lt
      let n := t.length + code s + code t + 1
      obtain ⟨u,v,k,e,_,d⟩ := stage n
      have mem (w : Word ℕ) (hw : w.length ≤ n) :=
        (synchronous T x y).2 w u v
          (same.mpr fun i hi => congrArg (fun p => p.1.1) (same.mp e i (hi.trans_le hw)))
          (same.mpr fun i hi => congrArg (fun p => p.1.2) (same.mp e i (hi.trans_le hw)))
      have eq (i) (hi : i < n) : l i = k i := congrArg Prod.snd (same.mp e i hi)
      unfold n at *
      rw [eq (code t) (by omega),eq (code s) (by omega)]
      exact d s ((mem s (by omega)).mp hs) t ((mem t (by omega)).mp ht) p lt
        (by omega) (by omega) (by omega)
  · rintro ⟨f,d⟩ n
    exact ⟨x,y,l,by simp [initial],fun z hz => by rw [f z hz],
      fun s hs t ht p k _ _ _ => d s hs t ht p k⟩

private theorem noPath_iff (T : Test) (x y : Baire) :
    NoPath T x y ↔ ¬ projects T Fin.elim0 ![y,x] :=
  not_congr (exists_congr fun w => path T x y w)

theorem effective : Expected.effective := by
  intro z A
  constructor
  · rintro ⟨P,hP,hA⟩
    obtain ⟨T,hT,e⟩ := (trees z _).mp hP
    refine ⟨T,hT,fun x => (hA x).trans (exists_congr fun y => ?_)⟩
    rw [noPath_iff,← e]
    exact not_not.symm
  · rintro ⟨T,hT,hA⟩
    refine ⟨fun a x => ¬ projects T a x,?_,fun x =>
      (hA x).trans (exists_congr fun y => noPath_iff T x y)⟩
    unfold Pi11
    simp only [not_not]
    exact (trees z _).mpr ⟨T,hT,rfl⟩

open KBOrder in
theorem bound : Expected.bound := by
  classical
  intro T x y
  let U : SequenceTrees.Tree ℕ := ⟨sectionSet T x y,(synchronous T x y).1⟩
  constructor
  · intro h
    let c := kbCode (code '' U.val)
    have hw : c ∈ WO := (detection U).mpr h
    have hc := (extension c (comparison _)).2.2.mpr hw
    let _ : IsWellOrder _ (onField (complete c)) := hc.2
    let a := Ordinal.type (onField (complete c))
    let f : ℕ → (complete c).dom := fun i => ⟨i,Set.mem_univ _⟩
    let l : ℕ → Label a := fun i => ⟨Ordinal.typein (onField (complete c)) (f i),Ordinal.typein_lt_type (onField (complete c)) (f i)⟩
    refine ⟨a,lt_of_le_of_lt (show 0 ≤ (l 0).val from bot_le) (show (l 0).val < a from (l 0).property),?_,l,?_⟩
    · apply (Set.countable_range (Ordinal.typein (onField (complete c)))).mono
      intro b hb
      exact Ordinal.typein_surj _ hb
    · intro s hs t ht p k
      apply (Ordinal.typein_lt_typein (onField (complete c))).mpr
      left
      refine ⟨⟨t,ht,rfl⟩,⟨s,hs,rfl⟩,?_⟩
      all_goals simp only [f,inverse.1]
      exact ⟨_,k,by rw [List.take_length]; exact (List.prefix_iff_eq_take.mp p).symm,Or.inl rfl⟩
  · rintro ⟨a,_,_,l,d⟩ ⟨w,hw⟩
    exact (wellFounded_iff_isEmpty_descending_chain.mp
      (wellFounded_lt : WellFounded ((· < ·) : Label a → Label a → Prop))).false
      ⟨fun i => l (code (initial w i)),fun i =>
        d _ (hw i) _ (hw (i+1)) (pref _ (Nat.le_succ _)) (by simp [initial])⟩

private abbrev Space := (Baire × Baire) × Baire
private def pack (p : Space) := triple p.1.1 p.1.2 p.2
private def unpack3 (w : Stream (Numbers 3)) : Space :=
  ((fun i => w i 2,fun i => w i 1),fun i => w i 0)

private theorem treeClosed (T : Test) :
    IsClosed {p : Space | pack p ∈ body (T Fin.elim0)} := by
  have cont : Continuous pack := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases j
    · exact (continuous_apply i).comp continuous_snd
    · exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)
    · exact (continuous_apply i).comp (continuous_fst.comp continuous_fst)
  apply IsClosed.preimage cont (t := body (T Fin.elim0))
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  change ¬ ∀ n, initial w n ∈ (T Fin.elim0).val at hw
  obtain ⟨n,hn⟩ := not_forall.mp hw
  apply Filter.mem_of_superset ((PiNat.isOpen_cylinder (fun _ => Numbers 3) w n).mem_nhds
    (PiNat.self_mem_cylinder w n))
  intro v hv h
  exact hn (same.mpr (PiNat.mem_cylinder_iff.mp hv) ▸ h n)

private theorem closedTree (F : Set Space) (h : IsClosed F) :
    ∃ T : Test, ∀ p : Space, p ∈ F ↔ pack p ∈ body (T Fin.elim0) := by
  have cont : Continuous unpack3 := by unfold unpack3; fun_prop
  let G := unpack3 ⁻¹' F
  have hg : IsClosed G := h.preimage cont
  let D : Set (Word (Numbers 3)) := {s | ∃ v ∈ G, s = initial v s.length}
  have hd : IsTree D := by
    intro s t p
    rintro ⟨v,hv,e⟩
    exact ⟨v,hv,cutInitial p e⟩
  refine ⟨fun _ => ⟨D,hd⟩,fun p => ?_⟩
  change pack p ∈ G ↔ ∀ n, initial (pack p) n ∈ D
  constructor
  · exact fun hp n => ⟨_,hp,by simp [initial]⟩
  · intro hp
    by_contra bad
    obtain ⟨n,hn⟩ := PiNat.exists_disjoint_cylinder hg bad
    obtain ⟨v,hv,e⟩ := hp n
    rw [show (initial (pack p) n).length = n from List.length_ofFn] at e
    exact Set.disjoint_left.mp hn hv (PiNat.mem_cylinder_iff.mpr (same.mp e.symm))

private theorem project_fst {X Y : Type} (F : Set (X × Y)) (x : X) :
    x ∈ Prod.fst '' F ↔ ∃ y, (x,y) ∈ F := by
  exact ⟨fun ⟨⟨_,y⟩,h,e⟩ => e ▸ ⟨y,h⟩,fun ⟨y,h⟩ => ⟨_,h,rfl⟩⟩

theorem bold : Expected.bold := by
  intro A
  rw [show (2 : ℕ+) = 1 + 1 from rfl,Projective.sigma_succ]
  constructor
  · rintro ⟨B,hB,rfl⟩
    obtain ⟨F,hF,e⟩ := (Analytic.analytic_iff_project Bᶜ).mp hB
    obtain ⟨T,hT⟩ := closedTree F hF
    let r := nodeSet T
    refine ⟨r,(effective _ _).mpr ⟨T,?_,?_⟩⟩
    · exact (C.input (⟨fun _ : ℕ => r,id⟩ : Env ℕ)).query.program
    · intro x
      rw [project_fst]
      apply exists_congr
      intro y
      rw [noPath_iff,← Set.notMem_compl_iff,e,project_fst]
      exact not_congr (exists_congr fun w => hT ((x,y),w))
  · rintro ⟨r,h⟩
    obtain ⟨T,_,e⟩ := (effective _ _).mp h
    let F := {p : Space | pack p ∈ body (T Fin.elim0)}
    refine ⟨(Prod.fst '' F)ᶜ,?_,?_⟩
    · change Analytic.analytic (Prod.fst '' F)ᶜᶜ
      rw [compl_compl,Analytic.analytic_iff_project]
      exact ⟨F,treeClosed T,rfl⟩
    · ext x
      rw [e,project_fst]
      apply exists_congr
      intro y
      rw [noPath_iff,Set.mem_compl_iff,project_fst]
      rfl

attribute [local instance] Expected.boolPolish

theorem cantor : Expected.cantor := by
  intro A
  let f : Cantor → Baire := fun x i => (x i).toNat
  let g : Baire → Cantor := fun x i => decide (x i = 1)
  have hf : Continuous f := continuous_pi fun i =>
    (continuous_of_discreteTopology (f := Bool.toNat)).comp (continuous_apply i)
  have hg : Continuous g := continuous_pi fun i =>
    (continuous_of_discreteTopology (f := fun n : ℕ => decide (n = 1))).comp (continuous_apply i)
  constructor
  · intro h
    refine ⟨g ⁻¹' A,(bold _).mp (D01_01.sigma_preimage 2 hg.measurable h),fun x => ?_⟩
    change x ∈ A ↔ g (f x) ∈ A
    rw [show g (f x) = x from funext fun i => by simp [g,f]]
  · rintro ⟨B,hB,e⟩
    rw [show A = f ⁻¹' B from Set.ext e]
    exact D01_01.sigma_preimage 2 hf.measurable ((bold _).mpr hB)

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute Core.Recursion
open Internal
section
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {S : Set M}
  [Nonempty S] {o r a : S} {fixed : Option S}

private theorem zf (H : SetTheory.models E Core.ZFC) : modelsZF E :=
  fun σ h => H σ (Set.mem_insert_of_mem _ h)

private structure Common (E : M → M → Prop) (S : Set M) [Nonempty S] (o : S) : Prop where
  outer : modelsZF E
  inner : modelsZF (sub E S)
  down : Down E S
  omega : leastInductive (sub E S) o

variable (C : Common E S o)
include C

private theorem tupleMem {b : S} {n t : M} (hn : E n o.val) (ht : Maps E t n b.val) :
    t ∈ S := by
  have ho := C.omega
  have up := omegaUp C.outer C.down ho
    (fun i hi => ((omegaOrder _ C.inner o ho).2 i hi).2.2.1)
  apply allTuples C.outer C.down (C.inner _ (by simp [Core.ZF])) (a := b) up _ n hn t ht
  obtain ⟨v,⟨hv,_⟩,stock⟩ := basicsSpec.mp (basicsZF C.inner)
  have ev : v = o := (extensionalitySemantics _).mp (C.inner _ (by simp [Core.ZF])) v o
    (fun t => ⟨hv.2 _ ho.1 t,ho.2 _ hv.1 t⟩)
  exact ev ▸ stock b

private theorem pairMem {x y z : M} (hx : x ∈ S) (hy : y ∈ S) (h : kuratowski E x y z) :
    z ∈ S := by
  obtain ⟨p,hp,_⟩ := pairExists _ C.inner ⟨x,hx⟩ ⟨y,hy⟩
  exact ((pairExists _ C.outer x y).unique (pairUp C.down hp) h) ▸ p.property

private theorem pairNIff (i j k : S) :
    PairN (sub E S) o i j k ↔ PairN E o.val i.val j.val k.val := by
  have up := omegaUp C.outer C.down C.omega
    (fun i hi => ((omegaOrder _ C.inner o C.omega).2 i hi).2.2.1)
  obtain ⟨B⟩ := Codes.Grid.baseExists C.outer up
  exact transferPair C.down B C.omega (gridZF C.inner) i j i k .pair (.inl rfl)

attribute [local irreducible] PairN

private theorem bitIff (t n b i j : S) :
    Bit5 (sub E S) o r t n b i j ↔ Bit5 E o.val r.val t.val n.val b.val i.val j.val := by
  constructor
  · rintro ⟨p,hp,q,hq,s,hs,z,hz,h,k,l,w,m⟩
    exact ⟨p.val,hp,q.val,hq,s.val,hs,z.val,hz,(pairNIff C _ _ _).mp h,
      (pairNIff C _ _ _).mp k,(pairNIff C _ _ _).mp l,(pairNIff C _ _ _).mp w,m⟩
  · rintro ⟨p,hp,q,hq,s,hs,z,hz,h,k,l,w,m⟩
    have d := fun a ha => C.down a _ ha o.property
    exact ⟨⟨p,d p hp⟩,hp,⟨q,d q hq⟩,hq,⟨s,d s hs⟩,hs,⟨z,d z hz⟩,hz,
      (pairNIff C _ _ _).mpr h,(pairNIff C _ _ _).mpr k,(pairNIff C _ _ _).mpr l,
      (pairNIff C _ _ _).mpr w,m⟩

private theorem entryIff (n u v i j : S) :
    Entry (sub E S) o r n u v i j ↔ Entry E o.val r.val n.val u.val v.val i.val j.val := by
  have d := C.down
  constructor
  · rintro ⟨t,ht,h,w⟩
    refine ⟨t.val,ht,(bitIff (r := r) C t n n i j).mp h,?_⟩
    intro b hb
    obtain ⟨x,hx,y,hy,p,q,e⟩ := w ⟨b,d _ _ hb n.property⟩ hb
    exact ⟨x.val,hx,y.val,hy,(valueIff d _ _ _).mp p,(valueIff d _ _ _).mp q,
      (bitIff (r := r) C t n ⟨b,d _ _ hb n.property⟩ x y).mp e⟩
  · rintro ⟨t,ht,h,w⟩
    refine ⟨⟨t,d _ _ ht o.property⟩,ht,(bitIff (r := r) C ⟨t,d _ _ ht o.property⟩ n n i j).mpr h,?_⟩
    intro b hb
    obtain ⟨x,hx,y,hy,p,q,e⟩ := w b.val hb
    exact ⟨⟨x,d _ _ hx o.property⟩,hx,⟨y,d _ _ hy o.property⟩,hy,
      (valueIff d _ _ _).mpr p,(valueIff d _ _ _).mpr q,(bitIff (r := r) C ⟨t,d _ _ ht o.property⟩ n b ⟨x,d _ _ hx o.property⟩ ⟨y,d _ _ hy o.property⟩).mpr e⟩

private theorem edgeUp {x y i j : S} (h : Edge (sub E S) o r x y i j) :
    Edge E o.val r.val x.val y.val i.val j.val := by
  obtain ⟨n,hn,u,v,hu,hv,hx,hy,e⟩ := h
  have d := C.down
  exact ⟨n.val,hn,u.val,v.val,(finiteIff d _ _ _).mp hu,(finiteIff d _ _ _).mp hv,
    (inclIff d _ _).mp hx,(inclIff d _ _).mp hy,(entryIff C _ _ _ _ _).mp e⟩

private theorem edgeDown {x y i j : S} (h : Edge E o.val r.val x.val y.val i.val j.val) :
    Edge (sub E S) o r x y i j := by
  obtain ⟨n,hn,u,v,hu,hv,hx,hy,e⟩ := h
  have d := C.down
  exact ⟨⟨n,d _ _ hn o.property⟩,hn,⟨u,tupleMem C hn hu⟩,⟨v,tupleMem C hn hv⟩,
    (finiteIff d _ _ _).mpr hu,(finiteIff d _ _ _).mpr hv,(inclIff d _ _).mpr hx,
    (inclIff d _ _).mpr hy,(entryIff C _ _ _ _ _).mpr e⟩

private theorem nodeUp {p n x y l : S} (h : Node (sub E S) o r a fixed p n x y l) :
    Node E o.val r.val a.val (fixed.map Subtype.val) p.val n.val x.val y.val l.val := by
  obtain ⟨hn,hx,hy,hl,⟨q,hq,hp⟩,f,g⟩ := h
  have d := C.down
  refine ⟨hn,(finiteIff d _ _ _).mp hx,(finiteIff d _ _ _).mp hy,(finiteIff d _ _ _).mp hl,
    ⟨q.val,pairUp d hq,pairUp d hp⟩,?_,?_⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hz
    exact (inclIff d _ _).mp (f w hw)
  · intro i j e b c hb hc
    obtain ⟨hi,hb'⟩ := valueMem d (f := l) hb
    obtain ⟨hj,hc'⟩ := valueMem d (f := l) hc
    exact g ⟨i,hi⟩ ⟨j,hj⟩ (edgeDown C e) ⟨b,hb'⟩ ⟨c,hc'⟩
      ((valueIff d _ _ _).mpr hb) ((valueIff d _ _ _).mpr hc)

private theorem nodeDown {p n x y l : M}
    (h : Node E o.val r.val a.val (fixed.map Subtype.val) p n x y l) :
    ∃ hp hn hx hy hl, Node (sub E S) o r a fixed ⟨p,hp⟩ ⟨n,hn⟩ ⟨x,hx⟩ ⟨y,hy⟩ ⟨l,hl⟩ := by
  obtain ⟨hn,hx,hy,hl,⟨q,hq,hp⟩,f,g⟩ := h
  have d := C.down
  have X := tupleMem C hn hx
  have Y := tupleMem C hn hy
  have L := tupleMem C hn hl
  have Q := pairMem C Y L hq
  refine ⟨pairMem C X Q hp,d _ _ hn o.property,X,Y,L,hn,(finiteIff d _ _ _).mpr hx,
    (finiteIff d _ _ _).mpr hy,(finiteIff d _ _ _).mpr hl,
    ⟨⟨q,Q⟩,pairDown d hq,pairDown d hp⟩,?_,?_⟩
  · intro z hz
    exact (inclIff d _ _).mpr (f z.val (by rw [hz]; rfl))
  · intro i j e b c hb hc
    exact g i.val j.val (edgeUp C e) b.val c.val ((valueIff d _ _ _).mp hb)
      ((valueIff d _ _ _).mp hc)
end

theorem transfer : Expected.transfer.{u} := by
  intro M _ E H S hS o ho r a _ _ fixed _ A R tree
  let _ : Nonempty S := ⟨o⟩
  have C : Common E S o := ⟨zf H,zf hS.2.2,hS.2.1,ho⟩
  have d := C.down
  refine ⟨⟨?_,?_⟩,(AbsoluteTree.absolute E H S hS A R).2.1⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨n,x,y,l,h⟩ := (tree.1 ⟨p,d _ _ hp A.property⟩).mp hp
      exact ⟨n.val,x.val,y.val,l.val,nodeUp C h⟩
    · rintro ⟨n,x,y,l,h⟩
      obtain ⟨hp,hn,hx,hy,hl,h'⟩ := nodeDown C h
      exact (tree.1 ⟨p,hp⟩).mpr ⟨⟨n,hn⟩,⟨x,hx⟩,⟨y,hy⟩,⟨l,hl⟩,h'⟩
  · intro p q
    constructor
    · intro h
      obtain ⟨hp,hq⟩ := valueMem d (f := R) h
      obtain ⟨n,x,y,l,m,u,v,k,hn,hm,e,i,j,b⟩ :=
        (tree.2 ⟨p,hp⟩ ⟨q,hq⟩).mp ((valueIff d _ _ _).mpr h)
      exact ⟨n.val,x.val,y.val,l.val,m.val,u.val,v.val,k.val,nodeUp C hn,nodeUp C hm,e,
        (inclIff d _ _).mp i,(inclIff d _ _).mp j,(inclIff d _ _).mp b⟩
    · rintro ⟨n,x,y,l,m,u,v,k,hn,hm,e,i,j,b⟩
      obtain ⟨hp,N,X,Y,L,h⟩ := nodeDown C hn
      obtain ⟨hq,D,U,V,K,g⟩ := nodeDown C hm
      exact (valueIff d R ⟨p,hp⟩ ⟨q,hq⟩).mp ((tree.2 _ _).mpr
        ⟨⟨n,N⟩,⟨x,X⟩,⟨y,Y⟩,⟨l,L⟩,⟨m,D⟩,⟨u,U⟩,⟨v,V⟩,⟨k,K⟩,h,g,e,
          (inclIff d _ _).mpr i,(inclIff d _ _).mpr j,(inclIff d _ _).mpr b⟩)

open Codes Codes.Grid
open private relationOf graphOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
open private cut indBy restrOn valSub restrOfSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private minimalOfRanking from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.AbsoluteTree

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o r x y a l : M} {α : Type}
local notation "b0" => none
local notation "b1" => some none
local notation "b2" => some (some none)
local notation "b3" => some (some (some none))
local notation "b4" => some (some (some (some none)))
private abbrev up2 (x : α) := some (some x)
private abbrev up3 (x : α) := some (up2 x)
private abbrev up4 (x : α) := some (up3 x)
private abbrev up5 (x : α) := some (up4 x)

private def pairNForm (o i j k : α) :=
  FirstOrder.Language.Formula.relabel ![o,i,j,i,k] (pairingForms .pair)

private theorem pairNReal (v : α → M) (o i j k : α) :
    Core.satisfies E (pairNForm o i j k) v ↔ PairN E (v o) (v i) (v j) (v k) := by
  have eq : v ∘ ![o,i,j,i,k] = ![v o,v i,v j,v i,v k] := by funext b; fin_cases b <;> rfl
  exact (graphLogic E v ![o,i,j,i,k] (pairingForms .pair) (Core.eq o o) (Core.eq o o) o
    (Core.eq none none) (Core.eq none none)).1.trans (by rw [eq]; unfold PairN; rfl)

private def bitForm (o r t n b i j : α) : Form α :=
  Core.bex o (Core.bex (some o) (Core.bex (up2 o) (Core.bex (up3 o) (
    pairNForm (up4 o) (up4 t) (up4 n) b3 ⊓ pairNForm (up4 o) (up4 i) (up4 j) b2 ⊓
    pairNForm (up4 o) (up4 b) b2 b1 ⊓ pairNForm (up4 o) b3 b1 b0 ⊓ Core.mem b0 (up4 r)))))

private theorem bitReal (v : α → M) (o r t n b i j : α) :
    Core.satisfies E (bitForm o r t n b i j) v ↔
      Bit5 E (v o) (v r) (v t) (v n) (v b) (v i) (v j) := by
  simp only [bitForm,sat_bex,sat_inf,pairNReal,memClause,up4,up3,up2,Option.elim,Bit5,and_assoc]

private def entryForm (o r n u v i j : α) : Form α :=
  Core.bex o (bitForm (some o) (some r) b0 (some n) (some n) (some i) (some j) ⊓
    Core.ball (some n) (Core.bex (up2 o) (Core.bex (up3 o) (
      Core.eval (up4 u) b2 b1 ⊓ Core.eval (up4 v) b2 b0 ⊓
      bitForm (up4 o) (up4 r) b3 (up4 n) b2 b1 b0))))

private theorem entryReal (w : α → M) (o r n u v i j : α) :
    Core.satisfies E (entryForm o r n u v i j) w ↔
      Entry E (w o) (w r) (w n) (w u) (w v) (w i) (w j) := by
  simp only [entryForm,sat_bex,sat_inf,bitReal,Core.ball,sat_all,sat_imp,memClause,
    sat_eval,up4,up3,up2,Option.elim,Entry,and_assoc]

private def edgeForm (o r x y i j : α) : Form α :=
  Core.bex o (Core.exist (Core.exist (
    seqForm (up3 o) b2 b1 ⊓ seqForm (up3 o) b2 b0 ⊓
    Core.subset b1 (up3 x) ⊓ Core.subset b0 (up3 y) ⊓
    entryForm (up3 o) (up3 r) b2 b1 b0 (up3 i) (up3 j))))

private theorem subReal (v : α → M) (a b : α) :
    Core.satisfies E (Core.subset a b) v ↔ incl E (v a) (v b) := by
  simp only [Core.subset,Core.ball,sat_all,sat_imp,memClause,Option.elim,incl]

private theorem edgeReal (v : α → M) (o r x y i j : α) :
    Core.satisfies E (edgeForm o r x y i j) v ↔
      Edge E (v o) (v r) (v x) (v y) (v i) (v j) := by
  simp only [edgeForm,sat_bex,sat_ex,sat_inf,entryReal,seqSpec,subReal,Option.elim,
    up3,up2,Edge,Maps,finiteSeq,and_assoc]

private theorem rangeSmall (Z : modelsZF E) (ho : leastInductive E o)
    (g : graphOn E l o) (h : isRange E l a) : CountableIn E o a := by
  let P (z i : M) := graphValue E l i z ∧ ∀ j, E j i → ¬ graphValue E l j z
  let p : Form (Option (Option (Fin 1))) :=
    Core.eval (up2 0) b0 b1 ⊓ Core.ball b0 (Core.eval (up3 0) b0 b2).not
  have real (z i) : instanceRel E p (fun _ => l) z i ↔ P z i := by
    simp only [instanceRel,p,sat_inf,sat_eval,Core.ball,sat_all,sat_imp,sat_not,
      Option.elim,up3,up2,P,memClause]
  have tot (z) (hz : E z a) : ∃! i, P z i := by
    obtain ⟨i,hi⟩ := (h z).mp hz
    obtain ⟨B,hB⟩ := cut Z o (fun j => graphValue E l j z)
      (Core.eval (some 0) none (some 1)) ![l,z] (fun j => sat_eval _ _ _ _)
    obtain ⟨m,hm,k⟩ := (foundationSemantics E).mp (Z _ (by simp [Core.ZF])) B
      ⟨i,(hB i).mpr ⟨(g.1.1 i).mpr ⟨_,hi⟩,hi⟩⟩
    obtain ⟨hm',v⟩ := (hB m).mp hm
    have mn (j) (hj : E j m) (w : graphValue E l j z) : False :=
      k j hj ((hB j).mpr ⟨(g.1.1 j).mpr ⟨_,w⟩,w⟩)
    refine ⟨m,⟨v,mn⟩,?_⟩
    rintro j ⟨w,t⟩
    rcases ((omegaOrder E Z o ho).2 m hm').2.2.2.1 j ((g.1.1 j).mpr ⟨_,w⟩) with e|e|e
    · exact (mn j e w).elim
    · exact e
    · exact (t m e v).elim
  obtain ⟨f,hf,hv⟩ := graphOf Z a P p _ real tot
  refine ⟨f,⟨hf,fun z i w => (g.1.1 i).mpr ⟨z,((hv z i).mp w).2.1⟩⟩,?_⟩
  intro i j k v w
  exact (g.1.2 k ((g.1.1 k).mpr ⟨i,((hv i k).mp v).2.1⟩)).unique
    ((hv i k).mp v).2.1 ((hv j k).mp w).2.1

theorem internalBound : Expected.internalBound.{u} := by
  intro M _ E H o ho r x y _ _
  have Z := zf H
  let p : Form (Option (Option (Fin 4))) := edgeForm (up2 0) (up2 1) (up2 2) (up2 3) b1 b0
  have real (i j) : instanceRel E p ![o,r,x,y] i j ↔ Edge E o r x y i j :=
    edgeReal (fun t : Option (Option (Fin 4)) => t.elim j (fun u => u.elim i ![o,r,x,y]))
      (up2 0) (up2 1) (up2 2) (up2 3) b1 b0
  obtain ⟨R,_,hr⟩ := relationOf Z o o _ _ _ real
  refine ⟨R,hr,?_,?_⟩
  · intro wf
    obtain ⟨f,hf,rank⟩ := Recursion.treeRank E Z o R wf
    obtain ⟨a,ha,_⟩ := existsRange E Z f
    have dom {i z} (v : graphValue E f i z) := (hf.1.1 i).mpr ⟨_,v⟩
    have tr : Core.transSet E a := by
      intro z hz t ht
      obtain ⟨i,v⟩ := (ha z).mp hz
      obtain ⟨B,hB⟩ := cut Z o
        (fun j => ∃ u, graphValue E f j u ∧ E t u)
        (Core.exist (Core.eval (up2 0) b1 b0 ⊓ Core.mem (up2 1) b0)) ![f,t] (by
          intro j
          simp only [sat_ex,sat_inf,sat_eval,memClause,up2,Option.elim]
          rfl)
      obtain ⟨j,hj,mn⟩ := wf B (fun j h => ((hB j).mp h).1)
        ⟨i,(hB i).mpr ⟨dom v,z,v,ht⟩⟩
      obtain ⟨dj,u,w,hu⟩ := (hB j).mp hj
      obtain ⟨k,dk,e,b,vb,hb⟩ := ((rank j dj u w).2.1 t).mp hu
      rcases hb with h|rfl
      · exact (mn k ((hB k).mpr ⟨dk,b,vb,h⟩) e).elim
      · exact (ha _).mpr ⟨k,vb⟩
    have ord := ordOfTransitiveMembers Z tr (by
      intro z hz
      obtain ⟨i,v⟩ := (ha z).mp hz
      exact (rank i (dom v) z v).1.1)
    obtain ⟨i,hi,_⟩ := ho.1.1
    obtain ⟨b,v⟩ := (hf.1.1 i).mp hi
    refine ⟨a,ord,⟨b,(ha _).mpr ⟨i,v⟩⟩,rangeSmall Z ho hf ha,f,
      ⟨hf,fun j z w => (ha z).mpr ⟨j,w⟩⟩,?_⟩
    intro k j e u z w q
    exact (rank j (dom q) z q).2.2 k (dom w) ((hr k j).mpr ⟨dom w,dom q,e⟩) u w
  · rintro ⟨a,ha,_,_,l,⟨g,b⟩,h⟩
    exact minimalOfRanking Z (f := l) ⟨g,fun i _ z v =>
      ⟨ordMember ha (b i z v), fun j _ e t w => h j i ((hr j i).mp e).2.2 t z w v⟩⟩

private def triplePair (E : M → M → Prop) (p x y l : M) :=
  ∃ q, kuratowski E y l q ∧ kuratowski E x q p

private def tripleForm (p x y l : α) : Form α :=
  Core.exist (Core.pair (some y) (some l) b0 ⊓ Core.pair (some x) b0 (some p))

private theorem tripleReal (v : α → M) (p x y l : α) :
    Core.satisfies E (tripleForm p x y l) v ↔ triplePair E (v p) (v x) (v y) (v l) := by
  simp only [tripleForm,sat_ex,sat_inf,sat_pair,Option.elim,triplePair]

private theorem tripleUnique (Z : modelsZF E) {p x y l u v k : M}
    (h : triplePair E p x y l) (g : triplePair E p u v k) : x = u ∧ y = v ∧ l = k := by
  obtain ⟨q,hq,hp⟩ := h
  obtain ⟨b,hb,hp'⟩ := g
  obtain ⟨e,t⟩ := (pairEquality E Z _ _ _ _ _ _ hp hp').mp rfl
  exact ⟨e,(pairEquality E Z _ _ _ _ _ _ hq hb).mp t⟩

private def lowerForm (o r x y l : α) : Form α :=
  Core.univ (Core.univ ((edgeForm (up2 o) (up2 r) (up2 x) (up2 y) b1 b0).imp
    (Core.univ (Core.univ ((Core.eval (up4 l) b3 b1).imp
      ((Core.eval (up4 l) b2 b0).imp (Core.mem b1 b0)))))))

private theorem lowerReal (v : α → M) (o r x y l : α) :
    Core.satisfies E (lowerForm o r x y l) v ↔
    ∀ i j, Edge E (v o) (v r) (v x) (v y) i j →
      ∀ b c, graphValue E (v l) i b → graphValue E (v l) j c → E b c := by
  simp only [lowerForm,sat_all,sat_imp,edgeReal,sat_eval,memClause,Option.elim,up4,up3,up2]

private def fixForm (flag : Bool) (z x : α) : Form α :=
  if flag then Core.subset x z else Core.eq x x

private theorem fixReal (v : α → M) (flag : Bool) (z x : α) :
    Core.satisfies E (fixForm flag z x) v ↔
      ∀ w, (if flag then some (v z) else none) = some w → incl E (v x) w := by
  cases flag <;> simp [fixForm,sat_eq,subReal]

private def nodeForm (flag : Bool) (o r a z p n x y l : α) : Form α :=
  Core.mem n o ⊓ seqForm o n x ⊓ seqForm o n y ⊓ seqForm a n l ⊓
    tripleForm p x y l ⊓ fixForm flag z x ⊓ lowerForm o r x y l

private theorem nodeReal (v : α → M) (flag : Bool) (o r a z p n x y l : α) :
    Core.satisfies E (nodeForm flag o r a z p n x y l) v ↔
    Node E (v o) (v r) (v a) (if flag then some (v z) else none)
      (v p) (v n) (v x) (v y) (v l) := by
  simp only [nodeForm,sat_inf,memClause,seqSpec,tripleReal,fixReal,lowerReal,and_assoc]
  rfl

private def someNode (flag : Bool) (o r a z p : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.exist
    (nodeForm flag (up4 o) (up4 r) (up4 a) (up4 z) (up4 p) b3 b2 b1 b0))))

private def aboveForm (flag : Bool) (o r a z q n x y l : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.exist
    (nodeForm flag (up4 o) (up4 r) (up4 a) (up4 z) (up4 q) b3 b2 b1 b0 ⊓
      Core.mem b3 (up4 n) ⊓ Core.subset b2 (up4 x) ⊓ Core.subset b1 (up4 y) ⊓
      Core.subset b0 (up4 l)))))

private def relForm (flag : Bool) (o r a z p q : α) : Form α :=
  Core.exist (Core.exist (Core.exist (Core.exist
    (nodeForm flag (up4 o) (up4 r) (up4 a) (up4 z) (up4 p) b3 b2 b1 b0 ⊓
     aboveForm flag (up4 o) (up4 r) (up4 a) (up4 z) (up4 q) b3 b2 b1 b0))))

private def Extends (E : M → M → Prop) (o r a : M) (fixed : Option M) (p q : M) :=
  ∃ n x y l m u v k, Node E o r a fixed p n x y l ∧ Node E o r a fixed q m u v k ∧
    E m n ∧ incl E u x ∧ incl E v y ∧ incl E k l

private theorem relReal (v : α → M) (flag : Bool) (o r a z p q : α) :
    Core.satisfies E (relForm flag o r a z p q) v ↔
    Extends E (v o) (v r) (v a) (if flag then some (v z) else none) (v p) (v q) := by
  simp only [relForm,aboveForm,sat_ex,sat_inf,nodeReal,memClause,subReal,Option.elim,
    up4,up3,up2,and_assoc,← exists_and_left,Extends]

private theorem buildTree (Z : modelsZF E) (ho : leastInductive E o) (r a : M)
    (fixed : Option M) : ∃ A R, SearchTree E o r a fixed A R := by
  obtain ⟨flag,z,e⟩ : ∃ (flag : Bool) (z : M), fixed = if flag then some z else none := by
    cases fixed with
    | none => exact ⟨false,o,rfl⟩
    | some z => exact ⟨true,z,rfl⟩
  obtain ⟨X,hX,_⟩ := (finiteSequences E Z o ho o).1
  obtain ⟨L,hL,_⟩ := (finiteSequences E Z o ho a).1
  obtain ⟨Y,hY,_⟩ := existsProduct E Z X L
  obtain ⟨B,hB,_⟩ := existsProduct E Z X Y
  let P (p) := ∃ n x y l, Node E o r a fixed p n x y l
  have bp (p) (h : P p) : E p B := by
    obtain ⟨n,x,y,l,hn,hx,hy,hl,⟨q,hq,hp⟩,_⟩ := h
    exact (hB p).mpr ⟨x,(hX x).mpr ⟨n,hn,hx⟩,q,(hY q).mpr
      ⟨y,(hX y).mpr ⟨n,hn,hy⟩,l,(hL l).mpr ⟨n,hn,hl⟩,hq⟩,hp⟩
  obtain ⟨A,hA⟩ := cut Z B P
    (someNode flag (some 0) (some 1) (some 2) (some 3) none) ![o,r,a,z] (by
      intro p
      simp only [someNode,sat_ex,nodeReal,up4,up3,up2,Option.elim,P,e]
      rfl)
  have nodes (p) : E p A ↔ P p :=
    (hA p).trans ⟨And.right,fun h => ⟨bp p h,h⟩⟩
  obtain ⟨R,_,hR⟩ := relationOf Z A A (Extends E o r a fixed)
    (relForm flag (up2 0) (up2 1) (up2 2) (up2 3) b1 b0) ![o,r,a,z] (by
      intro p q
      rw [e]
      exact relReal _ _ _ _ _ _ _ _)
  refine ⟨A,R,nodes,fun p q => (hR p q).trans ⟨fun h => h.2.2,?_⟩⟩
  intro h
  obtain ⟨n,x,y,l,m,u,v,k,hp,hq,_⟩ := h
  exact ⟨(nodes _).mpr ⟨n,x,y,l,hp⟩,(nodes _).mpr ⟨m,u,v,k,hq⟩,by
    exact ⟨n,x,y,l,m,u,v,k,hp,hq,by assumption⟩⟩

variable {A R f n m i j : M} {fixed : Option M}

private theorem restrictReal (v : α → M) (x n u : α) :
    Core.satisfies E (Core.restriction x n u) v ↔ isRestriction E (v x) (v n) (v u) := by
  simp only [Core.restriction,sat_all,Core.Truth.sat_iff,memClause,sat_inf,sat_bex,sat_ex,
    sat_pair,Option.elim,isRestriction]

private def approx (E : M → M → Prop) (x y l n p : M) :=
  ∃ u v k, isRestriction E x n u ∧ isRestriction E y n v ∧ isRestriction E l n k ∧
    triplePair E p u v k

private theorem approxExists (Z : modelsZF E) (x y l n : M) : ∃! p, approx E x y l n p := by
  obtain ⟨u,hu,U⟩ := existsRestriction E Z x n
  obtain ⟨v,hv,V⟩ := existsRestriction E Z y n
  obtain ⟨k,hk,K⟩ := existsRestriction E Z l n
  obtain ⟨q,hq,Q⟩ := pairExists E Z v k
  obtain ⟨p,hp,P⟩ := pairExists E Z u q
  refine ⟨p,⟨u,v,k,hu,hv,hk,q,hq,hp⟩,?_⟩
  rintro b ⟨u',v',k',hu',hv',hk',q',hq',hp'⟩
  obtain rfl := U _ hu'
  obtain rfl := V _ hv'
  obtain rfl := K _ hk'
  obtain rfl := Q _ hq'
  exact P b hp'

omit [Nonempty M] in
private theorem monoRestr {x u v : M} (h : isRestriction E x n u) (k : isRestriction E x m v)
    (e : incl E n m) : incl E u v := by
  intro b hb
  obtain ⟨t,i,hi,z,w⟩ := (h b).mp hb
  exact (k b).mpr ⟨t,i,e _ hi,z,w⟩

private theorem restrictMaps {b u : M} (Z : modelsZF E) (ho : leastInductive E o)
    (h : Maps E x o b) (hn : E n o) (k : isRestriction E x n u) : Maps E u n b :=
  ⟨restrOn Z h.1 ((omegaOrder _ Z _ ho).1 n hn) k,
    fun i z v => h.2 i z (valSub (fun t ht => ((k t).mp ht).1) v)⟩

private theorem witnessBranch (Z : modelsZF E) (ho : leastInductive E o)
    (tree : SearchTree E o r a fixed A R) (w : Witness E o r a fixed) :
    ∃ f, AbsoluteTree.Branch E A R f := by
  obtain ⟨x,y,l,hx,hy,hfixed,hl,d⟩ := w
  let p : Form (Option (Option (Fin 3))) :=
    Core.exist (Core.exist (Core.exist (
      Core.restriction (up5 0) b4 b2 ⊓ Core.restriction (up5 1) b4 b1 ⊓
      Core.restriction (up5 2) b4 b0 ⊓ tripleForm b3 b2 b1 b0)))
  have real (i t) : instanceRel E p ![x,y,l] i t ↔ approx E x y l i t := by
    simp only [instanceRel,p,sat_ex,sat_inf,restrictReal,tripleReal,up5,up4,up3,up2,
      Option.elim,approx,and_assoc]
    rfl
  obtain ⟨f,hf,hv⟩ := graphOf Z o _ _ _ real (fun n _ => approxExists Z x y l n)
  have node {n p u v k} (hn : E n o) (hu : isRestriction E x n u)
      (hw : isRestriction E y n v) (hk : isRestriction E l n k) (t : triplePair E p u v k) :
      Node E o r a fixed p n u v k := by
    refine ⟨hn,restrictMaps Z ho hx hn hu,restrictMaps Z ho hy hn hw,
      restrictMaps Z ho hl hn hk,t,?_,?_⟩
    · intro z hz
      rw [← hfixed z hz]
      exact fun i hi => ((hu i).mp hi).1
    · rintro i j ⟨m,hm,s,b,hs,hb,e,g,h⟩ t z ht hz
      have sub : incl E k l := fun i hi => ((hk i).mp hi).1
      exact d i j ⟨m,hm,s,b,hs,hb,fun i hi => ((hu i).mp (e _ hi)).1,
        fun i hi => ((hw i).mp (g _ hi)).1,h⟩ t z (valSub sub ht) (valSub sub hz)
  refine ⟨f,o,ho,hf,?_⟩
  intro n hn
  obtain ⟨m,hm,s⟩ := ho.1.2 n hn
  obtain ⟨b,hb⟩ := (hf.1.1 n).mp hn
  obtain ⟨c,hc⟩ := (hf.1.1 m).mp hm
  obtain ⟨u,v,k,hu,hv',hk,t⟩ := ((hv _ _).mp hb).2
  obtain ⟨u',v',k',hu',hw',hk',t'⟩ := ((hv _ _).mp hc).2
  have e : incl E n m := fun i hi => (s i).mpr (.inl hi)
  have N := node hn hu hv' hk t
  have D := node hm hu' hw' hk' t'
  exact ⟨m,hm,s,b,(tree.1 b).mpr ⟨_,_,_,_,N⟩,c,(tree.1 c).mpr ⟨_,_,_,_,D⟩,hb,hc,
    (tree.2 c b).mpr ⟨_,_,_,_,_,_,_,_,D,N,(s n).mpr (.inr rfl),
      monoRestr hu hu' e,monoRestr hv' hw' e,monoRestr hk hk' e⟩⟩

private def Stage (E : M → M → Prop) (o f i n x y l : M) :=
  Maps E x n o ∧ ∃ p, graphValue E f i p ∧ triplePair E p x y l

private def stageForm (o f i n x y l : α) : Form α :=
  seqForm o n x ⊓ Core.exist (Core.eval (some f) (some i) b0 ⊓
    tripleForm b0 (some x) (some y) (some l))

private theorem stageReal (v : α → M) (o f i n x y l : α) :
    Core.satisfies E (stageForm o f i n x y l) v ↔ Stage E (v o) (v f) (v i)
      (v n) (v x) (v y) (v l) := by
  simp only [stageForm,sat_inf,sat_ex,seqSpec,sat_eval,tripleReal,Option.elim]
  rfl

private structure Run (E : M → M → Prop) (o r a : M) (fixed : Option M) (f : M) : Prop where
  zf : modelsZF E
  omega : leastInductive E o
  graph : graphOn E f o
  step : ∀ i, E i o → ∃ j, E j o ∧ nextSet E i j ∧ ∃ p q,
    graphValue E f i p ∧ graphValue E f j q ∧ Extends E o r a fixed q p

private theorem stageUnique (Z : modelsZF E) (g : graphOn E f o)
    {u v k : M} (h : Stage E o f i n x y l) (t : Stage E o f i m u v k) :
    n = m ∧ x = u ∧ y = v ∧ l = k := by
  obtain ⟨hx,p,hp,w⟩ := h
  obtain ⟨hu,q,hq,b⟩ := t
  obtain rfl := (g.1.2 i ((g.1.1 i).mpr ⟨_,hp⟩)).unique hp hq
  obtain ⟨rfl,rfl,rfl⟩ := tripleUnique Z w b
  exact ⟨(extensionalitySemantics E).mp (Z _ (by simp [Core.ZF])) n m
    (fun i => (hx.1.1.1 i).trans (hu.1.1.1 i).symm),rfl,rfl,rfl⟩

private theorem stageNode (C : Run E o r a fixed f) (h : Stage E o f i n x y l) :
    ∃ p, Node E o r a fixed p n x y l := by
  obtain ⟨p,hp,_⟩ := h.2
  obtain ⟨_,_,_,b,_,hb,_,_,_,_,_,d,u,v,k,_,hd,_⟩ :=
    C.step i ((C.graph.1.1 i).mpr ⟨p,hp⟩)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := stageUnique C.zf C.graph h
    (show Stage E o f i d u v k from ⟨hd.2.1,b,hb,hd.2.2.2.2.1⟩)
  exact ⟨b,hd⟩

private theorem hasStage (C : Run E o r a fixed f) (hi : E i o) :
    ∃ n x y l, Stage E o f i n x y l := by
  obtain ⟨_,_,_,b,_,hb,_,_,_,_,_,d,u,v,k,_,hd,_⟩ := C.step i hi
  exact ⟨d,u,v,k,hd.2.1,b,hb,hd.2.2.2.2.1⟩

private def Progress (E : M → M → Prop) (o f i x y l j : M) :=
  ∃ n u v k, Stage E o f j n u v k ∧ incl E j n ∧
    (E i j → incl E x u ∧ incl E y v ∧ incl E l k)

private theorem progress (C : Run E o r a fixed f) (h : Stage E o f i n x y l) :
    ∀ j, E j o → Progress E o f i x y l j := by
  let p : Form (Option (Fin 6)) := Core.exist (Core.exist (Core.exist (Core.exist (
    stageForm (up5 0) (up5 1) b4 b3 b2 b1 b0 ⊓ Core.subset b4 b3 ⊓
    (Core.mem (up5 2) b4).imp (Core.subset (up5 3) b2 ⊓ Core.subset (up5 4) b1 ⊓
      Core.subset (up5 5) b0)))))
  refine indBy C.zf C.omega (Progress E o f i x y l) p ![o,f,i,x,y,l] ?_ ?_ ?_
  · intro j
    simp only [p,sat_ex,sat_inf,sat_imp,stageReal,subReal,memClause,Option.elim,
      up5,up4,up3,up2,Progress,and_assoc]
    rfl
  · intro z hz
    obtain ⟨w,hw,v⟩ := C.omega.1.1
    have e := (extensionalitySemantics E).mp (C.zf _ (by simp [Core.ZF])) z w
      (fun t => iff_of_false (hz t) (v t))
    obtain ⟨m,u,b,k,t⟩ := hasStage C (e.symm ▸ hw : E z o)
    exact ⟨m,u,b,k,t,fun a ha => (hz a ha).elim,fun hi => (hz i hi).elim⟩
  · rintro j s hj hs ⟨m,u,v,k,t,le,ih⟩
    obtain ⟨d,hd,sd,p,q,hp,hq,b,X,Y,L,c,U,V,K,hb,hc,cb,ux,vy,kl⟩ := C.step j hj
    obtain rfl := (extensionalitySemantics E).mp (C.zf _ (by simp [Core.ZF])) s d
      (fun w => (hs w).trans (sd w).symm)
    obtain ⟨rfl,rfl,rfl,rfl⟩ := stageUnique C.zf C.graph t
      (show Stage E o f j c U V K from ⟨hc.2.1,p,hp,hc.2.2.2.2.1⟩)
    have ord := omegaOrder E C.zf o C.omega
    refine ⟨b,X,Y,L,⟨hb.2.1,q,hq,hb.2.2.2.2.1⟩,?_,?_⟩
    · have jb : E j b := by
        rcases (ord.2 m hc.1).2.2.2.1 j hj with jm|jm|mj
        · exact (ord.2 b hb.1).1 _ cb _ jm
        · exact jm.symm ▸ cb
        · exact ((ord.2 m hc.1).2.1 (le m mj)).elim
      intro w hw
      rcases (hs w).mp hw with e|rfl
      · exact (ord.2 b hb.1).1 _ jb _ e
      · exact jb
    · intro e
      rcases (hs i).mp e with e|rfl
      · obtain ⟨a₁,a₂,a₃⟩ := ih e
        exact ⟨fun w hw => ux w (a₁ _ hw),fun w hw => vy w (a₂ _ hw),
          fun w hw => kl w (a₃ _ hw)⟩
      · obtain ⟨rfl,rfl,rfl,rfl⟩ := stageUnique C.zf C.graph h t
        exact ⟨ux,vy,kl⟩

private theorem containsStage (C : Run E o r a fixed f) (hj : E j o) :
    ∃ n x y l, Stage E o f j n x y l ∧ incl E j n := by
  obtain ⟨_,_,_,_,h⟩ := hasStage C hj
  obtain ⟨n,x,y,l,s,e,_⟩ := progress C h j hj
  exact ⟨n,x,y,l,s,e⟩

private theorem increasing (C : Run E o r a fixed f) {u v k : M}
    (h : Stage E o f i n x y l) (t : Stage E o f j m u v k) (e : E i j) :
    incl E x u ∧ incl E y v ∧ incl E l k := by
  obtain ⟨p,hp,_⟩ := t.2
  obtain ⟨b,X,Y,L,g,_,w⟩ := progress C h j ((C.graph.1.1 j).mpr ⟨_,hp⟩)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := stageUnique C.zf C.graph t g
  exact w e

private def coord {α : Type*} (c : Fin 3) (x y l : α) := ![x,y,l] c

private theorem coordIncl (C : Run E o r a fixed f) {u v k : M}
    (h : Stage E o f i n x y l) (t : Stage E o f j m u v k) (e : E i j)
    (c : Fin 3) : incl E (coord c x y l) (coord c u v k) := by
  obtain ⟨a,b,d⟩ := increasing C h t e
  fin_cases c
  · exact a
  · exact b
  · exact d

private theorem coordMaps (C : Run E o r a fixed f) (h : Stage E o f i n x y l)
    (c : Fin 3) : Maps E (coord c x y l) n (coord c o o a) := by
  obtain ⟨p,_,hx,hy,hl,_⟩ := stageNode C h
  fin_cases c
  · exact hx
  · exact hy
  · exact hl

private def ReadAt (E : M → M → Prop) (o f : M) (c : Fin 3) (b d : M) :=
  ∃ i n x y l, Stage E o f i n x y l ∧ graphValue E (coord c x y l) b d

private theorem readUnique (C : Run E o r a fixed f) (c : Fin 3) {b d t : M}
    (h : ReadAt E o f c b d) (g : ReadAt E o f c b t) : d = t := by
  obtain ⟨i,n,x,y,l,s,w⟩ := h
  obtain ⟨j,m,u,v,k,q,z⟩ := g
  have G := (coordMaps C s c).1
  have D := (coordMaps C q c).1
  obtain ⟨_,hi,_⟩ := s.2
  obtain ⟨_,hj,_⟩ := q.2
  rcases ((omegaOrder E C.zf o C.omega).2 i ((C.graph.1.1 i).mpr ⟨_,hi⟩)).2.2.2.1 j
      ((C.graph.1.1 j).mpr ⟨_,hj⟩) with ji|ji|ij
  · exact (G.1.2 b ((G.1.1 b).mpr ⟨_,w⟩)).unique w (valSub (coordIncl C q s ji c) z)
  · subst j
    obtain ⟨rfl,rfl,rfl,rfl⟩ := stageUnique C.zf C.graph s q
    exact (G.1.2 b ((G.1.1 b).mpr ⟨_,w⟩)).unique w z
  · exact (D.1.2 b ((D.1.1 b).mpr ⟨_,z⟩)).unique (valSub (coordIncl C s q ij c) w) z

private theorem collect (C : Run E o r a fixed f) (c : Fin 3) :
    ∃ g, Maps E g o (coord c o o a) ∧
      ∀ i n x y l, Stage E o f i n x y l → incl E (coord c x y l) g := by
  let p : Form (Option (Option (Fin 2))) :=
    Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (
      stageForm (up5 (up2 0)) (up5 (up2 1)) b4 b3 b2 b1 b0 ⊓
      Core.eval (coord c b2 b1 b0) (up5 b1) (up5 b0))))))
  have real (b d) : instanceRel E p ![o,f] b d ↔ ReadAt E o f c b d := by
    fin_cases c <;> simp only [instanceRel,p,sat_ex,sat_inf,stageReal,sat_eval,ReadAt] <;> rfl
  have total (b) (hb : E b o) : ∃! d, ReadAt E o f c b d := by
    obtain ⟨j,hj,s⟩ := C.omega.1.2 b hb
    obtain ⟨n,x,y,l,h,e⟩ := containsStage C hj
    obtain ⟨d,w⟩ := ((coordMaps C h c).1.1.1 b).mp (e _ ((s b).mpr (.inr rfl)))
    have r : ReadAt E o f c b d := ⟨j,n,x,y,l,h,w⟩
    exact ⟨d,r,fun _ g => readUnique C c g r⟩
  obtain ⟨g,hg,v⟩ := graphOf C.zf o _ _ _ real total
  refine ⟨g,⟨hg,?_⟩,?_⟩
  · intro b d h
    obtain ⟨_,_,_,_,_,_,s,w⟩ := (v b d).mp h
    exact (coordMaps C s c).2 b d w
  · intro i n x y l s t ht
    obtain ⟨b,hb,d,p⟩ := (coordMaps C s c).1.2 t ht
    obtain ⟨_,hn,_⟩ := stageNode C s
    obtain ⟨u,hu,q⟩ := (v b d).mpr ⟨(omegaOrder E C.zf o C.omega).1 n hn b hb,
      i,n,x,y,l,s,t,ht,p⟩
    exact (pairExists E C.zf b d).unique q p ▸ hu

private theorem commonBound (Z : modelsZF E) (ho : leastInductive E o)
    (hi : E i o) (hj : E j o) : ∃ b, E b o ∧ E i b ∧ E j b := by
  rcases ((omegaOrder E Z o ho).2 i hi).2.2.2.1 j hj with ji|ji|ij
  · obtain ⟨b,hb,s⟩ := ho.1.2 i hi
    exact ⟨b,hb,(s i).mpr (.inr rfl),(s j).mpr (.inl ji)⟩
  · obtain ⟨b,hb,s⟩ := ho.1.2 i hi
    exact ⟨b,hb,(s i).mpr (.inr rfl),(s j).mpr (.inr ji)⟩
  · obtain ⟨b,hb,s⟩ := ho.1.2 j hj
    exact ⟨b,hb,(s i).mpr (.inl ij),(s j).mpr (.inr rfl)⟩

private theorem overlap (Z : modelsZF E) {u v : M} (g : graphOn E x o)
    (hu : graphOn E u n) (hv : graphOn E v m) (iu : incl E u x) (iv : incl E v x)
    (h : incl E n m) : incl E u v :=
  monoRestr (restrOfSub Z g hu iu) (restrOfSub Z g hv iv) h

private theorem runWitness (C : Run E o r a fixed f)
    (fix : ∀ z, fixed = some z → Maps E z o o) : Witness E o r a fixed := by
  obtain ⟨x,gx,X⟩ := collect C 0
  obtain ⟨y,gy,Y⟩ := collect C 1
  obtain ⟨l,gl,L⟩ := collect C 2
  refine ⟨x,y,l,gx,gy,?_,gl,?_⟩
  · intro z hz
    have gz := (fix z hz).1
    have sub : incl E x z := by
      intro w hw
      obtain ⟨i,hi,b,t⟩ := gx.1.2 w hw
      obtain ⟨j,hj,s⟩ := C.omega.1.2 i hi
      obtain ⟨m,u,v,k,h,e⟩ := containsStage C hj
      obtain ⟨p,_,hu,_,_,_,a,_⟩ := stageNode C h
      have d := restrOfSub C.zf gx.1 hu.1 (X _ _ _ _ _ h)
      exact a z hz w ((d w).mpr ⟨hw,i,e _ ((s i).mpr (.inr rfl)),b,t⟩)
    exact (extensionalitySemantics E).mp (C.zf _ (by simp [Core.ZF])) x z fun t =>
      ⟨sub t,fun h => (restrOfSub C.zf gz gx.1 sub t).mpr ⟨h,gz.2 t h⟩⟩
  · rintro i j ⟨n,hn,s,t,hs,ht,is',it,d⟩ u v hu hv
    have hi := (gl.1.1.1 i).mpr ⟨u,hu⟩
    have hj := (gl.1.1.1 j).mpr ⟨v,hv⟩
    obtain ⟨m,hm,im,jm⟩ := commonBound C.zf C.omega hi hj
    obtain ⟨p,hp,mp,np⟩ := commonBound C.zf C.omega hm hn
    obtain ⟨k,U,V,W,h,le⟩ := containsStage C hp
    obtain ⟨_,hk,hU,hV,hW,_,_,test⟩ := stageNode C h
    have tr := ((omegaOrder E C.zf o C.omega).2 k hk).1
    have bound := tr m (le _ mp)
    have ek := tr n (le _ np)
    have e : Edge E o r U V i j :=
      ⟨n,hn,s,t,hs,ht,overlap C.zf gx.1 hs.1 hU.1 is' (X _ _ _ _ _ h) ek,
        overlap C.zf gy.1 ht.1 hV.1 it (Y _ _ _ _ _ h) ek,d⟩
    have lw := restrOfSub C.zf gl.1 hW.1 (L _ _ _ _ _ h)
    apply test i j e u v
    · obtain ⟨z,hz,eq⟩ := hu
      exact ⟨z,(lw z).mpr ⟨hz,i,bound _ im,u,eq⟩,eq⟩
    · obtain ⟨z,hz,eq⟩ := hv
      exact ⟨z,(lw z).mpr ⟨hz,j,bound _ jm,v,eq⟩,eq⟩

theorem internalSearch : Expected.internalSearch.{u} := by
  intro M _ E H o ho r a _ _ fixed fix
  have Z := zf H
  refine ⟨buildTree Z ho r a fixed,fun A R tree => ⟨?_,witnessBranch Z ho tree⟩⟩
  rintro ⟨f,w,hw,hf,step⟩
  have e : w = o := (extensionalitySemantics E).mp (Z _ (by simp [Core.ZF])) w o
    (fun t => ⟨hw.2 _ ho.1 t,ho.2 _ hw.1 t⟩)
  subst w
  apply runWitness (f := f) _ fix
  refine ⟨Z,ho,hf,?_⟩
  intro i hi
  obtain ⟨j,hj,s,p,_,q,_,hp,hq,t⟩ := step i hi
  exact ⟨j,hj,s,p,q,hp,hq,(tree.2 _ _).mp t⟩


theorem relative : Expected.relative := by
  refine ⟨TreeNormalForm.single.1,?_⟩
  intro z A
  constructor
  · rintro ⟨P,h,e⟩
    obtain ⟨d,w⟩ := TreeNormalForm.single.2.2 z _ h
    refine ⟨d,fun x => (e x).trans (exists_congr fun y => ?_)⟩
    exact not_not.symm.trans (not_congr (w Fin.elim0 ![y,x]))
  · rintro ⟨d,e⟩
    refine (effective _ _).mpr ⟨family z 2 (fun _ => d) num,
      recursive z 2 (Primrec.const d) (numPR 0),fun x => (e x).trans (exists_congr fun y => ?_)⟩
    rw [noPath_iff,projectEq]

private def Comparison (T : Test) (x y : Baire) (i j : ℕ) :=
  ∃ s ∈ sectionSet T x y, ∃ t ∈ sectionSet T x y,
    List.IsPrefix s t ∧ s.length < t.length ∧ i = code t ∧ j = code s

private def tag (x y : Baire) (n : ℕ) :=
  Nat.pair (code (initial x n)) (code (initial y n))

private def Mark (T : Test) (k n b i j : ℕ) :=
  ∃ x y, tag x y n = k ∧
    ((b = n ∧ ∃ s ∈ sectionSet T x y, ∃ t ∈ sectionSet T x y,
      List.IsPrefix s t ∧ s.length < t.length ∧ t.length = n ∧ i = code t ∧ j = code s) ∨
     (b < n ∧ i = x b ∧ j = y b))

private def marks (T : Test) : Set ℕ :=
  {z | ∃ k n b i j, z = address5 k n b i j ∧ Mark T k n b i j}

private theorem mark_iff (T : Test) (k n b i j : ℕ) :
    address5 k n b i j ∈ marks T ↔ Mark T k n b i j := by
  constructor
  · rintro ⟨u,v,w,p,q,e,h⟩
    simp only [address5,Nat.pair_eq_pair] at e
    rcases e with ⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩
    exact h
  · exact fun h => ⟨_,_,_,_,_,rfl,h⟩

private theorem trigger_iff (T : Test) (x y : Baire) (i j : ℕ) :
    Triggered (marks T) x y i j ↔ Comparison T x y i j := by
  simp only [Triggered,mark_iff]
  constructor
  · rintro ⟨n,k,⟨u,v,rfl,h⟩,digits⟩
    obtain ⟨_,s,hs,t,ht,p,l,e,rfl,rfl⟩ := h.resolve_right (fun w => lt_irrefl _ w.1)
    have sameDigits (b) (hb : b < n) : x b = u b ∧ y b = v b := by
      obtain ⟨u',v',eq,h'⟩ := digits b hb
      obtain ⟨_,a,d⟩ := h'.resolve_left (fun w => hb.ne w.1)
      obtain ⟨ex,ey⟩ := Nat.pair_eq_pair.mp eq
      exact ⟨a.trans (same.mp (codeInj ex) b hb),d.trans (same.mp (codeInj ey) b hb)⟩
    have mem (w : Word ℕ) (hw : w.length ≤ n) := (synchronous T x y).2 w u v
      (same.mpr fun b hb => (sameDigits b (hb.trans_le hw)).1)
      (same.mpr fun b hb => (sameDigits b (hb.trans_le hw)).2)
    exact ⟨s,(mem s (by omega)).mpr hs,t,(mem t e.le).mpr ht,p,l,rfl,rfl⟩
  · rintro ⟨s,hs,t,ht,p,l,rfl,rfl⟩
    exact ⟨t.length,tag x y t.length,⟨x,y,rfl,.inl ⟨rfl,s,hs,t,ht,p,l,rfl,rfl,rfl⟩⟩,
      fun b hb => ⟨x,y,rfl,.inr ⟨hb,rfl,rfl⟩⟩⟩

private theorem marksWF (T : Test) (x y : Baire) :
    NoPath T x y ↔ WellFounded (Triggered (marks T) x y) := by
  constructor
  · intro h
    obtain ⟨a,_,_,l,d⟩ := (bound T x y).mp h
    apply (InvImage.wf l (wellFounded_lt : WellFounded ((· < ·) : Label a → Label a → Prop))).mono
    intro i j e
    obtain ⟨s,hs,t,ht,p,k,rfl,rfl⟩ := (trigger_iff T x y i j).mp e
    exact d _ hs _ ht p k
  · rintro h ⟨w,hw⟩
    exact (wellFounded_iff_isEmpty_descending_chain.mp h).false
      ⟨fun n => code (initial w n),fun n => (trigger_iff T x y _ _).mpr
        ⟨_,hw n,_,hw (n+1),pref _ (Nat.le_succ _),by simp [initial],rfl,rfl⟩⟩

theorem encode : Expected.encode := fun T =>
  ⟨marks T,fun x y => ⟨trigger_iff T x y,marksWF T x y⟩⟩

private theorem openStep (d : Set ℕ) (k : ℕ) :
    IsOpen {p : Space | Triggered d p.1.1 p.1.2 (p.2 (k+1)) (p.2 k)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨⟨x,y⟩,w⟩ ⟨n,t,h,g⟩
  have cyl (v : Baire) m := (PiNat.isOpen_cylinder (fun _ => ℕ) v m).mem_nhds
    (PiNat.self_mem_cylinder v m)
  apply mem_nhds_prod_iff.mpr
  refine ⟨_,mem_nhds_prod_iff.mpr ⟨_,cyl x n,_,cyl y n,Set.Subset.rfl⟩,_,cyl w (k+2),?_⟩
  rintro ⟨⟨u,v⟩,z⟩ ⟨⟨hu,hv⟩,hz⟩
  dsimp only at hu hv hz
  refine ⟨n,t,?_,?_⟩
  · change address5 t n n (z (k+1)) (z k) ∈ d
    rw [PiNat.mem_cylinder_iff.mp hz (k+1) (by omega),PiNat.mem_cylinder_iff.mp hz k (by omega)]
    exact h
  · intro b hb
    change address5 t n b (u b) (v b) ∈ d
    rw [PiNat.mem_cylinder_iff.mp hu b hb,PiNat.mem_cylinder_iff.mp hv b hb]
    exact g b hb

set_option synthInstance.maxSize 2048 in
theorem decode : Expected.decode := by
  intro d
  let B : Set (Baire × Baire) := {p | WellFounded (Triggered d p.1 p.2)}
  let F : Set Space := ⋂ k, {p | Triggered d p.1.1 p.1.2 (p.2 (k+1)) (p.2 k)}
  refine (Projective.sigma_succ 1 _).mpr ⟨B,?_,Set.ext fun x => (project_fst B x).symm⟩
  change Analytic.analytic Bᶜ
  suffices h : Bᶜ = Prod.fst '' F by
    rw [h]
    exact C02_01.analytic_projection (C02_01.analytic_of_borel
      (MeasurableSet.iInter (fun k => (openStep d k).measurableSet)))
  ext p
  rw [project_fst]
  change ¬ WellFounded (Triggered d p.1 p.2) ↔ _
  rw [wellFounded_iff_isEmpty_descending_chain,not_isEmpty_iff]
  simp only [F,Set.mem_iInter,Set.mem_ofPred_eq]
  exact ⟨fun ⟨w⟩ => ⟨w.val,w.property⟩,fun ⟨w,h⟩ => ⟨⟨w,h⟩⟩⟩

private theorem bitNum (D : Codes.Machine E o) (h : D.Laws) (rep : D.represents canonical)
    (r : M) (t n b i j : ℕ) :
    Bit5 E o r (D.ops.num t).val (D.ops.num n).val (D.ops.num b).val
      (D.ops.num i).val (D.ops.num j).val ↔ E (D.ops.num (address5 t n b i j)).val r := by
  have pn (x y : ℕ) (z : M) :
      PairN E o (D.ops.num x).val (D.ops.num y).val z ↔
      z = (D.ops.num (Nat.pair x y)).val := by
    rw [← h.standardPair]
    unfold PairN
    exact rep .pair (D.ops.num x) (D.ops.num y) (D.ops.num x) z
  constructor
  · rintro ⟨p,_,q,_,s,_,z,_,hp,hq,hs,hz,e⟩
    obtain rfl := (pn _ _ _).mp hp
    obtain rfl := (pn _ _ _).mp hq
    obtain rfl := (pn _ _ _).mp hs
    obtain rfl := (pn _ _ _).mp hz
    exact e
  · intro e
    let a := D.ops.num (Nat.pair t n)
    let c := D.ops.num (Nat.pair i j)
    let w := D.ops.num (Nat.pair b (Nat.pair i j))
    let z := D.ops.num (address5 t n b i j)
    exact ⟨a.val,a.property,c.val,c.property,w.val,w.property,z.val,z.property,
      (pn t n _).mpr rfl,(pn i j _).mpr rfl,(pn b (Nat.pair i j) _).mpr rfl,
      (pn (Nat.pair t n) (Nat.pair b (Nat.pair i j)) _).mpr rfl,e⟩

theorem agreement : Expected.agreement.{u} := by
  intro M _ E H o ho D h rep onto r X Y hx hy x y dx dy i j
  have Z := zf H
  let η (n : ℕ) := (D.ops.num n).val
  have cover (z : M) (hz : E z o) : ∃ n, η n = z := by
    obtain ⟨n,e⟩ := onto ⟨z,hz⟩
    exact ⟨n,congrArg Subtype.val e⟩
  have hn (n) : E (η n) o := (D.ops.num n).property
  have tr := (omegaOrder E Z o ho).1
  have bit := bitNum D h rep r
  constructor
  · rintro ⟨N,hN,u,v,_,_,iu,iv,t,ht,b,g⟩
    obtain ⟨n,rfl⟩ := cover N hN
    obtain ⟨k,rfl⟩ := cover t ht
    refine ⟨n,k,(bit k n n i j).mp b,?_⟩
    intro a ha
    obtain ⟨p,_,q,_,w,z,c⟩ := g (η a) ((h.lt_num a n).mpr ha)
    obtain rfl := (hx.1.1.2 _ (hn a)).unique (dx a) (valSub iu w)
    obtain rfl := (hy.1.1.2 _ (hn a)).unique (dy a) (valSub iv z)
    exact (bit k n a (x a) (y a)).mp c
  · rintro ⟨n,k,b,g⟩
    obtain ⟨u,hu,_⟩ := existsRestriction E Z X (η n)
    obtain ⟨v,hv,_⟩ := existsRestriction E Z Y (η n)
    refine ⟨η n,hn n,u,v,restrictMaps Z ho hx (hn n) hu,restrictMaps Z ho hy (hn n) hv,
      fun z hz => ((hu z).mp hz).1,fun z hz => ((hv z).mp hz).1,η k,hn k,
      (bit k n n i j).mpr b,?_⟩
    intro z hz
    obtain ⟨a,rfl⟩ := cover z (tr _ (hn n) _ hz)
    refine ⟨η (x a),hn _,η (y a),hn _,?_,?_,
      (bit k n a (x a) (y a)).mpr (g a ((h.lt_num a n).mp hz))⟩
    · obtain ⟨p,hp,t⟩ := dx a
      exact ⟨p,(hu p).mpr ⟨hp,_,hz,_,t⟩,t⟩
    · obtain ⟨p,hp,t⟩ := dy a
      exact ⟨p,(hv p).mpr ⟨hp,_,hz,_,t⟩,t⟩

open private evenBit from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm

private theorem queryCode {z : Lightface.Base} {d : Set ℕ} (h : Oracle.turingLE d (oracle z))
    {m r : ℕ} {f : Numbers m × Reals r → ℕ} (p : C (ctx z m r) f) :
    C05_02.Test (ctx z m r) (fun a => f a ∈ d) := by
  obtain ⟨e,he⟩ := h
  have q : C (ctx z m r).more (fun a => Oracle.characteristic (oracle z) a.2) := by
    apply ((C.last _).map Primrec.nat_double).query.eq
    intro a
    simp only [Env.more,ctx,inputOracle,Oracle.characteristic,evenBit]
  apply ((C.const _ e).simulate (Y := fun _ => oracle z) p q (fun a => he (f a))).eq
  intro a
  simp [C05_01.truth,Oracle.characteristic,Oracle.bit]

private theorem digitTest {z : Lightface.Base} {d : Set ℕ} (h : Oracle.turingLE d (oracle z))
    {m r : ℕ} {t n b i j : Numbers m × Reals r → ℕ}
    (ht : C (ctx z m r) t) (hn : C (ctx z m r) n) (hb : C (ctx z m r) b)
    (hi : C (ctx z m r) i) (hj : C (ctx z m r) j) :
    C05_02.Test (ctx z m r) (fun a => address5 (t a) (n a) (b a) (i a) (j a) ∈ d) :=
  queryCode h ((ht.bin hn Primrec₂.natPair).bin
    (hb.bin (hi.bin hj Primrec₂.natPair) Primrec₂.natPair) Primrec₂.natPair)

private theorem arithChain {z : Lightface.Base} {d : Set ℕ} (h : Oracle.turingLE d (oracle z)) :
    Arithmetic (m := 0) (r := 3) z (fun _ x => ∀ i,
      Triggered d (x 2) (x 1) (x 0 (i+1)) (x 0 i)) := by
  let P : Lightface.Relation 3 3 := fun a x =>
    address5 (a 0) (a 1) (a 1) (x 0 (a 2 + 1)) (x 0 (a 2)) ∈ d
  let Q : Lightface.Relation 4 3 := fun a x => a 0 < a 2 →
    address5 (a 1) (a 2) (a 0) (x 2 (a 0)) (x 1 (a 0)) ∈ d
  have p : Arithmetic z P := by
    let E := ctx z 3 3
    obtain ⟨t,b⟩ := C.splitNum (a := Prod.fst) (C.input E)
    obtain ⟨n,b⟩ := C.splitNum b
    have i := (C.splitNum b).1
    exact C05_02.testArith (digitTest h t n n
      ((parts z 3 3 0).atIndex (i.map Primrec.succ)) ((parts z 3 3 0).atIndex i))
  have q : Arithmetic z Q := by
    let E := ctx z 4 3
    obtain ⟨b,u⟩ := C.splitNum (a := Prod.fst) (C.input E)
    obtain ⟨t,u⟩ := C.splitNum u
    have n := (C.splitNum u).1
    have lt : C05_02.Test E (fun a => a.1 0 < a.1 2) := by
      exact b.bin n (u := fun x y => C05_01.truth (x < y)) (truthPR (Primrec.nat_lt.comp .fst .snd))
    exact C05_02.testArith (lt.imp (digitTest h t n b
      ((parts z 4 3 2).atIndex b) ((parts z 4 3 1).atIndex b)))
  exact allArith (Arith.ex (Arith.ex (Arith.conj p (allArith q))))

private theorem piSection {z : Lightface.Base} {d : Set ℕ} (h : Oracle.turingLE d (oracle z)) :
    Pi11 (m := 0) (r := 2) z (fun _ x => WellFounded (Triggered d (x 1) (x 0))) := by
  refine ⟨_,arithChain h,fun a x => ?_⟩
  change ¬ WellFounded (Triggered d (x 1) (x 0)) ↔ ∃ w : Baire,
    ∀ i, Triggered d (x 1) (x 0) (w (i+1)) (w i)
  rw [wellFounded_iff_isEmpty_descending_chain,not_isEmpty_iff]
  exact ⟨fun ⟨w⟩ => ⟨w.val,w.property⟩,fun ⟨w,h⟩ => ⟨⟨w,h⟩⟩⟩

private theorem readInit (q n : ℕ) (h : (StringCodes.decode q).length = n) :
    initial (read q) n = StringCodes.decode q := by
  subst n
  apply List.ext_getElem (by simp [initial])
  intro i _ hi
  simp only [initial,List.getElem_ofFn]
  have e := read_code (StringCodes.decode q) i
  rw [code_decode] at e
  simpa [List.getD,hi] using e

private def header (_k n i j : ℕ) :=
  (StringCodes.decode i).length = n ∧ (StringCodes.decode j).length < n ∧
    StringCodes.decode j = (StringCodes.decode i).take (StringCodes.decode j).length

private def checkMark (T : Test) (k n b i j : ℕ) :=
  (StringCodes.decode k.unpair.1).length = n ∧ (StringCodes.decode k.unpair.2).length = n ∧
  ((b = n ∧ header k n i j ∧
    initial (triple (read k.unpair.1) (read k.unpair.2) (read i)) n ∈ (T Fin.elim0).val) ∨
   (b < n ∧ i = read k.unpair.1 b ∧ j = read k.unpair.2 b))

private theorem tagRead (x y : Baire) (n : ℕ) :
    initial (read (tag x y n).unpair.1) n = initial x n ∧
    initial (read (tag x y n).unpair.2) n = initial y n := by
  simp only [tag,Nat.unpair_pair]
  constructor
  · exact (readInit _ _ (by simp [initial])).trans (decode_code _)
  · exact (readInit _ _ (by simp [initial])).trans (decode_code _)

private theorem checkMark_iff (T : Test) (k n b i j : ℕ) :
    Mark T k n b i j ↔ checkMark T k n b i j := by
  constructor
  · rintro ⟨x,y,rfl,h⟩
    obtain ⟨ex,ey⟩ := tagRead x y n
    refine ⟨by simp [tag,initial],by simp [tag,initial],?_⟩
    rcases h with ⟨rfl,s,hs,t,ht,p,l,e,rfl,rfl⟩|⟨l,rfl,rfl⟩
    · refine .inl ⟨rfl,by simp only [header,decode_code]; exact ⟨e,l.trans_eq e,List.prefix_iff_eq_take.mp p⟩,?_⟩
      obtain ⟨w,hw,g⟩ := ht
      rw [e] at hw g
      have ew : initial (read (code t)) b = initial w b :=
        (readInit _ _ (by rwa [decode_code])).trans ((decode_code _).trans hw.symm)
      rw [tripleEq ex ey ew]
      exact g
    · exact .inr ⟨l,(same.mp ex b l).symm,(same.mp ey b l).symm⟩
  · rintro ⟨hx,hy,h⟩
    refine ⟨read k.unpair.1,read k.unpair.2,?_,?_⟩
    · rw [tag,readInit _ _ hx,readInit _ _ hy,code_decode,code_decode,Nat.pair_unpair]
    rcases h with ⟨e,⟨w,l,p⟩,g⟩|d
    · have ht : StringCodes.decode i ∈ sectionSet T (read k.unpair.1) (read k.unpair.2) :=
        ⟨read i,readInit _ _ rfl,by rw [w]; exact g⟩
      have pref' := List.prefix_iff_eq_take.mpr p
      exact .inl ⟨e,_,(synchronous T _ _).1 pref' ht,_,ht,pref',w.symm ▸ l,w,
        (code_decode _).symm,(code_decode _).symm⟩
    · exact .inr d

open Primrec in
private theorem rowPR {x y w n : ℕ → ℕ} (hx : Primrec x) (hy : Primrec y) (hw : Primrec w)
    (hn : Primrec n) :
    Primrec (fun q => initial (triple (read (x q)) (read (y q)) (read (w q))) (n q)) := by
  simp only [← rangeInit]
  apply list_map (list_range.comp hn)
  apply Primrec₂.mk
  apply fin_curry.mpr
  apply Primrec₂.swap (f := fun j : Fin 3 => fun p : ℕ × ℕ =>
    triple (read (x p.1)) (read (y p.1)) (read (w p.1)) p.2 j)
  apply fin_curry₁.mpr
  intro j
  fin_cases j
  · exact read_pr.comp (hw.comp fst) snd
  · exact read_pr.comp (hy.comp fst) snd
  · exact read_pr.comp (hx.comp fst) snd

open Primrec in
private theorem markTest {T : Test} {z : Lightface.Base} (h : RecursiveFamily z T)
    {k n b i j : ℕ → ℕ} (hk : Primrec k) (hn : Primrec n) (hb : Primrec b)
    (hi : Primrec i) (hj : Primrec j) :
    C05_02.Test (⟨fun _ => oracle z,id⟩ : Env ℕ)
      (fun q => checkMark T (k q) (n q) (b q) (i q) (j q)) := by
  let D : Env ℕ := ⟨fun _ => oracle z,id⟩
  have x := fst.comp (unpair.comp hk)
  have y := snd.comp (unpair.comp hk)
  have u := decode_pr.comp hi
  have v := decode_pr.comp hj
  have lens := (Primrec.eq.comp (list_length.comp (decode_pr.comp x)) hn).and
    (Primrec.eq.comp (list_length.comp (decode_pr.comp y)) hn)
  have hd := (Primrec.eq.comp hb hn).and ((Primrec.eq.comp (list_length.comp u) hn).and
    ((nat_lt.comp (list_length.comp v) hn).and
      (Primrec.eq.comp v (list_take.comp (list_length.comp v) u))))
  have digit := (nat_lt.comp hb hn).and ((Primrec.eq.comp hi (read_pr.comp x hb)).and
    (Primrec.eq.comp hj (read_pr.comp y hb)))
  have test : C05_02.Test D (fun q =>
      initial (triple (read (k q).unpair.1) (read (k q).unpair.2) (read (i q))) (n q)
        ∈ (T Fin.elim0).val) := by
    obtain ⟨e,he⟩ := h
    have r := (C.input D).map ((recodePR 0 2).comp (.const Fin.elim0) (rowPR x y hi hn))
    apply ((C.const D e).run r (fun q => he _)).eq
    intro q
    change Oracle.characteristic (nodeSet T) (recode Fin.elim0 _) = _
    simp only [recode,C05_01.truth,Oracle.characteristic,Oracle.bit]
    congr 1
    apply Bool.eq_iff_iff.mpr
    classical
    exact decide_eq_true_iff.trans (nodeIff Fin.elim0 _) |>.trans decide_eq_true_iff.symm
  have testH := (C.input D).map (truthPR hd)
  have testD := (C.input D).map (truthPR digit)
  have testL := (C.input D).map (truthPR lens)
  apply (C.and testL (C.not (C.and (C.not (C.and testH test)) (C.not testD)))).eq
  intro q
  apply truthEq
  rw [not_and_or,not_not,not_not]
  simp only [checkMark,header,and_assoc,D,id_eq]

private theorem checkAll (T : Test) (q : ℕ) :
    checkMark T q.unpair.1.unpair.1 q.unpair.1.unpair.2 q.unpair.2.unpair.1
      q.unpair.2.unpair.2.unpair.1 q.unpair.2.unpair.2.unpair.2 ↔ q ∈ marks T := by
  rw [← checkMark_iff,← mark_iff]
  simp only [address5,Nat.pair_unpair]

private theorem reduceMarks {T : Test} {z : Lightface.Base} (h : RecursiveFamily z T) :
    Oracle.turingLE (marks T) (oracle z) := by
  have p := Primrec.unpair
  have a := p.comp (Primrec.fst.comp p)
  have b := p.comp (Primrec.snd.comp p)
  have c := p.comp (Primrec.snd.comp b)
  have test := markTest h (Primrec.fst.comp a) (Primrec.snd.comp a)
    (Primrec.fst.comp b) (Primrec.fst.comp c) (Primrec.snd.comp c)
  obtain ⟨e,he⟩ := C.program test
  refine ⟨e,fun q => ?_⟩
  have eq := truthEq (checkAll T q)
  have out : C05_01.truth (q ∈ marks T) = Oracle.characteristic (marks T) q := by
    simp [C05_01.truth,Oracle.characteristic,Oracle.bit]
  rw [← out,← eq]
  exact he q

theorem faithful : Expected.faithful := by
  intro z A
  constructor
  · intro h
    obtain ⟨T,r,e⟩ := (effective z A).mp h
    exact ⟨marks T,reduceMarks r,fun x => (e x).trans (exists_congr (marksWF T x))⟩
  · rintro ⟨d,r,h⟩
    exact ⟨_,piSection r,h⟩
end
end PC2D1.FND06.RankSearch
