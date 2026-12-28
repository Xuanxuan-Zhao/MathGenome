import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.SpectrumCompact
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.LatticePoints
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactSubspace
import Batteries.Tactic.OpenPrivate

universe w
open FirstOrder.Language
open JointFoundations.FND02 (Form existClause univClause pairEquality)
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND07.Core JointFoundations.FND07.Cube
open JointFoundations.FND07.Topology.Syntax
open private memReal extSet two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private power cut unionSet interExists valSem binF binSem from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.LatticePoints
open private closed from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.InternalPrime
open private compExists from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactFIP
open private reverseAgreement from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CubeTopology
open private powerAlgebra from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CoverFilter

namespace JointFoundations.FND07.Points
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
variable {B D Y W K X R S T C g b a m j l h r s : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "up4" i:max => some (some (some (some i)))

private theorem triple (H : modelsZF E) {x y z : M} (hx : E x B) (hy : E y B) (hz : E z B) :
    ∃ A, incl E A B ∧ Topology.isFinite E A ∧ E x A ∧ E y A ∧ E z A := by
  obtain ⟨O,o,f⟩ := finiteEmpty H
  obtain ⟨U,u,p⟩ := finiteInsert H f x
  obtain ⟨V,v,q⟩ := finiteInsert H u y
  obtain ⟨A,t,k⟩ := finiteInsert H v z
  refine ⟨A,?_,t,?_,?_,?_⟩
  · intro i e
    simp only [k,q,p] at e
    rcases e with ((e|rfl)|rfl)|rfl
    · exact (o i e).elim
    all_goals assumption
  all_goals simp [k,q,p]

private theorem locallyFixed (H : modelsZF E) (d : cubeData E B D Y W K)
    {A U : M} (sub : incl E A B) (fin : Topology.isFinite E A)
    (inc : incl E U Y)
    (stable : ∀ f, E f Y → ∀ t, E t Y → agrees E A f t → E f U → E t U) :
    Topology.isClopen E Y W U := by
  obtain ⟨V,v,_⟩ := compExists H Y U
  refine ⟨(d.2.1 U).mpr ⟨inc,fun f e => ⟨A,sub,fin,fun t ht ag =>
    stable f (inc f e) t ht ag e⟩⟩,inc,V,(d.2.1 V).mpr ⟨fun f e => ((v f).mp e).1,?_⟩,v⟩
  intro f e
  obtain ⟨hf,n⟩ := (v f).mp e
  exact ⟨A,sub,fin,fun t ht ag => (v t).mpr ⟨ht,fun u => n (stable t ht f hf
    (reverseAgreement ((d.1 f).mp hf).1 ((d.1 t).mp ht).1 sub ag) u)⟩⟩

theorem cubeConstraints : Specs.JointFoundations.FND07.Points.cubeConstraints_type.{w} := by
  intro M _ E H B D Y W K d
  constructor
  · intro x hx u _
    obtain ⟨A,sub,fin,i,_⟩ := triple H hx hx hx
    obtain ⟨U,p⟩ := cut H Y (fun f => graphValue E f x u)
      (eval v0 (some 0) (some 1)) ![x,u] (by
        intro f
        let _ := interpret E
        simp only [satisfies,valSem,Option.elim]
        rfl)
    exact ⟨U,locallyFixed H d sub fin (fun f e => ((p f).mp e).1)
      (fun f _ t ht ag e => (p t).mpr ⟨ht,ag x i u ((p f).mp e).2⟩),p⟩
  · intro x y z hx hy hz op
    obtain ⟨A,sub,fin,i,j,k⟩ := triple H hx hy hz
    obtain ⟨U,p⟩ := cut H Y (fun f => ∀ u v t, graphValue E f x u → graphValue E f y v →
      graphValue E f z t → boolBinaryValue E op u v t)
      (univ (univ (univ ((eval v3 (up4 0) v2).imp ((eval v3 (up4 1) v1).imp
        ((eval v3 (up4 2) v0).imp (binF (up4 3) v2 v1 v0))))))) ![x,y,z,op] (by
          intro f
          let _ := interpret E
          simp only [satisfies,univClause,Formula.realize_imp,valSem,binSem,Option.elim]
          rfl)
    refine ⟨U,locallyFixed H d sub fin (fun f e => ((p f).mp e).1) ?_,p⟩
    intro f hf t ht ag e
    have rev := reverseAgreement ((d.1 f).mp hf).1 ((d.1 t).mp ht).1 sub ag
    exact (p t).mpr ⟨ht,fun u v w a b c =>
      ((p f).mp e).2 u v w (rev x i u a) (rev y j v b) (rev z k w c)⟩

private theorem lawsClosed (H : modelsZF E) (L : boolDistribLattice E B b a m j)
    (d : cubeData E B D Y W K) (chain : twoChain E D l h r s)
    (c : ∀ f, E f C ↔ boundedLatticeMap E B b a m j D l h r s f) :
    Topology.isClosed E Y W C := by
  have sub : incl E C Y := by
    intro f hf
    have p := (c f).mp hf
    refine (d.1 f).mpr ⟨p.1,?_⟩
    intro z hz
    obtain ⟨x,hx,u,k⟩ := p.1.2 z hz
    exact ⟨x,hx,u,p.2.1 x u hx ⟨z,hz,k⟩,k⟩
  obtain ⟨V,v,_⟩ := compExists H Y C
  refine ⟨sub,V,(d.2.1 V).mpr ⟨fun f e => ((v f).mp e).1,?_⟩,v⟩
  intro f e
  obtain ⟨hf,n⟩ := (v f).mp e
  obtain ⟨gf,ran⟩ := (d.1 f).mp hf
  obtain ⟨coord,op⟩ := cubeConstraints E H B D Y W K d
  by_contra bad
  have allLaws (U) (u : Topology.isClopen E Y W U) (inc : incl E C U) : E f U := by
    by_contra out
    obtain ⟨_,_,A,ha,ca⟩ := u
    obtain ⟨I,i,t,k⟩ := ((d.2.1 A).mp ha).2 f ((ca f).mpr ⟨hf,out⟩)
    exact bad ⟨I,i,t,fun y hy ag => (v y).mpr ⟨hy,fun z =>
      ((ca y).mp (k y hy ag)).2 (inc y z)⟩⟩
  have bound (x u) (hx : E x B) (hu : E u D)
      (law : ∀ t, E t C → graphValue E t x u) : graphValue E f x u := by
    obtain ⟨A,o,q⟩ := coord x hx u hu
    exact ((q f).mp (allLaws A o fun t ht => (q t).mpr ⟨sub t ht,law t ht⟩)).2
  have bin (i k) (bi : boolBinaryOp E B i)
      (law : ∀ t, E t C → preservesBinary E B i k t) : preservesBinary E B i k f := by
    intro x y z u v w hx hy val
    obtain ⟨A,o,q⟩ := op x y z hx hy (closed bi hx hy val) k
    exact ((q f).mp (allLaws A o fun t ht => (q t).mpr ⟨sub t ht,
      fun d e g => law t ht x y z d e g hx hy val⟩)).2 u v w
  apply n
  refine (c f).mpr ⟨gf,?_,bound b l L.1.1 chain.2.1.1 (fun t ht => ((c t).mp ht).2.2.1),
    bound a h L.1.2.1 chain.2.1.2.1 (fun t ht => ((c t).mp ht).2.2.2.1),
    bin m r L.1.2.2.1 (fun t ht => ((c t).mp ht).2.2.2.2.1),
    bin j s L.1.2.2.2.1 (fun t ht => ((c t).mp ht).2.2.2.2.2)⟩
  rintro x u _ ⟨p,hp,k⟩
  obtain ⟨y,_,t,ht,q⟩ := ran p hp
  exact ((pairEquality E H y t x u p p q k).mp rfl).2 ▸ ht

private theorem localOpen (H : modelsZF E) {U : M} (t : Topology.isTopology E X T)
    (loc : ∀ x, E x U → ∃ V, E V T ∧ E x V ∧ incl E V U) : E U T := by
  obtain ⟨A,p⟩ := cut H T (fun V => incl E V U) (subset v0 (some 0)) (fun _ : Fin 1 => U)
    (by
      intro V
      let _ := interpret E
      simp only [satisfies,subset,ball,univClause,Formula.realize_imp,memReal,Option.elim,incl])
  obtain ⟨Z,o,z⟩ := t.2.2.2.1 A fun V h => ((p V).mp h).1
  suffices Z = U from this ▸ o
  apply extSet H
  intro x
  rw [z]
  constructor
  · rintro ⟨V,hv,e⟩
    exact ((p V).mp hv).2 x e
  · intro e
    obtain ⟨V,hv,i,k⟩ := loc x e
    exact ⟨V,(p V).mpr ⟨hv,k⟩,i⟩

open private relatedCut finiteHits from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.CompactSubspace
variable {Q : M}

private theorem matching (H : modelsZF E) (X g Q A : M) :
    ∃ Z, ∀ V, E V Z ↔ E V Q ∧ ∃ U, E U A ∧ Topology.preimage E X g V U :=
  relatedCut H (Topology.preimage E) X g preimageF
    (fun s i j x y => preimageSemantics E s i j x y) Q A

private theorem pull (H : modelsZF E) (q : Topology.isTopology E C Q)
    (onG : graphOn E g X) (ran : ∀ x y, graphValue E g x y → E y C) :
    ∃ P, Topology.isTopology E X P ∧
      ∀ U, E U P ↔ ∃ V, E V Q ∧ Topology.preimage E X g V U := by
  obtain ⟨A,a⟩ := power H X
  obtain ⟨P,p⟩ := relatedCut H (fun x f u v => Topology.preimage E x f v u) X g
    (fun x f u v => preimageF x f v u)
    (fun s i j x y => preimageSemantics E s i j y x) A Q
  have iffP (U) : E U P ↔ ∃ V, E V Q ∧ Topology.preimage E X g V U := by
    rw [p,a]
    exact ⟨And.right,fun h => ⟨by
      obtain ⟨V,_,r⟩ := h
      exact fun x e => ((r x).mp e).1,h⟩⟩
  refine ⟨P,⟨fun U h => (a U).mp ((p U).mp h).1,?_,?_,?_,?_⟩,iffP⟩
  · obtain ⟨z,o,e⟩ := q.2.1
    exact ⟨z,(iffP z).mpr ⟨z,o,fun x => iff_of_false (e x)
      (fun ⟨_,y,hy,_⟩ => e y hy)⟩,e⟩
  · refine (iffP X).mpr ⟨C,q.2.2.1,fun x => ⟨fun hx => ?_,And.left⟩⟩
    obtain ⟨y,k⟩ := (onG.1.1 x).mp hx
    exact ⟨hx,y,ran x y k,k⟩
  · intro F sub
    obtain ⟨Z,z⟩ := matching H X g Q F
    obtain ⟨V,o,v⟩ := q.2.2.2.1 Z fun t e => ((z t).mp e).1
    obtain ⟨U,u⟩ := unionSet H F
    refine ⟨U,(iffP U).mpr ⟨V,o,fun x => ?_⟩,u⟩
    rw [u]
    constructor
    · rintro ⟨L,l,hx⟩
      obtain ⟨D,d,r⟩ := (iffP L).mp (sub L l)
      obtain ⟨hx,y,hy,k⟩ := (r x).mp hx
      exact ⟨hx,y,(v y).mpr ⟨D,(z D).mpr ⟨d,L,l,r⟩,hy⟩,k⟩
    · rintro ⟨hx,y,hy,k⟩
      obtain ⟨D,d,i⟩ := (v y).mp hy
      obtain ⟨_,L,l,r⟩ := (z D).mp d
      exact ⟨L,l,(r x).mpr ⟨hx,y,i,k⟩⟩
  · intro U u V v
    obtain ⟨I,i⟩ := interExists H U V
    obtain ⟨A,o,r⟩ := (iffP U).mp u
    obtain ⟨B,t,s⟩ := (iffP V).mp v
    obtain ⟨D,d,k⟩ := q.2.2.2.2 A o B t
    refine ⟨I,(iffP I).mpr ⟨D,d,fun x => ?_⟩,i⟩
    rw [i,r,s]
    constructor
    · rintro ⟨⟨hx,y,hy,p⟩,_,z,hz,q⟩
      obtain rfl := (onG.1.2 x hx).unique p q
      exact ⟨hx,y,(k y).mpr ⟨hy,hz⟩,p⟩
    · rintro ⟨hx,y,hy,p⟩
      exact ⟨⟨hx,y,((k y).mp hy).1,p⟩,hx,y,((k y).mp hy).2,p⟩

private theorem transfer (H : modelsZF E) (q : Topology.isCompact E C Q)
    (onG : graphOn E g X) (rangeG : ∀ x y, graphValue E g x y → E y C) (onto : ∀ y, E y C ↔ ∃! x, graphValue E g x y)
    (t : Topology.isTopology E X T)
    (p : ∀ U, E U T → ∃ V, E V Q ∧ Topology.preimage E X g V U) :
    Topology.isCompact E X T := by
  refine ⟨t,?_⟩
  intro A sub cov
  obtain ⟨Z,z⟩ := matching H X g Q A
  have cover : Topology.covers E C Z := by
    intro y hy
    obtain ⟨x,k,_⟩ := (onto y).mp hy
    have hx := (onG.1.1 x).mpr ⟨y,k⟩
    obtain ⟨U,u,i⟩ := cov x hx
    obtain ⟨V,v,r⟩ := p U (sub U u)
    obtain ⟨_,w,j,e⟩ := (r x).mp i
    exact ⟨V,(z V).mpr ⟨v,U,u,r⟩,(onG.1.2 x hx).unique e k ▸ j⟩
  obtain ⟨F,f,fin,c⟩ := q.2 Z (fun V e => ((z V).mp e).1) cover
  obtain ⟨D,d,a,hit⟩ := finiteHits H (Topology.preimage E) X g preimageF
    (fun s i j x y => preimageSemantics E s i j x y) A fin
  refine ⟨D,d,a,?_⟩
  intro x hx
  obtain ⟨y,k⟩ := (onG.1.1 x).mp hx
  have ran := rangeG x y k
  obtain ⟨V,v,i⟩ := c y ran
  obtain ⟨U,u,r⟩ := hit V v ((z V).mp (f V v)).2
  exact ⟨U,u,(r x).mpr ⟨hx,y,i,k⟩⟩


open private hatExists from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.LatticePoints

private theorem neighborhood (H : modelsZF E) (sp : spectrum E B b a m j X R S T)
    {F I : M} (hx : E F X) (sub : incl E I B) (fin : Topology.isFinite E I) :
    ∃ A, E A T ∧ E F A ∧ ∀ G, E G A → ∀ i, E i I → (E i F ↔ E i G) := by
  obtain ⟨o,ho,n,hn,f,hf,hr⟩ := fin
  obtain ⟨_,_,_,c,t⟩ := sp
  have single (i) (hi : E i B) : ∃ A, E A T ∧ E F A ∧ ∀ G, E G A → (E i F ↔ E i G) := by
    obtain ⟨U,u,_⟩ := hatExists H X i
    by_cases e : E i F
    · exact ⟨U,t.2.1 U ((c U).mpr ⟨i,hi,.inl u⟩),(u F).mpr ⟨hx,e⟩,
        fun G g => iff_of_true e ((u G).mp g).2⟩
    obtain ⟨V,v,_⟩ := compExists H X U
    have neg (G) : E G V ↔ E G X ∧ ¬ E i G := by rw [v,u]; tauto
    exact ⟨V,t.2.1 V ((c V).mpr ⟨i,hi,.inr neg⟩),(neg F).mpr ⟨hx,e⟩,
      fun G g => iff_of_false e ((neg G).mp g).2⟩
  let P := fun k => ∃ A, E A T ∧ E F A ∧ ∀ G, E G A → ∀ j, E j k →
    ∀ i, graphValue E f j i → (E i F ↔ E i G)
  have full : P n := by
    apply indBy H ho P (k := 3)
      (bex (some 0) (mem (some (some 1)) v0 ⊓ ball v0 (ball v2 (univ
        ((eval (some (up4 2)) v1 v0).imp ((mem v0 (some (up4 1))).iff (mem v0 v2)))))))
      ![T,F,f] _ _ _ n hn
    · intro k
      let _ := interpret E
      simp only [satisfies,P,bex,ball,existClause,univClause,Formula.realize_inf,
        Formula.realize_imp,Formula.realize_iff,memReal,valSem,Option.elim]
      rfl
    · exact fun z hz => ⟨X,t.1.2.2.1,hx,fun _ _ j hj => (hz j hj).elim⟩
    · rintro k w _ hw ⟨A,a,e,old⟩
      by_cases hk : E k n
      · obtain ⟨i,p,uniq⟩ := hf.1.2 k hk
        obtain ⟨U,u,q,fix⟩ := single i (sub i ((hr i).mpr ⟨k,p⟩))
        obtain ⟨V,v,inter⟩ := t.1.2.2.2.2 A a U u
        refine ⟨V,v,(inter F).mpr ⟨e,q⟩,?_⟩
        intro G g j hj x r
        obtain ⟨ga,gu⟩ := (inter G).mp g
        rcases (hw j).mp hj with prev|rfl
        · exact old G ga j prev x r
        rw [uniq x r]
        exact fix G gu
      · refine ⟨A,a,e,?_⟩
        intro G g j hj i p
        rcases (hw j).mp hj with prev|rfl
        · exact old G g j prev i p
        · exact (hk ((hf.1.1 _).mpr ⟨i,p⟩)).elim
  obtain ⟨A,a,e,k⟩ := full
  refine ⟨A,a,e,?_⟩
  intro G g i hi
  obtain ⟨j,p⟩ := (hr i).mp hi
  exact k G g j ((hf.1.1 j).mpr ⟨i,p⟩) i p

omit [Nonempty M] in
private theorem bits {F f i : M} (p : membershipTruthMap E B F l h f) (hi : E i B) :
    (graphValue E f i h ↔ E i F) ∧ (graphValue E f i l ↔ ¬ E i F) := by
  obtain ⟨_,ne,onF,k⟩ := p
  obtain ⟨pos,neg⟩ := k i hi
  exact ⟨⟨fun v => Classical.byContradiction fun n => ne ((onF.1.2 i hi).unique (neg n) v),pos⟩,
    ⟨fun v e => ne ((onF.1.2 i hi).unique v (pos e)),neg⟩⟩


private theorem agreement (H : modelsZF E) (sp : spectrum E B b a m j X R S T)
    (chain : twoChain E D l h r s) (d : cubeData E B D Y W K)
    (tr : Topology.isSubspace E Y W C Q)
    (onG : graphOn E g X)
    (val : ∀ F f, graphValue E g F f ↔ E F X ∧ membershipTruthMap E B F l h f)
    (ran : ∀ F f, graphValue E g F f → E f C) :
    ∀ U, E U T ↔ ∃ V, E V Q ∧ Topology.preimage E X g V U := by
  obtain ⟨P,p,desc⟩ := pull H (Topology.subspaceTopology H tr) onG ran
  have gen := sp.2.2.2.2
  have sub : incl E S P := by
    intro U hu
    obtain ⟨i,hi,sign⟩ := (sp.2.2.2.1 U).mp hu
    have choice : ∃ u, E u D ∧ ∀ F f, graphValue E g F f → (E F U ↔ graphValue E f i u) := by
      rcases sign with pos|neg
      · refine ⟨h,chain.2.1.2.1,?_⟩
        intro F f k
        obtain ⟨e,v⟩ := (val F f).mp k
        rw [pos,(bits v hi).1,and_iff_right e]
      · refine ⟨l,chain.2.1.1,?_⟩
        intro F f k
        obtain ⟨e,v⟩ := (val F f).mp k
        rw [neg,(bits v hi).2,and_iff_right e]
    obtain ⟨u,e,w⟩ := choice
    obtain ⟨A,o,z⟩ := (cubeConstraints E H B D Y W K d).1 i hi u e
    obtain ⟨V,v⟩ := interExists H C A
    refine (desc U).mpr ⟨V,(tr.2.2 V).mpr ⟨A,o.1,v⟩,fun F => ⟨fun a => ?_,?_⟩⟩
    · have hx := gen.1.1 U (gen.2.1 U hu) F a
      obtain ⟨f,k⟩ := (onG.1.1 F).mp hx
      have hc := ran F f k
      exact ⟨hx,f,(v f).mpr ⟨hc,(z f).mpr ⟨tr.2.1 f hc,(w F f k).mp a⟩⟩,k⟩
    · rintro ⟨_,f,hf,k⟩
      exact (w F f k).mpr ((z f).mp ((v f).mp hf).2).2
  intro U
  refine ⟨fun hu => (desc U).mp (gen.2.2 P p sub U hu),?_⟩
  rintro ⟨V,v,pre⟩
  obtain ⟨A,o,z⟩ := (tr.2.2 V).mp v
  apply localOpen H gen.1
  intro F e
  obtain ⟨hx,f,hf,k⟩ := (pre F).mp e
  have truth := ((val F f).mp k).2
  obtain ⟨I,i,fin,loc⟩ := ((d.2.1 A).mp o).2 f ((z f).mp hf).2
  obtain ⟨L,a,b,matchI⟩ := neighborhood H sp hx i fin
  refine ⟨L,a,b,?_⟩
  intro G hg
  have hy := gen.1.1 L a G hg
  obtain ⟨t,r⟩ := (onG.1.1 G).mp hy
  have hc := ran G t r
  have truth' := ((val G t).mp r).2
  refine (pre G).mpr ⟨hy,t,(z t).mpr ⟨hc,loc t (tr.2.1 t hc) ?_⟩,r⟩
  intro x ix u vu
  have xb := i x ix
  have iffX := matchI G hg x ix
  by_cases fx : E x F
  · rw [(truth.2.2.1.1.2 x xb).unique vu ((truth.2.2.2 x xb).1 fx)]
    exact (truth'.2.2.2 x xb).1 (iffX.mp fx)
  · rw [(truth.2.2.1.1.2 x xb).unique vu ((truth.2.2.2 x xb).2 fx)]
    exact (truth'.2.2.2 x xb).2 (fun a => fx (iffX.mpr a))

private theorem chainExists (H : modelsZF E) : ∃ D l h r s, twoChain E D l h r s := by
  obtain ⟨z,hz,_⟩ := finiteEmpty H
  obtain ⟨X,hx⟩ := two H z z
  obtain ⟨D,d⟩ := power H X
  obtain ⟨r,s,_,alg,_⟩ := powerAlgebra H d hz
  have memX := (hx z).mpr (.inl rfl)
  refine ⟨D,z,X,r,s,⟨fun e => hz z (e.symm ▸ memX),?_⟩,alg.1⟩
  intro U
  rw [d]
  constructor
  · intro sub
    by_cases e : E z U
    · right
      exact extSet H fun x => ⟨sub x,fun i => by
        rcases (hx x).mp i with rfl|rfl <;> assumption⟩
    · left
      apply extSet H
      intro x
      refine iff_of_false (fun i => ?_) (hz x)
      rcases (hx x).mp (sub x i) with rfl|rfl <;> contradiction
  · rintro (rfl|rfl)
    · exact fun x i => (hz x i).elim
    · exact fun _ i => i


theorem spectrumCompact : Specs.JointFoundations.FND07.Points.spectrumCompact_type.{w} := by
  intro M _ E H bp B b a m j L X R S T sp
  have result : ∀ D l h r s, twoChain E D l h r s →
      Topology.isCompact E X T ∧
      ∃ Y W K C Q g, cubeData E B D Y W K ∧ Topology.isCompact E Y W ∧
        (∀ f, E f C ↔ boundedLatticeMap E B b a m j D l h r s f) ∧
        Topology.isClosed E Y W C ∧ Topology.isSubspace E Y W C Q ∧ Topology.isCompact E C Q ∧
        graphOn E g X ∧
        (∀ F f, graphValue E g F f ↔ E F X ∧ membershipTruthMap E B F l h f) ∧
        (∀ f, E f C ↔ ∃! F, graphValue E g F f) ∧
        ∀ U, E U T ↔ ∃ V, E V Q ∧ Topology.preimage E X g V U := by
    intro D l h r s chain
    obtain ⟨Y,W,K,d,compact⟩ := binaryCubeCompact E H bp B D l h chain.1
    obtain ⟨C,g,c,onG,val,onto⟩ := characters E H B b a m j L X sp.1 D l h r s chain
    have cl := lawsClosed H L d chain c
    obtain ⟨Q,tr,_⟩ := (traceTopology E H Y W C compact.1 cl.1).1
    have q := compactClosed E H Y W C Q compact cl tr
    have ran (F f) (k : graphValue E g F f) : E f C := by
      have e := ((val F f).mp k).1
      obtain ⟨t,⟨law,truth⟩,_⟩ :=
        (primeCharacters E H B b a m j L D l h r s chain).1 F ((sp.1 F).mp e)
      exact (c f).mpr ((onG.1.2 F e).unique ((val F t).mpr ⟨e,truth⟩) k ▸ law)
    have equiv := agreement H sp chain d tr onG val ran
    exact ⟨transfer H q onG ran onto sp.2.2.2.2.1 (fun U => (equiv U).mp),
      Y,W,K,C,Q,g,d,compact,c,cl,tr,q,onG,val,onto,equiv⟩
  obtain ⟨D,l,h,r,s,chain⟩ := chainExists H
  exact ⟨(result D l h r s chain).1,fun _ _ _ _ _ p => (result _ _ _ _ _ p).2⟩

end JointFoundations.FND07.Points
