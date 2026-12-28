import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.InternalPrime
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

universe w
namespace JointFoundations.FND07
open Core JointFoundations.FND02.Core
variable {M : Type w} [Nonempty M] {E : M → M → Prop}
  {B b a m j F I T l h r s f x y z : M}

private theorem extensional (H : modelsZF E) {A C : M}
    (p : ∀ t, E t A ↔ E t C) : A = C :=
  (FND02.extensionalitySemantics E).mp (H _ ((FND02.memZF _).mpr (.inl rfl))) A C p

omit [Nonempty M] in
private theorem closed (op : boolBinaryOp E B f) (hx : E x B) (hy : E y B)
    (v : boolBinaryValue E f x y z) : E z B := by
  obtain ⟨D,d,_,c⟩ := op
  obtain ⟨p,hp,hv⟩ := v
  exact c p z ((d p).mpr ⟨x,hx,y,hy,hp⟩) hv

private theorem total (H : modelsZF E) (op : boolBinaryOp E B f)
    (hx : E x B) (hy : E y B) : ∃ z, E z B ∧ boolBinaryValue E f x y z := by
  obtain ⟨D,d,g,c⟩ := op
  obtain ⟨p,hp,_⟩ := FND02.pairExists E H x y
  have hd := (d p).mpr ⟨x,hx,y,hy,hp⟩
  obtain ⟨z,hz,_⟩ := g.1.2 p hd
  exact ⟨z,c p z hd hz,p,hp,hz⟩

omit [Nonempty M] in
private theorem lower (D : boolBoundedLattice E B b a m j)
    (hx : E x B) (hy : E y B) (v : boolBinaryValue E m x y z) :
    boolLE E m z x ∧ boolLE E m z y := by
  have hz := closed D.2.2.1 hx hy v
  exact (D.2.2.2.2.2.2.2.1 x y z hx hy v z hz).mp (D.2.2.2.2.1 z hz).1

omit [Nonempty M] in
private theorem upper (D : boolBoundedLattice E B b a m j)
    (hx : E x B) (hy : E y B) (v : boolBinaryValue E j x y z) :
    boolLE E m x z ∧ boolLE E m y z := by
  have hz := closed D.2.2.2.1 hx hy v
  exact (D.2.2.2.2.2.2.2.2 x y z hx hy v z hz).mp (D.2.2.2.2.1 z hz).1

private structure Laws (E : M → M → Prop) (B b a m j : M) (P : M → Prop) : Prop where
  bot : ¬ P b
  top : P a
  inf : ∀ x y z, E x B → E y B → boolBinaryValue E m x y z → (P z ↔ P x ∧ P y)
  sup : ∀ x y z, E x B → E y B → boolBinaryValue E j x y z → (P z ↔ P x ∨ P y)

omit [Nonempty M] in
private theorem filterLaws (D : boolBoundedLattice E B b a m j)
    (p : primeBoolFilter E B b a m j F) : Laws E B b a m j (fun t => E t F) := by
  obtain ⟨⟨⟨_,ha,up,cl⟩,hb⟩,pr⟩ := p
  refine ⟨hb,ha,?_,?_⟩
  · intro u v w hu hv e
    obtain ⟨i,k⟩ := lower D hu hv e
    exact ⟨fun q => ⟨up w u q hu i,up w v q hv k⟩,fun q => cl u v w q.1 q.2 e⟩
  · intro u v w hu hv e
    obtain ⟨i,k⟩ := upper D hu hv e
    have hw := closed D.2.2.2.1 hu hv e
    exact ⟨pr u v w hu hv e,fun q => q.elim (fun t => up u w t hw i) (fun t => up v w t hw k)⟩

omit [Nonempty M] in
private theorem makeFilter (sub : boolSubset E F B)
    (p : Laws E B b a m j (fun t => E t F)) : primeBoolFilter E B b a m j F :=
  ⟨⟨⟨sub,p.top,fun u v hu hv e => ((p.inf u v u (sub u hu) hv e).mp hu).2,
      fun u v w hu hv e => (p.inf u v w (sub u hu) (sub v hv) e).mpr ⟨hu,hv⟩⟩,p.bot⟩,
    fun u v w hu hv e => (p.sup u v w hu hv e).mp⟩

private theorem complement (H : modelsZF E) (B A : M) :
    ∃ C, ∀ t, E t C ↔ E t B ∧ ¬ E t A := by
  obtain ⟨C,hC,_⟩ := FND02.exactSubset E H (mem none (some 0)).not (fun _ : Fin 1 => A) B
  refine ⟨C,fun t => (hC t).trans (and_congr_right fun _ => ?_)⟩
  let _ := interpret E
  simp only [JointFoundations.FND02.Core.satisfies, FirstOrder.Language.Formula.realize_not]
  rfl

theorem primeComplements : Specs.JointFoundations.FND07.primeComplements_type.{w} := by
  intro M _ E H B b a m j L
  have D := L.1
  constructor
  · intro F p
    obtain ⟨I,c⟩ := complement H B F
    refine ⟨I,⟨?_,c⟩,fun J q => extensional H fun t => (q.2 t).trans (c t).symm⟩
    have sub : boolSubset E I B := fun t ht => ((c t).mp ht).1
    have out : ∀ t, E t I → ¬ E t F := fun t ht => ((c t).mp ht).2
    refine ⟨⟨⟨sub,(c b).mpr ⟨D.1,p.1.2⟩,?_,?_⟩,fun ha => out a ha p.1.1.2.1⟩,?_⟩
    · exact fun u v hu hv e => (c u).mpr ⟨hu,fun q => out v hv (p.1.1.2.2.1 u v q (sub v hv) e)⟩
    · intro u v w hu hv e
      exact (c w).mpr ⟨closed D.2.2.2.1 (sub u hu) (sub v hv) e,fun q =>
        (p.2 u v w (sub u hu) (sub v hv) e q).elim (out u hu) (out v hv)⟩
    · intro u v w hu hv e hw
      by_cases q : E u F
      · exact .inr ((c v).mpr ⟨hv,fun t => out w hw (p.1.1.2.2.2 u v w q t e)⟩)
      · exact .inl ((c u).mpr ⟨hu,q⟩)
  · intro I p
    obtain ⟨F,c⟩ := complement H B I
    obtain ⟨⟨⟨sub,hb,down,cl⟩,ha⟩,pr⟩ := p
    have rev (t) : E t I ↔ E t B ∧ ¬ E t F := by
      rw [c]
      exact ⟨fun q => ⟨sub t q,fun d => d.2 q⟩,fun q => Classical.byContradiction fun d => q.2 ⟨q.1,d⟩⟩
    refine ⟨F,⟨?_,rev⟩,?_⟩
    · have inc : boolSubset E F B := fun t ht => ((c t).mp ht).1
      have out : ∀ t, E t F → ¬ E t I := fun t ht => ((c t).mp ht).2
      refine ⟨⟨⟨inc,(c a).mpr ⟨D.2.1,ha⟩,?_,?_⟩,fun q => out b q hb⟩,?_⟩
      · exact fun u v hu hv e => (c v).mpr ⟨hv,fun q => out u hu (down u v (inc u hu) q e)⟩
      · intro u v w hu hv e
        exact (c w).mpr ⟨closed D.2.2.1 (inc u hu) (inc v hv) e,fun q =>
          (pr u v w (inc u hu) (inc v hv) e q).elim (out u hu) (out v hv)⟩
      · intro u v w hu hv e hw
        by_cases q : E u I
        · exact .inr ((c v).mpr ⟨hv,fun t => out w hw (cl u v w q t e)⟩)
        · exact .inl ((c u).mpr ⟨hu,q⟩)
    · intro G g
      apply extensional H
      intro t
      rw [c, g.2]
      exact ⟨fun q => ⟨g.1.1.1.1 t q,fun d => d.2 q⟩,fun q => Classical.byContradiction fun d => q.2 ⟨q.1,d⟩⟩

omit [Nonempty M] in
private theorem twoLaws (C : twoChain E T l h r s) :
    Laws E T l h r s (fun t => t = h) := by
  have D := C.2.1
  have bounds := D.2.2.2.2.1
  have anti := D.2.2.2.2.2.1
  have high (u) (hu : E u T) (e : boolLE E r h u) : u = h :=
    anti u h hu D.2.1 (bounds u hu).2.2 e
  refine ⟨C.1.1,rfl,?_,?_⟩
  · intro u v w hu hv e
    have hw := closed D.2.2.1 hu hv e
    constructor
    · intro eq
      subst w
      obtain ⟨i,k⟩ := lower D hu hv e
      exact ⟨high u hu i,high v hv k⟩
    · rintro ⟨rfl,rfl⟩
      exact high _ hw ((D.2.2.2.2.2.2.2.1 _ _ _ hu hv e _ hu).mpr
        ⟨(bounds _ hu).1,(bounds _ hu).1⟩)
  · intro u v w hu hv e
    have hw := closed D.2.2.2.1 hu hv e
    constructor
    · intro eq
      rcases (C.1.2 u).mp hu with i|i
      · rcases (C.1.2 v).mp hv with k|k
        · subst u v w
          have q := (bounds l D.1).1
          exact (C.1.1 (high l D.1 ((D.2.2.2.2.2.2.2.2 _ _ _ hu hv e l D.1).mpr ⟨q,q⟩))).elim
        · exact .inr k
      · exact .inl i
    · obtain ⟨i,k⟩ := upper D hu hv e
      rintro (rfl|rfl)
      · exact high _ hw i
      · exact high _ hw k

omit [Nonempty M] in
private theorem sameBit (C : twoChain E T l h r s) (hx : E x T) (hy : E y T)
    (e : x = h ↔ y = h) : x = y := by
  rcases (C.1.2 x).mp hx with i|i
  · rcases (C.1.2 y).mp hy with k|k
    · exact i.trans k.symm
    · exact (e.mpr k).trans k.symm
  · exact i.trans (e.mp i).symm

private theorem characteristic (H : modelsZF E) (sub : boolSubset E F B) (ne : l ≠ h) :
    ∃! g, membershipTruthMap E B F l h g := by
  let p : FND02.Form (Option (Option (Fin 3))) :=
    ((mem (some none) (some (some 0))).imp (eq none (some (some 1)))) ⊓
    ((mem (some none) (some (some 0))).not.imp (eq none (some (some 2))))
  let v : Fin 3 → M := fun i => if i = 0 then F else if i = 1 then h else l
  have sem (u t) : instanceRel E p v u t ↔ (E u F → t = h) ∧ (¬ E u F → t = l) := by
    let _ := interpret E
    simp only [instanceRel,p,satisfies,FirstOrder.Language.Formula.realize_inf,
      FirstOrder.Language.Formula.realize_imp,FirstOrder.Language.Formula.realize_not]
    rfl
  have single (u) (_ : E u B) : ∃! t, instanceRel E p v u t := by
    by_cases q : E u F
    · exact ⟨h,(sem u h).mpr ⟨fun _ => rfl,fun n => (n q).elim⟩,fun t d => ((sem u t).mp d).1 q⟩
    · exact ⟨l,(sem u l).mpr ⟨fun n => (q n).elim,fun _ => rfl⟩,fun t d => ((sem u t).mp d).2 q⟩
  obtain ⟨g,⟨onG,val⟩,uniq⟩ := FND02.exactGraph E H p v B single
  refine ⟨g,⟨sub,ne,onG,?_⟩,?_⟩
  · intro u hu
    exact ⟨fun q => (val u h).mpr ⟨hu,(sem u h).mpr ⟨fun _ => rfl,fun n => (n q).elim⟩⟩,
      fun q => (val u l).mpr ⟨hu,(sem u l).mpr ⟨fun n => (q n).elim,fun _ => rfl⟩⟩⟩
  · rintro k ⟨_,_,onK,truth⟩
    apply uniq k
    refine ⟨onK,?_⟩
    intro u t
    rw [sem]
    constructor
    · intro ht
      have hu := (onK.1.1 u).mpr ⟨t,ht⟩
      have un := onK.1.2 u hu
      exact ⟨hu,fun q => un.unique ht ((truth u hu).1 q),fun q => un.unique ht ((truth u hu).2 q)⟩
    · rintro ⟨hu,i,k'⟩
      by_cases q : E u F
      · rw [i q]
        exact (truth u hu).1 q
      · rw [k' q]
        exact (truth u hu).2 q

theorem primeCharacters : Specs.JointFoundations.FND07.primeCharacters_type.{w} := by
  intro M _ E H B b a m j L T l h r s C
  have D := L.1
  have K := twoLaws C
  constructor
  · intro F p
    obtain ⟨f,truth,uniq⟩ := characteristic H p.1.1.1 C.1.1
    refine ⟨f,⟨?_,truth⟩,fun g q => uniq g q.2⟩
    have P := filterLaws D p
    have G := truth.2.2.1
    have bit (x u) (hx : E x B) (e : graphValue E f x u) : E u T ∧ (u = h ↔ E x F) := by
      have un := G.1.2 x hx
      by_cases q : E x F
      · have i := un.unique e ((truth.2.2.2 x hx).1 q)
        exact ⟨(C.1.2 u).mpr (.inr i),fun _ => q,fun _ => i⟩
      · have i := un.unique e ((truth.2.2.2 x hx).2 q)
        exact ⟨(C.1.2 u).mpr (.inl i),fun k => (C.1.1 (i.symm.trans k)).elim,fun k => (q k).elim⟩
    refine ⟨G,fun x u hx e => (bit x u hx e).1,(truth.2.2.2 b D.1).2 P.bot,
      (truth.2.2.2 a D.2.1).1 P.top,?_,?_⟩
    · intro x y z u v t hx hy op i k d
      obtain ⟨hu,iu⟩ := bit x u hx i
      obtain ⟨hv,iv⟩ := bit y v hy k
      obtain ⟨ht,it⟩ := bit z t (closed D.2.2.1 hx hy op) d
      obtain ⟨w,hw,e⟩ := total H C.2.1.2.2.1 hu hv
      have eq := sameBit C ht hw (it.trans ((P.inf x y z hx hy op).trans
        ((and_congr iu.symm iv.symm).trans (K.inf u v w hu hv e).symm)))
      exact eq.symm ▸ e
    · intro x y z u v t hx hy op i k d
      obtain ⟨hu,iu⟩ := bit x u hx i
      obtain ⟨hv,iv⟩ := bit y v hy k
      obtain ⟨ht,it⟩ := bit z t (closed D.2.2.2.1 hx hy op) d
      obtain ⟨w,hw,e⟩ := total H C.2.1.2.2.2.1 hu hv
      have eq := sameBit C ht hw (it.trans ((P.sup x y z hx hy op).trans
        ((or_congr iu.symm iv.symm).trans (K.sup u v w hu hv e).symm)))
      exact eq.symm ▸ e
  · intro f map
    let v : Fin 2 → M := fun i => if i = 0 then f else h
    obtain ⟨F,hF,_⟩ := FND02.exactSubset E H (eval (some 0) none (some 1)) v B
    have c (x) : E x F ↔ E x B ∧ graphValue E f x h :=
      (hF x).trans (and_congr_right fun _ =>
        (FND02.graphFormulas E (fun i : Option (Fin 2) => i.elim x v) (some 0) none (some 1)).2.1)
    refine ⟨F,⟨?_,?_,c⟩,fun A q => extensional H fun x => (q.2.2 x).trans (c x).symm⟩
    · apply makeFilter (fun x hx => ((c x).mp hx).1)
      obtain ⟨G,ran,lo,hi,inf,sup⟩ := map
      have bit (x u) (hx : E x B) (e : graphValue E f x u) : E x F ↔ u = h :=
        ⟨fun q => (G.1.2 x hx).unique e ((c x).mp q).2,fun i => (c x).mpr ⟨hx,i ▸ e⟩⟩
      refine ⟨fun q => C.1.1 ((bit b l D.1 lo).mp q),(c a).mpr ⟨D.2.1,hi⟩,?_,?_⟩
      · intro x y z hx hy op
        have hz := closed D.2.2.1 hx hy op
        obtain ⟨u,i,_⟩ := G.1.2 x hx
        obtain ⟨v,k,_⟩ := G.1.2 y hy
        obtain ⟨t,d,_⟩ := G.1.2 z hz
        exact (bit z t hz d).trans ((K.inf u v t (ran x u hx i) (ran y v hy k)
          (inf x y z u v t hx hy op i k d)).trans
          (and_congr (bit x u hx i).symm (bit y v hy k).symm))
      · intro x y z hx hy op
        have hz := closed D.2.2.2.1 hx hy op
        obtain ⟨u,i,_⟩ := G.1.2 x hx
        obtain ⟨v,k,_⟩ := G.1.2 y hy
        obtain ⟨t,d,_⟩ := G.1.2 z hz
        exact (bit z t hz d).trans ((K.sup u v t (ran x u hx i) (ran y v hy k)
          (sup x y z u v t hx hy op i k d)).trans
          (or_congr (bit x u hx i).symm (bit y v hy k).symm))
    · refine ⟨fun x hx => ((c x).mp hx).1,C.1.1,map.1,?_⟩
      intro x hx
      refine ⟨fun q => ((c x).mp q).2,?_⟩
      intro q
      obtain ⟨u,e,_⟩ := map.1.1.2 x hx
      rcases (C.1.2 u).mp (map.2.1 x u hx e) with i|i
      · exact i ▸ e
      · exact (q ((c x).mpr ⟨hx,i ▸ e⟩)).elim

theorem trivialNoPoints : Specs.JointFoundations.FND07.trivialNoPoints_type.{w} := by
  intro M _ E _ B b a m j D eq
  subst a
  refine ⟨?_,?_,?_⟩
  · rintro ⟨F,p⟩
    exact p.1.2 p.1.1.2.1
  · rintro ⟨I,p⟩
    exact p.1.2 p.1.1.2.1
  · rintro T l h r s C ⟨f,p⟩
    exact C.1.1 ((p.1.1.2 b D.1.1).unique p.2.2.1 p.2.2.2.1)

end JointFoundations.FND07
