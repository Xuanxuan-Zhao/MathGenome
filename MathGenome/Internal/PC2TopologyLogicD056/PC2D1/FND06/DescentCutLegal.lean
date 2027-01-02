import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentCutLegal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalStages

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Absolute Reflection
open JointFoundations.FND02.Core.Absolute
universe u
namespace PC2D1.FND06.DescentCutLegal
open InternalIteration InternalCuts InternalEvaluation InternalEvaluation.SupplierModel
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {S : Set M} {o p k r g B β : M}


open ExtenderTruth.Codes ExtenderTruth.Ambient
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

theorem relMem (fr : Fragment E S B k) {a b f : M} (aB : E a B) (bB : E b B)
    (sf : S f) (hf : Into E f a b) : E f B := by
  apply fr.2.2.1 a b f aB bB sf
  intro z hz
  obtain ⟨x,hx,y,h⟩ := hf.1.2 _ hz
  exact ⟨x,hx,y,hf.2 _ _ ⟨z,hz,h⟩,h⟩

theorem powerIn (Z : modelsZF E) (sm : SetTheory.transitiveModel E S Core.ZFC)
    (sk : S k) {d : M} (dom : ∀ x, E x d ↔ S x ∧ setIncl E x k) : S d := by
  let K : S := ⟨k,sk⟩
  let : Nonempty S := ⟨K⟩
  have zf : modelsZF (sub E S) := fun _ h => sm.2.2 _ (.inr h)
  obtain ⟨D,hd⟩ := (powerSetSemantics _).mp (zf _ ((memZF _).mpr (by simp))) K
  suffices d = D.val by rw [this]; exact D.property
  apply (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (.inl rfl)))
  intro x
  rw [dom]
  constructor
  · rintro ⟨sx,h⟩
    exact (hd ⟨x,sx⟩).mpr ((inclIff sm.2.1 _ K).mpr h)
  intro hx
  have sx := sm.2.1 _ _ hx D.property
  exact ⟨sx,(inclIff sm.2.1 _ K).mp ((hd ⟨x,sx⟩).mp hx)⟩

theorem container (sm : SetTheory.transitiveModel E S Core.ZFC)
    (lev : Level E S β B) {f : M} (fb : E f B) :
    ∃ W, E W B ∧ transSet E W ∧ setIncl E f W := by
  obtain ⟨_,_,ord,d,H,_,sh,_,_,top,rule⟩ := lev
  obtain ⟨_,i,W,hi,v,fw⟩ := (rule _ _ top f).mp fb
  have sw := (valueMem sm.2.1 (f := ⟨H,sh⟩) v).2
  refine ⟨W,(rule _ _ top W).mpr ⟨sw,i,W,hi,v,fun _ => id⟩,?_,fw⟩
  intro x hx y hy
  obtain ⟨_,j,U,ji,u,xu⟩ := (rule _ _ v x).mp hx
  obtain ⟨sy,l,V,lj,w,yv⟩ := (rule _ _ u y).mp (xu y hy)
  exact (rule _ _ v y).mpr ⟨sy,l,V,(ordMember ord hi).1 _ ji _ lj,w,yv⟩

theorem insideValues {W f i x : M} (tr : transSet E W) (fw : setIncl E f W)
    (h : graphValue E f i x) : E i W ∧ E x W := by
  obtain ⟨z,hz,_,_,u,hu,v⟩ := h
  have uw := tr z (fw _ hz) u ((v u).mpr (.inr rfl))
  exact ⟨tr u uw i ((hu i).mpr (.inl rfl)),tr u uw x ((hu x).mpr (.inr rfl))⟩

theorem clip (sm : SetTheory.transitiveModel E S Core.ZFC)
    {f : M} (sk : S k) (sf : S f) (gf : graphOn E f k) :
    ∃ l, S l ∧ graphOn E l k ∧ ∀ i x y, graphValue E f i x → graphValue E l i y →
      ∀ z, E z y ↔ E z x ∧ E z k := by
  let K : S := ⟨k,sk⟩
  let F : S := ⟨f,sf⟩
  let : Nonempty S := ⟨K⟩
  let R := sub E S
  have zf : modelsZF R := fun _ h => sm.2.2 _ (.inr h)
  let P := fun i y => ∃ x, graphValue R F i x ∧ ∀ z, R z y ↔ R z x ∧ R z K
  have dp : Def₂ R P := by
    intro α i y
    unfold P
    repeat' first | apply graphC | apply D.mem | apply memC | apply iffD | apply D.ex | apply D.and | apply D.all
  have G := (graphIff sm.2.1 F K).mpr gf
  have tot (i) (hi : R i K) : ∃! y, P i y := by
    obtain ⟨x,hx,_⟩ := G.1.2 i hi
    obtain ⟨y,hy⟩ := InternalStages.Cofinal.subsetOfD zf x (P := fun z => R z K) (memC R () K)
    refine ⟨y,⟨x,hx,hy⟩,?_⟩
    rintro w ⟨u,hu,hw⟩
    obtain rfl := graphUnique G hu hx
    exact (extensionalitySemantics R).mp (zf _ ((memZF _).mpr (.inl rfl))) w y
      (fun z => (hw z).trans (hy z).symm)
  obtain ⟨l,gl,law⟩ := restriction zf @dp K tot
  refine ⟨l.val,l.property,(graphIff sm.2.1 _ _).mp gl,?_⟩
  intro i x y hx hy z
  obtain ⟨si,sx⟩ := valueMem sm.2.1 (f := F) hx
  have sy := (valueMem sm.2.1 (f := l) hy).2
  obtain ⟨_,u,hu,h⟩ := (law ⟨i,si⟩ ⟨y,sy⟩).mp ((valueIff sm.2.1 _ _ _).mpr hy)
  obtain rfl := graphUnique gf hx ((valueIff sm.2.1 _ _ _).mp hu)
  exact ⟨fun hz => (h ⟨z,sm.2.1 _ _ hz sy⟩).mp hz,
    fun hz => (h ⟨z,sm.2.1 _ _ hz.2 sk⟩).mpr hz⟩


theorem trim (sm : SetTheory.transitiveModel E S Core.ZFC)
    (fr : Fragment E S B k) (kb : E k B) (sk : S k) {W h : M}
    (sw : S W) (wb : E W B) (kw : setIncl E k W) (sh : S h) (gh : graphOn E h k) :
    ∃ l, S l ∧ E l B ∧ graphOn E l k ∧
      ∀ i x, graphValue E h i x → E x W → graphValue E l i x := by
  let K : S := ⟨k,sk⟩
  let F : S := ⟨h,sh⟩
  let A : S := ⟨W,sw⟩
  let : Nonempty S := ⟨K⟩
  let R := sub E S
  have zf : modelsZF R := fun _ h => sm.2.2 _ (.inr h)
  let P := fun i y => ∃ x, graphValue R F i x ∧ ((R x A ∧ y = x) ∨ (¬ R x A ∧ y = i))
  have dp : Def₂ R P := by
    intro α i y
    obtain ⟨φ,hφ⟩ := Syntax.modifyForm.{u} (0 : Fin 5) 1 2 3 4
    exact ⟨Fin 5,inferInstance,φ,![.inr F,.inr A,.inl i,.inl i,.inl y],
      fun s => hφ ⟨S,inferInstance,R⟩ _⟩
  have G := (graphIff sm.2.1 F K).mpr gh
  have tot (i) (hi : R i K) : ∃! y, P i y := by
    obtain ⟨x,hx,u⟩ := G.1.2 i hi
    by_cases a : R x A
    · refine ⟨x,⟨x,hx,.inl ⟨a,rfl⟩⟩,?_⟩
      rintro y ⟨z,hz,w⟩
      rw [u _ hz] at w
      exact w.elim And.right (fun n => (n.1 a).elim)
    refine ⟨i,⟨x,hx,.inr ⟨a,rfl⟩⟩,?_⟩
    rintro y ⟨z,hz,w⟩
    rw [u _ hz] at w
    exact w.elim (fun n => (a n.1).elim) And.right
  obtain ⟨l,gl,law⟩ := restriction zf @dp K tot
  have gl' := (graphIff sm.2.1 l K).mp gl
  refine ⟨l.val,l.property,relMem fr kb wb l.property ⟨gl',?_⟩,gl',?_⟩
  · intro i y v
    obtain ⟨si,sy⟩ := valueMem sm.2.1 (f := l) v
    obtain ⟨ik,x,_,w⟩ := (law ⟨i,si⟩ ⟨y,sy⟩).mp ((valueIff sm.2.1 _ _ _).mpr v)
    change R ⟨y,sy⟩ A
    rcases w with w|w
    · rw [w.2]; exact w.1
    rw [w.2]; exact kw _ ik
  intro i x v a
  obtain ⟨si,sx⟩ := valueMem sm.2.1 (f := F) v
  exact (valueIff sm.2.1 l ⟨i,si⟩ ⟨x,sx⟩).mp ((law _ _).mpr
    ⟨(gh.1.1 _).mpr ⟨_,v⟩,_,(valueIff sm.2.1 F _ ⟨x,sx⟩).mpr v,.inl ⟨a,rfl⟩⟩)

open ExtenderTruth (atWorld)
theorem monoTest (Z : modelsZF E) (built : Built E S S k r g)
    (pk : Coding E p k) (pr : Coding E p r) {h b f a l : M}
    (vh : Valid E S k r h b) (vf : Valid E S k r f a) (vl : Valid E S k r l a)
    (hit : Atom E p k g E h b f a)
    (keep : ∀ i j x y z, graphValue E h i x → graphValue E f j y →
      graphValue E l j z → E x y → E x z) : Atom E p k g E h b l a := by
  obtain ⟨_,_,B,H,F,q,e,rfl,rfl,rfl,_,_,graph,fr,_⟩ := built
  let pack {f a : M} (v : Valid E S B.κ.val B.support.val f a) : ExtenderTruth.Rep B :=
    (e.fn f v.1 v.2.1,e.seed a v.2.2)
  have test {m c : M} (v : Valid E S B.κ.val B.support.val m c) :=
    (ExtenderTruth.memIff fr F (pack vh) (pack v)).symm.trans
      ((e.atomMem graph (pack vh).1 (pack v).1 (pack vh).2 (pack v).2).trans
        (atomSame Z e.pk pk e.pr pr vh.2.2 v.2.2))
  apply (test vl).mp
  refine ((test vf).mpr hit).mono fun w hw => ?_
  rw [e.ps] at hw ⊢
  exact keep _ _ _ _ _ (e.read (pack vh).1 (w (pack vh).2))
    (e.read (pack vf).1 (w (pack vf).2)) (e.read (pack vl).1 (w (pack vl).2)) hw

/-- In the upward direction replace a successful test function by one with values
in a transitive container of the representative. Equality to an identity seed
is handled by substitution. Downward, intersect the representative values
with k and test membership first on the identity seeds. -/
theorem presentCut (Z : modelsZF E) (sm : SetTheory.transitiveModel E S Core.ZFC)
    (built : Built E S S k r g) (lev : Level E S β B) (fr : Fragment E S B k)
    (kb : E k B) (pk : Coding E p k) (pr : Coding E p r)
    {d X : M} (dom : ∀ x, E x d ↔ S x ∧ setIncl E x k) (db : E d B)
    (xr : setIncl E X r) :
    Present E (fun x => E x B) p k r g X ↔ Present E S p k r g X := by
  have bs : ∀ x, E x B → S x := fun _ h => sm.2.1 _ _ h lev.2.1
  have tests := ActiveStep.fullTests Z sm built pk pr
  have ident {I : M} (si : S I) (gi : graphOn E I k) (id : ∀ i, E i k → graphValue E I i i) :
      E I B := by
    refine relMem fr kb kb si ⟨gi,?_⟩
    intro i y v
    have ik := (gi.1.1 _).mpr ⟨_,v⟩
    rwa [graphUnique gi v (id i ik)]
  constructor
  · rintro ⟨I,f,a,ib,gi,id,fb,gf,ar,law⟩
    have vf : Valid E S k r f a := ⟨bs _ fb,gf,ar⟩
    obtain ⟨W,wb,tr,fw⟩ := container sm lev fb
    have kw : setIncl E k W := by
      intro i hi
      obtain ⟨x,hx⟩ := (gf.1.1 i).mp hi
      exact (insideValues tr fw hx).1
    refine ⟨I,f,a,bs _ ib,gi,id,bs _ fb,gf,ar,?_⟩
    intro h b sh gh br
    have vh : Valid E S k r h b := ⟨sh,gh,br⟩
    constructor
    · intro hit
      obtain ⟨l,sl,lb,gl,agree⟩ := trim sm fr kb (bs _ kb) (bs _ wb) wb kw sh gh
      have vl : Valid E S k r l b := ⟨sl,gl,br⟩
      have eq := tests.modify _ _ _ _ _ vf vh vl hit fun i j x y u v xy =>
        agree i x u (tr y (insideValues tr fw v).2 x xy)
      obtain ⟨c,cx,hc⟩ := (law l b lb gl br).mp ((tests.subst _ _ _ _ _ _ vh vl vf eq).mp hit)
      have vi : Valid E S k r I c := ⟨bs _ ib,gi,xr _ cx⟩
      refine ⟨c,cx,(tests.ext _ _ _ _ vh vi).mpr fun m e vm => ?_⟩
      exact ((tests.ext _ _ _ _ vh vl).mp eq m e vm).trans
        ((tests.ext _ _ _ _ vl vi).mp hc m e vm)
    rintro ⟨c,cx,eq⟩
    have vi : Valid E S k r I c := ⟨bs _ ib,gi,xr _ cx⟩
    exact (tests.subst _ _ _ _ _ _ vh vi vf eq).mpr ((law I c ib gi vi.2.2).mpr
      ⟨c,cx,(tests.ext _ _ _ _ vi vi).mpr fun _ _ _ => Iff.rfl⟩)
  rintro ⟨I,f,a,si,gi,id,sf,gf,ar,law⟩
  obtain ⟨l,sl,gl,cut⟩ := clip sm (bs _ kb) sf gf
  have lb : E l B := by
    refine relMem fr kb db sl ⟨gl,?_⟩
    intro i y v
    obtain ⟨x,hx⟩ := (gf.1.1 i).mp ((gl.1.1 i).mpr ⟨_,v⟩)
    exact (dom y).mpr ⟨(valueMem sm.2.1 (f := ⟨l,sl⟩) v).2,
      fun z hz => ((cut i x y hx v z).mp hz).2⟩
  have vf : Valid E S k r f a := ⟨sf,gf,ar⟩
  have vl : Valid E S k r l a := ⟨sl,gl,ar⟩
  refine ⟨I,l,a,ident si gi id,gi,id,lb,gl,ar,?_⟩
  intro h b hb gh br
  have vh : Valid E S k r h b := ⟨bs _ hb,gh,br⟩
  constructor
  · intro hit
    exact (law h b vh.1 gh br).mp (monoTest Z built pk pr vh vl vf hit
      fun i j x y z _ v w xy => ((cut j z y w v x).mp xy).1)
  rintro ⟨c,cx,eq⟩
  have vi : Valid E S k r I c := ⟨si,gi,xr _ cx⟩
  have hit := (tests.subst _ _ _ _ _ _ vh vi vf eq).mp
    ((law h b vh.1 gh br).mpr ⟨c,cx,eq⟩)
  apply (tests.subst _ _ _ _ _ _ vh vi vl eq).mpr
  apply monoTest Z built pk pr vi vf vl hit
  intro i j x y z u v w xy
  have ik := (gi.1.1 _).mpr ⟨_,u⟩
  exact (cut j y z v w x).mpr ⟨xy,(graphUnique gi u (id i ik)).symm ▸ ik⟩


theorem pairAbs (d : Down E S) (p x y z : S) :
    Pair (sub E S) p x y z ↔ Pair E p.val x.val y.val z.val := by
  constructor
  · rintro ⟨t,h,v⟩
    exact ⟨_,pairUp d h,(valueIff d _ _ _).mp v⟩
  rintro ⟨t,h,v⟩
  exact ⟨⟨t,(valueMem d (f := p) v).1⟩,pairDown d h,(valueIff d _ _ _).mpr v⟩

theorem pairOut (d : Down E S) (p : S) {x y z : M} (h : Pair E p.val x y z) : S z := by
  obtain ⟨_,_,v⟩ := h
  exact (valueMem d (f := p) v).2

theorem codeAbs (Z : modelsZF E) (d : Down E S) (p a : S) :
    Coding (sub E S) p a ↔ Coding E p.val a.val := by
  let : Nonempty S := ⟨a⟩
  let lift (x) (h : E x a.val) : S := ⟨x,d _ _ h a.property⟩
  constructor
  · rintro ⟨ord,tot,onto,bd,cmp⟩
    refine ⟨(ordIff Z d _).mp ord,?_,?_,?_,?_⟩
    · intro x y hx hy
      obtain ⟨z,h,u⟩ := tot (lift x hx) (lift y hy) hx hy
      exact ⟨_,(pairAbs d _ _ _ _).mp h,fun w v =>
        congrArg Subtype.val (u ⟨w,pairOut d p v⟩ ((pairAbs d _ _ _ _).mpr v))⟩
    · intro z hz
      obtain ⟨x,y,hx,hy,h⟩ := onto (lift z hz) hz
      exact ⟨_,_,hx,hy,(pairAbs d _ _ _ _).mp h⟩
    · intro x y z hx hy h
      exact bd (lift x hx) (lift y hy) ⟨z,pairOut d p h⟩ hx hy ((pairAbs d _ _ _ _).mpr h)
    intro x y z b c w hx hy hb hc h v
    obtain ⟨eq,lt⟩ := cmp (lift x hx) (lift y hy) ⟨z,pairOut d p h⟩
      (lift b hb) (lift c hc) ⟨w,pairOut d p v⟩ hx hy hb hc
      ((pairAbs d _ _ _ _).mpr h) ((pairAbs d _ _ _ _).mpr v)
    exact ⟨Subtype.ext_iff.symm.trans (eq.trans (and_congr Subtype.ext_iff Subtype.ext_iff)),
      lt.trans (SupplierModel.before _ _ _ _)⟩
  rintro ⟨ord,tot,onto,bd,cmp⟩
  refine ⟨(ordIff Z d _).mpr ord,?_,?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨z,h,u⟩ := tot _ _ hx hy
    exact ⟨⟨z,pairOut d p h⟩,(pairAbs d _ _ _ _).mpr h,
      fun w v => Subtype.ext (u _ ((pairAbs d _ _ _ _).mp v))⟩
  · intro z hz
    obtain ⟨x,y,hx,hy,h⟩ := onto _ hz
    exact ⟨lift x hx,lift y hy,hx,hy,(pairAbs d _ _ _ _).mpr h⟩
  · intro x y z hx hy h
    exact bd _ _ _ hx hy ((pairAbs d _ _ _ _).mp h)
  intro x y z b c w hx hy hb hc h v
  obtain ⟨eq,lt⟩ := cmp _ _ _ _ _ _ hx hy hb hc ((pairAbs d _ _ _ _).mp h)
    ((pairAbs d _ _ _ _).mp v)
  exact ⟨Subtype.ext_iff.trans (eq.trans (and_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)),
    lt.trans (SupplierModel.before _ _ _ _).symm⟩

theorem reCode {a q : M} (c : Coding E p a)
    (same : ∀ x y z, E x a → E y a → (Pair E q x y z ↔ Pair E p x y z)) : Coding E q a := by
  refine ⟨c.1,?_,?_,?_,?_⟩
  · intro x y hx hy
    simp only [same x y _ hx hy]
    exact c.2.1 _ _ hx hy
  · intro z hz
    obtain ⟨x,y,hx,hy,h⟩ := c.2.2.1 z hz
    exact ⟨x,y,hx,hy,(same _ _ _ hx hy).mpr h⟩
  · intro x y z hx hy h
    exact c.2.2.2.1 _ _ _ hx hy ((same _ _ _ hx hy).mp h)
  intro x y z b l w hx hy hb hl h v
  exact c.2.2.2.2 _ _ _ _ _ _ hx hy hb hl ((same _ _ _ hx hy).mp h)
    ((same _ _ _ hb hl).mp v)

/-- Only entries indexed by the support square are retained. Coding imposes
no condition on the other entries of the original set. -/
theorem smallCode (Z : modelsZF E) (sm : SetTheory.transitiveModel E S Core.ZFC)
    (fr : Fragment E S B k) (sk : S k) (sr : S r) (rb : E r B) (kr : E k r)
    (sp : S p) (pk : Coding E p k) (pr : Coding E p r) :
    ∃ q, E q B ∧ Coding E q k ∧ Coding E q r := by
  let R : S := ⟨r,sr⟩
  let K : S := ⟨k,sk⟩
  let P : S := ⟨p,sp⟩
  let : Nonempty S := ⟨R⟩
  let e := sub E S
  have zf : modelsZF e := fun _ h => sm.2.2 _ (.inr h)
  have d : Down E S := sm.2.1
  have cr := (codeAbs Z d P R).mpr pr
  obtain ⟨A,prod,_⟩ := existsProduct e zf R R
  have ab : E A.val B := by
    apply fr.2.2.1 r r _ rb rb A.property
    intro t ht
    obtain ⟨x,hx,y,hy,h⟩ := (prod ⟨t,d _ _ ht A.property⟩).mp ht
    exact ⟨_,hx,_,hy,pairUp d h⟩
  have read {x y t z} (xy : kuratowski e x y t) : graphValue e P t z ↔ Pair e P x y z := by
    refine ⟨fun v => ⟨_,xy,v⟩,?_⟩
    rintro ⟨w,h,v⟩
    rwa [(pairExists e zf x y).unique xy h]
  have tot (t) (ht : e t A) : ∃! z, graphValue e P t z := by
    obtain ⟨x,hx,y,hy,h⟩ := (prod t).mp ht
    simp only [read h]
    exact cr.2.1 _ _ hx hy
  obtain ⟨q,gq,law⟩ := restriction zf (S := graphValue e P) (fun i y => graphC e P i y) A tot
  have same (x y z : S) (hx : e x R) (hy : e y R) : Pair e q x y z ↔ Pair e P x y z := by
    constructor
    · rintro ⟨t,h,v⟩
      exact ⟨_,h,((law _ _).mp v).2⟩
    rintro ⟨t,h,v⟩
    exact ⟨_,h,(law _ _).mpr ⟨(prod t).mpr ⟨x,hx,y,hy,h⟩,v⟩⟩
  refine ⟨q.val,relMem fr ab rb q.property ⟨(graphIff d q A).mp gq,?_⟩,
    (codeAbs Z d q K).mp (reCode ((codeAbs Z d P K).mpr pk) fun x y z hx hy =>
      same x y z (cr.1.1 _ kr _ hx) (cr.1.1 _ kr _ hy)),
    (codeAbs Z d q R).mp (reCode cr same)⟩
  intro t y v
  obtain ⟨st,sy⟩ := valueMem d (f := q) v
  obtain ⟨ta,w⟩ := (law ⟨t,st⟩ ⟨y,sy⟩).mp ((valueIff d _ _ _).mpr v)
  obtain ⟨x,hx,z,hz,h⟩ := (prod _).mp ta
  exact cr.2.2.2.1 _ _ _ hx hz ⟨_,h,w⟩


theorem tupleChange (Z : modelsZF E) {q a n f y : M} (pa : Coding E p a) (qa : Coding E q a)
    (t : Tuple E p a n f y) : Tuple E q a n f y := by
  obtain ⟨hf,c,i,ni,hc,v⟩ := t
  exact ⟨hf,c,i,ni,InternalStages.changeFold Z pa qa hf hc,v⟩

theorem preservesCut (Z : modelsZF E) (sm : SetTheory.transitiveModel E S Core.ZFC)
    (lev : Level E S β B) (fr : Fragment E S B k) (ob : E o B)
    (kb : E k B) (rb : E r B) (gb : E g B)
    {q : M} (pk : Coding E p k) (pr : Coding E p r) (qk : Coding E q k) (qr : Coding E q r)
    (pres : Preserves E S o p k r g) :
    Preserves E (fun x => E x B) o q k r g := by
  have bs : ∀ x, E x B → S x := fun _ h => sm.2.1 _ _ h lev.2.1
  obtain ⟨⟨d,dom,gd⟩,img,v,id,eq,mem,ops⟩ := pres
  have down : Down E {x | E x B} := fun _ _ h t => fr.1 _ t _ h
  have binary (R : M → M → Prop) {X Y : M} (h : Binary E p k X R ∧ Binary E p r Y R) :
      Binary E q k X R ∧ Binary E q r Y R :=
    ⟨fun i j z hi hj u => h.1 _ _ _ hi hj (InternalStages.changePair Z qk pk hi hj u),
      fun i j z hi hj u => h.2 _ _ _ hi hj (InternalStages.changePair Z qr pr hi hj u)⟩
  obtain ⟨X,Y,w,t⟩ := eq
  obtain ⟨U,V,l,m⟩ := mem
  refine ⟨⟨d,fun x => (dom x).trans ⟨fun h => ⟨fr.2.1 _ _ kb h.1 h.2,h.2⟩,
    fun h => ⟨bs _ h.1,h.2⟩⟩,gd⟩,fun x y u =>
    ⟨(valueMem down (f := ⟨g,gb⟩) u).2,(img x y u).2⟩,v,id,
    ⟨X,Y,w,binary Eq t⟩,⟨U,V,l,binary E m⟩,?_⟩
  intro x y u
  obtain ⟨neg,inter,rest⟩ := ops _ _ u
  refine ⟨neg,inter,?_⟩
  intro n hn nz
  obtain ⟨substi,proj⟩ := rest _ hn nz
  have nb := fr.1 _ ob _ hn
  have subst {a m f L H : M} (ab : E a B) (pa : Coding E p a) (qa : Coding E q a)
      (s : Substitution E S p a n m f L H) : Substitution E (fun x => E x B) q a n m f L H := by
    intro t y tb ht
    apply (s _ _ (bs _ tb) (tupleChange Z qa pa ht)).trans
    constructor
    · rintro ⟨w,z,sw,hw,hz,ok⟩
      exact ⟨_,_,relMem fr nb ab sw hw.1,tupleChange Z pa qa hw,hz,ok⟩
    rintro ⟨w,z,wb,hw,hz,ok⟩
    exact ⟨_,_,bs _ wb,tupleChange Z qa pa hw,hz,ok⟩
  have project {a i L H : M} (pa : Coding E p a) (qa : Coding E q a)
      (s : Projection E S p a n i L H) : Projection E (fun x => E x B) q a n i L H := by
    intro t y tb ht
    have ya : E y a := by
      obtain ⟨_,c,j,_,h,w⟩ := ht
      exact h.1.2 _ _ w
    apply (s _ _ (bs _ tb) (tupleChange Z qa pa ht)).trans
    constructor
    · rintro ⟨b,z,w,h,zb,hp,hw⟩
      exact ⟨_,_,_,h,zb,InternalStages.changePair Z pa qa ya (pa.1.1 _ (ht.1.2 _ _ h) _ zb) hp,hw⟩
    rintro ⟨b,z,w,h,zb,hp,hw⟩
    exact ⟨_,_,_,h,zb,InternalStages.changePair Z qa pa ya (pa.1.1 _ (ht.1.2 _ _ h) _ zb) hp,hw⟩
  constructor
  · intro m f hm fb hf
    obtain ⟨A,C,h,s,t⟩ := substi _ _ hm (bs _ fb) hf
    exact ⟨_,_,h,subst kb pk qk s,subst rb pr qr t⟩
  intro i hi
  obtain ⟨A,C,h,s,t⟩ := proj i hi
  exact ⟨_,_,h,project pk qk s,project pr qr t⟩

/-- Legality before taking the hull. Use the full supplier as its own parent
for the auxiliary atomic tests, and the actual parent for subset agreement. -/
theorem original (Z : SetTheory.models E Core.ZFC) (ho : Omega.leastInductive E o)
    (sm : SetTheory.transitiveModel E S Core.ZFC) (lev : Level E S β B)
    (fr : Fragment E S B k) (rb : E r B) (gb : E g B)
    {P : Set M} {A γ : M} (pm : SetTheory.transitiveModel E P Core.ZFC)
    (lp : Level E P γ A) (fp : Fragment E P A k)
    (leg : Legal E S P o k r g) :
    Legal E (fun x => E x B) (fun x => E x A) o k r g := by
  have zf : modelsZF E := fun _ h => Z _ (.inr h)
  obtain ⟨sk,sr,sg,_,kr,agree,ina,rest⟩ := leg
  have self : Legal E S S o k r g := ⟨sk,sr,sg,sk,kr,fun _ _ => Iff.rfl,ina,rest⟩
  have built := supplierOf zf ho sm sm self
    (fun _ _ _ frame pres _ ag => Frame.preserves zf frame pres ag sm ho)
    (parentFragment ParentFragment.fragment E Z _ _ sm sm)
  have bs : ∀ x, E x B → S x := fun _ h => sm.2.1 _ _ h lev.2.1
  have kb := fr.1 _ rb _ kr
  have ka : E k A := fp.2.2.2.choose
  have ob := fr.1 _ rb _ ina.2.1
  refine ⟨kb,rb,gb,ka,kr,fun x hx => ⟨fun h => fp.2.1 _ _ ka ((agree _ hx).mp (bs _ h)) hx,
    fun h => fr.2.1 _ _ kb ((agree _ hx).mpr (pm.2.1 _ _ h lp.2.1)) hx⟩,
    ⟨ina.1,ina.2.1,fun d f hd hf => ina.2.2.1 d f hd (bs _ hf),?_⟩,?_⟩
  · rintro d hd ⟨f,hf,t⟩
    exact ina.2.2.2 d hd ⟨f,bs _ hf,t⟩
  obtain ⟨p,sp,pk,pr,pres,comp,miss,least⟩ := rest
  obtain ⟨q,qb,qk,qr⟩ := smallCode zf sm fr sk sr rb kr sp pk pr
  refine ⟨q,qb,qk,qr,preservesCut zf sm lev fr ob kb rb gb pk pr qk qr pres,?_,?_,?_⟩
  · rintro L lb gl sub ⟨f,c,fb,cb,hf,hc,law⟩
    obtain ⟨u,v,su,sv,hu,hv,w⟩ := comp L (bs _ lb) gl sub
      ⟨f,c,bs _ fb,bs _ cb,hf,InternalStages.changeFold zf qr pr hf hc,law⟩
    exact ⟨u,v,relMem fr ob kb su hu,relMem fr ob kb sv hv.1,hu,
      InternalStages.changeFold zf pk qk hu hv,w⟩
  all_goals
    obtain ⟨d,dom,gd⟩ := pres.1
    obtain ⟨W,wb,tr,gw⟩ := container sm lev gb
    have db := fr.2.1 W d wb (powerIn zf sm sk dom) (fun x hx => by
      obtain ⟨y,v⟩ := (gd.1.1 x).mp hx
      exact (insideValues tr gw v).1)
    have test {X} (xr : setIncl E X r) :
        Present E (fun x => E x B) q k r g X ↔ Present E S p k r g X := by
      apply (presentCut zf sm built lev fr kb qk qr dom db xr).trans
      unfold Present
      apply exists_congr; intro I
      apply exists_congr; intro f
      apply exists_congr; intro a
      iterate 6 apply and_congr_right; intro _
      apply forall_congr'; intro h
      apply forall_congr'; intro b
      iterate 3 apply forall_congr'; intro _
      apply iff_congr
      · exact atomSame zf qk pk qr pr (by assumption) (by assumption)
      apply exists_congr; intro c
      exact and_congr_right fun hc => atomSame zf qk pk qr pr (by assumption) (xr c hc)
  · obtain ⟨X,sx,xr,bad⟩ := miss
    exact ⟨X,fr.2.1 _ _ rb sx xr,xr,fun h => bad ((test xr).mp h)⟩
  rintro a ar ⟨X,xb,xa,bad⟩
  exact least a ar ⟨X,bs _ xb,xa,fun h => bad ((test (fun z hz => pr.1.1 _ ar _ (xa z hz))).mpr h)⟩


open private indBy from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private graphExt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

section
variable (d : Down E S)
include d

theorem nextAbs (i j : S) : Next (sub E S) i j ↔ Next E i.val j.val :=
  ⟨fun h => nextUp d h,fun h z => (h z.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)⟩

theorem zeroAbs (i : S) : InternalIteration.Zero (sub E S) i ↔ InternalIteration.Zero E i.val :=
  ⟨fun h z hz => h ⟨z,d _ _ hz i.property⟩ hz, fun h z => h z.val⟩

theorem intoAbs (f n a : S) : Into (sub E S) f n a ↔ Into E f.val n.val a.val := by
  refine and_congr (graphIff d _ _) ⟨?_,fun h _ _ u => h _ _ ((valueIff d _ _ _).mp u)⟩
  intro h i y v
  obtain ⟨si,sy⟩ := valueMem d (f := f) v
  exact h ⟨i,si⟩ ⟨y,sy⟩ ((valueIff d _ _ _).mpr v)

theorem foldAbs (p a f n c : S) :
    Fold (sub E S) p a f n c ↔ Fold E p.val a.val f.val n.val c.val := by
  refine and_congr (intoAbs d _ _ _) ⟨?_,?_⟩
  · intro h i hi
    let I : S := ⟨i,d _ _ hi n.property⟩
    obtain ⟨x,y,v,w,z,t⟩ := h I hi
    refine ⟨_,_,(valueIff d _ _ _).mp v,(valueIff d _ _ _).mp w,
      fun e => congrArg Subtype.val (z ((zeroAbs d I).mpr e)),?_⟩
    intro j hj
    let J : S := ⟨j,d _ _ ((hj j).mpr (.inr rfl)) I.property⟩
    obtain ⟨u,r,s⟩ := t J ((nextAbs d J I).mpr hj)
    exact ⟨_,(valueIff d _ _ _).mp r,(pairAbs d _ _ _ _).mp s⟩
  intro h i hi
  obtain ⟨x,y,v,w,z,t⟩ := h _ hi
  refine ⟨⟨x,(valueMem d (f := f) v).2⟩,⟨y,(valueMem d (f := c) w).2⟩,
    (valueIff d _ _ _).mpr v,(valueIff d _ _ _).mpr w,
    fun e => Subtype.ext (z ((zeroAbs d i).mp e)),?_⟩
  intro j hj
  obtain ⟨u,r,s⟩ := t _ ((nextAbs d j i).mp hj)
  exact ⟨⟨u,(valueMem d (f := c) r).2⟩,(valueIff d _ _ _).mpr r,(pairAbs d _ _ _ _).mpr s⟩
end

def Extend (E : M → M → Prop) :=
  ∀ f n m a x, Into E f n a → Next E n m → E x a →
    ∃ h, graphOn E h m ∧ graphValue E h n x ∧
      ∀ i y, graphValue E f i y → graphValue E h i y

open Syntax in
theorem extendForm : Express.{u} (fun W (_ : Fin 1 → W.carrier) => Extend W.rel) := by
  unfold Extend
  repeat' first
    | apply intoForm | apply NextForm | apply member | apply graph | apply value
    | apply both | apply implies | apply allQ | apply Syntax.someQ

theorem extendRank (Z : modelsZF E) {v : M} (bv : Bound E v) (d : Down E {x | E x v}) :
    Extend (sub E {x | E x v}) := by
  intro f n m a x hf nm xa
  have gf := (intoAbs d f n a).mp hf
  have next := (nextAbs d n m).mp nm
  obtain ⟨h,gh,w,t⟩ := appendGraph Z gf.1 next x.val
  have hv := Limit.graphBelow bv m.property a.property gh (by
    intro i y u
    apply Or.inl
    rcases (next i).mp ((gh.1.1 _).mpr ⟨_,u⟩) with hi|e
    · exact gf.2 _ _ ((t i hi y).mp u)
    subst i
    rw [graphUnique gh u w]; exact xa)
  exact ⟨⟨h,hv⟩,(graphIff d _ _).mpr gh,(valueIff d _ _ _).mpr w,
    fun i y u => (valueIff d _ _ _).mpr ((t _ ((hf.1.1.1 i).mpr ⟨_,u⟩) _).mpr
      ((valueIff d _ _ _).mp u))⟩

def FinClosed (E : M → M → Prop) (T o : M) :=
  ∀ n, E n o → ∀ a f, E a T → Into E f n a → E f T

/-- The reflected one-step extension property yields closure under every
internally finite graph into a member of T. Induction takes place in M. -/
theorem finClosed (Z : modelsZF E) (ho : Omega.leastInductive E o)
    {T : M} (d : Down E {x | E x T}) (ot : E o T) (ext : Extend (sub E {x | E x T})) :
    FinClosed E T o := by
  let P (n : M) := E n o → ∀ a f, E a T → Into E f n a → E f T
  have expr : Syntax.Express.{u} (fun W (s : Option (Fin 2) → W.carrier) =>
      W.rel (s none) (s (some 0)) → ∀ a f, W.rel a (s (some 1)) →
      Into W.rel f (s none) a → W.rel f (s (some 1))) := by
    repeat' first | apply Syntax.intoForm | apply Syntax.member | apply Syntax.implies | apply Syntax.allQ
  obtain ⟨φ,hφ⟩ := expr
  suffices ∀ n, E n o → P n from fun n hn => this n hn hn
  apply indBy Z ho P φ ![o,T] (fun n => hφ ⟨M,inferInstance,E⟩ _)
  · intro z hz zo a f _ hf
    have eq := graphExt Z hf.1 (emptyGraph hz) fun i y =>
      ⟨fun u => (hz i ((hf.1.1.1 i).mpr ⟨_,u⟩)).elim, fun ⟨w,h,_⟩ => (hz w h).elim⟩
    rw [eq]; exact d _ _ zo ot
  intro n m hn nm ih hm a f at' hf
  let N : {x // E x T} := ⟨n,d _ _ hn ot⟩
  let L : {x // E x T} := ⟨m,d _ _ hm ot⟩
  let A : {x // E x T} := ⟨a,at'⟩
  obtain ⟨g,gg,law⟩ := restrictGraph Z hf.1 (B := n) (fun i hi => (nm i).mpr (.inl hi))
  have ig : Into E g n a := ⟨gg,fun i y v => hf.2 _ _ ((law _ _).mp v).2⟩
  obtain ⟨x,v⟩ := (hf.1.1.1 n).mp ((nm n).mpr (.inr rfl))
  let X : {x // E x T} := ⟨x,d _ _ (hf.2 _ _ v) at'⟩
  let G : {x // E x T} := ⟨g,ih hn a g at' ig⟩
  obtain ⟨h,gh,w,keep⟩ := ext G N L A X ((intoAbs d _ _ _).mpr ig)
    ((nextAbs d _ _).mpr nm) (hf.2 _ _ v)
  have gh' := (graphIff d h L).mp gh
  have inc (i y) (u : graphValue E f i y) : graphValue E h.val i y := by
    rcases (nm i).mp ((hf.1.1.1 i).mpr ⟨_,u⟩) with hi|e
    · let I : {x // E x T} := ⟨i,d _ _ hi N.property⟩
      let Y : {x // E x T} := ⟨y,d _ _ (hf.2 _ _ u) at'⟩
      exact (valueIff d _ _ _).mp (keep I Y ((valueIff d _ _ _).mpr ((law i y).mpr ⟨hi,u⟩)))
    subst i
    rw [graphUnique hf.1 u v]; exact (valueIff d _ _ _).mp w
  have eq : f = h.val := by
    apply graphExt Z hf.1 gh'
    intro i y
    refine ⟨inc i y,fun u => ?_⟩
    obtain ⟨z,hz⟩ := (hf.1.1.1 i).mp ((gh'.1.1 i).mpr ⟨_,u⟩)
    rwa [graphUnique gh' u (inc _ _ hz)]
  rw [eq]; exact h.property


section
variable (d : Down E S)
include d

theorem allMem {P : S → Prop} {Q : M → Prop} (a : S)
    (h : ∀ x : S, E x.val a.val → (P x ↔ Q x.val)) :
    (∀ x, sub E S x a → P x) ↔ ∀ x, E x a.val → Q x :=
  ⟨fun f x u => (h ⟨x,d _ _ u a.property⟩ u).mp (f _ u),
    fun f x u => (h x u).mpr (f _ u)⟩

theorem exMem {P : S → Prop} {Q : M → Prop} (a : S)
    (h : ∀ x : S, E x.val a.val → (P x ↔ Q x.val)) :
    (∃ x, sub E S x a ∧ P x) ↔ ∃ x, E x a.val ∧ Q x := by
  constructor
  · rintro ⟨x,hx,p⟩
    exact ⟨_,hx,(h x hx).mp p⟩
  rintro ⟨x,hx,q⟩
  exact ⟨⟨x,d _ _ hx a.property⟩,hx,(h _ hx).mpr q⟩

theorem allVal {P : S → S → Prop} {Q : M → M → Prop} (f : S)
    (h : ∀ x y : S, P x y ↔ Q x.val y.val) :
    (∀ x y, graphValue (sub E S) f x y → P x y) ↔
      ∀ x y, graphValue E f.val x y → Q x y := by
  constructor
  · intro l x y v
    obtain ⟨sx,sy⟩ := valueMem d (f := f) v
    exact (h ⟨x,sx⟩ ⟨y,sy⟩).mp (l _ _ ((valueIff d _ _ _).mpr v))
  intro l x y v
  exact (h _ _).mpr (l _ _ ((valueIff d _ _ _).mp v))

theorem exVal {P : S → S → Prop} {Q : M → M → Prop} (f : S)
    (h : ∀ x y : S, P x y ↔ Q x.val y.val) :
    (∃ x y, graphValue (sub E S) f x y ∧ P x y) ↔
      ∃ x y, graphValue E f.val x y ∧ Q x y := by
  constructor
  · rintro ⟨x,y,v,p⟩
    exact ⟨_,_,(valueIff d _ _ _).mp v,(h _ _).mp p⟩
  rintro ⟨x,y,v,q⟩
  obtain ⟨sx,sy⟩ := valueMem d (f := f) v
  exact ⟨⟨x,sx⟩,⟨y,sy⟩,(valueIff d _ _ _).mpr v,(h _ _).mpr q⟩

theorem binaryAbs (p a X : S) (R : M → M → Prop) (r : S → S → Prop)
    (rel : ∀ x y, r x y ↔ R x.val y.val) :
    Binary (sub E S) p a X r ↔ Binary E p.val a.val X.val R := by
  constructor
  · intro h x y z hx hy v
    let i : S := ⟨x,d _ _ hx a.property⟩
    let j : S := ⟨y,d _ _ hy a.property⟩
    exact (h i j ⟨z,pairOut d p v⟩ hx hy ((pairAbs d _ _ _ _).mpr v)).trans (rel i j)
  intro h x y z hx hy v
  exact (h _ _ _ hx hy ((pairAbs d _ _ _ _).mp v)).trans (rel _ _).symm

theorem atomAbs (p k g f a h b : S) (R : M → M → Prop) (r : S → S → Prop)
    (rel : ∀ x y, r x y ↔ R x.val y.val) :
    Atom (sub E S) p k g r f a h b ↔ Atom E p.val k.val g.val R f.val a.val h.val b.val := by
  have test (X : S) := binaryAbs d p k X
    (fun i j => ∃ x y, graphValue E f.val i x ∧ graphValue E h.val j y ∧ R x y)
    (fun i j => ∃ x y, graphValue (sub E S) f i x ∧ graphValue (sub E S) h j y ∧ r x y)
    (by
      intro i j
      constructor
      · rintro ⟨x,y,u,v,w⟩
        exact ⟨_,_,(valueIff d _ _ _).mp u,(valueIff d _ _ _).mp v,(rel _ _).mp w⟩
      rintro ⟨x,y,u,v,w⟩
      exact ⟨⟨x,(valueMem d (f := f) u).2⟩,⟨y,(valueMem d (f := h) v).2⟩,
        (valueIff d _ _ _).mpr u,(valueIff d _ _ _).mpr v,(rel _ _).mpr w⟩)
  constructor
  · rintro ⟨X,Y,z,u,v,w,t⟩
    exact ⟨_,_,_,(valueIff d _ _ _).mp u,(pairAbs d _ _ _ _).mp v,w,(test X).mp t⟩
  rintro ⟨X,Y,z,u,v,w,t⟩
  obtain ⟨sx,sy⟩ := valueMem d (f := g) u
  exact ⟨⟨X,sx⟩,⟨Y,sy⟩,⟨z,d _ _ w sy⟩,(valueIff d _ _ _).mpr u,
    (pairAbs d _ _ _ _).mpr v,w,(test _).mpr t⟩

theorem missingAbs (A p k r g l : S) :
    Missing (sub E S) (fun x => sub E S x A) p k r g l ↔
    Missing E (fun x => E x A.val) p.val k.val r.val g.val l.val := by
  unfold Missing
  apply exMem d A
  intro X _
  apply and_congr (inclIff d X l)
  apply not_congr
  have test (I f a : S) :
      (∀ h b, sub E S h A → graphOn (sub E S) h k → sub E S b r →
        (Atom (sub E S) p k g (sub E S) h b f a ↔
          ∃ c, sub E S c X ∧ Atom (sub E S) p k g Eq h b I c)) ↔
      ∀ h b, E h A.val → graphOn E h k.val → E b r.val →
        (Atom E p.val k.val g.val E h b f.val a.val ↔
          ∃ c, E c X.val ∧ Atom E p.val k.val g.val Eq h b I.val c) := by
    have w (h b : S) := iff_congr (atomAbs d p k g h b f a E (sub E S) (fun _ _ => Iff.rfl))
      (exMem d X (fun c _ => atomAbs d p k g h b I c Eq Eq (fun _ _ => Subtype.ext_iff)))
    constructor
    · intro t h b ha gh br
      let H : S := ⟨h,d _ _ ha A.property⟩
      let B : S := ⟨b,d _ _ br r.property⟩
      exact (w H B).mp (t H B ha ((graphIff d _ _).mpr gh) br)
    exact fun t h b ha gh br => (w _ _).mpr (t _ _ ha ((graphIff d _ _).mp gh) br)
  constructor
  · rintro ⟨I,f,a,ia,gi,id,fa,gf,ar,t⟩
    exact ⟨_,_,_,ia,(graphIff d _ _).mp gi,(allMem d k (fun i _ => valueIff d I i i)).mp id,
      fa,(graphIff d _ _).mp gf,ar,(test I f a).mp t⟩
  rintro ⟨I,f,a,ia,gi,id,fa,gf,ar,t⟩
  let i : S := ⟨I,d _ _ ia A.property⟩
  let j : S := ⟨f,d _ _ fa A.property⟩
  let b : S := ⟨a,d _ _ ar r.property⟩
  exact ⟨i,j,b,ia,(graphIff d _ _).mpr gi,(allMem d k (fun x _ => valueIff d i x x)).mpr id,
    fa,(graphIff d _ _).mpr gf,ar,(test i j b).mpr t⟩
end


section
variable (d : Down E S)
include d

theorem inaccessibleAbs (Z : modelsZF E) (A o r : S) :
    Inaccessible (sub E S) (fun x => sub E S x A) o r ↔
      Inaccessible E (fun x => E x A.val) o.val r.val := by
  let : Nonempty S := ⟨A⟩
  refine and_congr (ordIff Z d _) (and_congr Iff.rfl (and_congr ?_ ?_))
  · constructor
    · intro reg a f ar fa gf
      let b : S := ⟨a,d _ _ ar r.property⟩
      let h : S := ⟨f,d _ _ fa A.property⟩
      obtain ⟨x,hx,w⟩ := reg b h ar fa ((intoAbs d _ _ _).mpr gf)
      exact ⟨_,hx,(intoAbs d _ _ _).mp w⟩
    intro reg a f ar fa gf
    obtain ⟨x,hx,w⟩ := reg _ _ ar fa ((intoAbs d _ _ _).mp gf)
    exact ⟨⟨x,d _ _ hx r.property⟩,hx,(intoAbs d _ _ _).mpr w⟩
  apply allMem d r
  intro a _
  apply not_congr
  apply exMem d A
  intro f _
  refine and_congr (graphIff d _ _) (and_congr (allVal d f (fun _ y => inclIff d y a)) ?_)
  constructor
  · intro inj i j y v w
    obtain ⟨si,sy⟩ := valueMem d (f := f) v
    have sj := (valueMem d (f := f) w).1
    exact congrArg Subtype.val (inj ⟨i,si⟩ ⟨j,sj⟩ ⟨y,sy⟩
      ((valueIff d _ _ _).mpr v) ((valueIff d _ _ _).mpr w))
  exact fun inj i j y v w => Subtype.ext (inj _ _ _ ((valueIff d _ _ _).mp v)
    ((valueIff d _ _ _).mp w))

theorem meetsAbs (A o p a L : S) (R : M → M → Prop) (r : S → S → Prop)
    (rel : ∀ x y, r x y ↔ R x.val y.val) :
    Meets (sub E S) (fun x => sub E S x A) o p a L r ↔
      Meets E (fun x => E x A.val) o.val p.val a.val L.val R := by
  constructor
  · rintro ⟨f,c,fa,ca,hf,hc,t⟩
    refine ⟨_,_,fa,ca,(intoAbs d _ _ _).mp hf,(foldAbs d _ _ _ _ _).mp hc,?_⟩
    intro i hi
    obtain ⟨x,y,v,w,h⟩ := t ⟨i,d _ _ hi o.property⟩ hi
    exact ⟨_,_,(valueIff d _ _ _).mp v,(valueIff d _ _ _).mp w,(rel _ _).mp h⟩
  rintro ⟨f,c,fa,ca,hf,hc,t⟩
  let F : S := ⟨f,d _ _ fa A.property⟩
  let C : S := ⟨c,d _ _ ca A.property⟩
  refine ⟨F,C,fa,ca,(intoAbs d _ _ _).mpr hf,(foldAbs d _ _ _ _ _).mpr hc,?_⟩
  intro i hi
  obtain ⟨x,y,v,w,h⟩ := t _ hi
  exact ⟨⟨x,(valueMem d (f := L) v).2⟩,⟨y,(valueMem d (f := C) w).2⟩,
    (valueIff d _ _ _).mpr v,(valueIff d _ _ _).mpr w,(rel _ _).mpr h⟩

theorem completeAbs (A o p k r g : S) :
    InternalIteration.Complete (sub E S) (fun x => sub E S x A) o p k r g ↔
      InternalIteration.Complete E (fun x => E x A.val) o.val p.val k.val r.val g.val := by
  apply allMem d A
  intro L _
  refine imp_congr (graphIff d _ _) (imp_congr (allVal d L (fun _ y => inclIff d y k))
    (imp_congr (meetsAbs d _ _ _ _ _ _ _ ?_) (meetsAbs d _ _ _ _ _ _ _ (fun _ _ => Iff.rfl))))
  intro x y
  constructor
  · rintro ⟨z,v,h⟩
    exact ⟨_,(valueIff d _ _ _).mp v,h⟩
  rintro ⟨z,v,h⟩
  exact ⟨⟨z,(valueMem d (f := g) v).2⟩,(valueIff d _ _ _).mpr v,h⟩

theorem boolAbs (X Y L : S) (op : Prop → Prop → Prop)
    (h : ∀ u v, op u v → u) :
    (∀ z, sub E S z L ↔ op (sub E S z X) (sub E S z Y)) ↔
    ∀ z, E z L.val ↔ op (E z X.val) (E z Y.val) :=
  ⟨fun t z => ⟨fun hz => (t ⟨z,d _ _ hz L.property⟩).mp hz,
    fun hz => (t ⟨z,d _ _ (h _ _ hz) X.property⟩).mpr hz⟩, fun t z => t z.val⟩
end

section
variable {T : M} (d : Down E {x | E x T}) (fc : FinClosed E T o)
local notation "U" => (Subtype (fun x => E x T))
local notation "R" => (sub E (fun x => E x T))
include d fc

/-- The fold graph lives in T by finite closure, even though Tuple does
not bound this existential quantifier by the supplier. -/
theorem tupleAbs (p a n f y : U) (hn : E n.val o) :
    Tuple R p a n f y ↔ Tuple E p.val a.val n.val f.val y.val := by
  refine and_congr (intoAbs d _ _ _) ⟨?_,?_⟩
  · rintro ⟨c,i,h,g,v⟩
    exact ⟨_,_,(nextAbs d _ _).mp h,(foldAbs d _ _ _ _ _).mp g,(valueIff d _ _ _).mp v⟩
  rintro ⟨c,i,h,g,v⟩
  let C : U := ⟨c,fc _ hn _ _ a.property g.1⟩
  exact ⟨C,⟨i,(valueMem d (f := C) v).1⟩,(nextAbs d _ _).mpr h,
    (foldAbs d _ _ _ _ _).mpr g,(valueIff d _ _ _).mpr v⟩

theorem tupleOut (p a n : U) {t y : M} (h : Tuple E p.val a.val n.val t y) : E y T := by
  obtain ⟨_,_,_,_,f,v⟩ := h
  exact d _ _ (f.1.2 _ _ v) a.property

theorem substAbs (A p a n m f X Y : U) (hn : E n.val o) (hm : E m.val o) :
    Substitution R (fun x => R x A) p a n m f X Y ↔
    Substitution E (fun x => E x A.val) p.val a.val n.val m.val f.val X.val Y.val := by
  have test (t y : U) :
      (∃ s x, R s A ∧ Tuple R p a n s x ∧ R x X ∧
        ∀ i j z, graphValue R f i j → graphValue R t j z → graphValue R s i z) ↔
      ∃ s x, E s A.val ∧ Tuple E p.val a.val n.val s x ∧ E x X.val ∧
        ∀ i j z, graphValue E f.val i j → graphValue E t.val j z → graphValue E s i z := by
    constructor
    · rintro ⟨s,x,h,u,v,l⟩
      refine ⟨_,_,h,(tupleAbs d fc _ _ _ _ _ hn).mp u,v,?_⟩
      intro i j z w b
      obtain ⟨si,sj⟩ := valueMem d (f := f) w
      exact (valueIff d _ _ _).mp (l ⟨i,si⟩ ⟨j,sj⟩ ⟨z,(valueMem d (f := t) b).2⟩
        ((valueIff d _ _ _).mpr w) ((valueIff d _ _ _).mpr b))
    rintro ⟨s,x,h,u,v,l⟩
    exact ⟨⟨s,d _ _ h A.property⟩,⟨x,d _ _ v X.property⟩,h,(tupleAbs d fc _ _ _ _ _ hn).mpr u,v,
      fun i j z w b => (valueIff d _ _ _).mpr (l _ _ _ ((valueIff d _ _ _).mp w)
        ((valueIff d _ _ _).mp b))⟩
  constructor
  · intro l t y h u
    let F : U := ⟨t,d _ _ h A.property⟩
    let Z : U := ⟨y,tupleOut d fc p a m u⟩
    exact (l F Z h ((tupleAbs d fc _ _ _ _ _ hm).mpr u)).trans (test F Z)
  intro l t y h u
  exact (l _ _ h ((tupleAbs d fc _ _ _ _ _ hm).mp u)).trans (test t y).symm

theorem projAbs (A p a n i X Y : U) (hn : E n.val o) :
    Projection R (fun x => R x A) p a n i X Y ↔
    Projection E (fun x => E x A.val) p.val a.val n.val i.val X.val Y.val := by
  constructor
  · intro l t y h u
    let F : U := ⟨t,d _ _ h A.property⟩
    let Z : U := ⟨y,tupleOut d fc p a n u⟩
    apply (l F Z h ((tupleAbs d fc _ _ _ _ _ hn).mpr u)).trans
    constructor
    · rintro ⟨b,z,w,v,e,j,x⟩
      exact ⟨_,_,_,(valueIff d _ _ _).mp v,e,(pairAbs d _ _ _ _).mp j,x⟩
    rintro ⟨b,z,w,v,e,j,x⟩
    have sb := (valueMem d (f := F) v).2
    exact ⟨⟨b,sb⟩,⟨z,d _ _ e sb⟩,⟨w,d _ _ x X.property⟩,(valueIff d _ _ _).mpr v,e,
      (pairAbs d _ _ _ _).mpr j,x⟩
  intro l t y h u
  apply (l _ _ h ((tupleAbs d fc _ _ _ _ _ hn).mp u)).trans
  constructor
  · rintro ⟨b,z,w,v,e,j,x⟩
    have sb := (valueMem d (f := t) v).2
    exact ⟨⟨b,sb⟩,⟨z,d _ _ e sb⟩,⟨w,d _ _ x X.property⟩,(valueIff d _ _ _).mpr v,e,
      (pairAbs d _ _ _ _).mpr j,x⟩
  rintro ⟨b,z,w,v,e,j,x⟩
  exact ⟨_,_,_,(valueIff d _ _ _).mp v,e,(pairAbs d _ _ _ _).mp j,x⟩
end


theorem domainBelow {v D : M} (bv : Bound E v) (gv : E g v) (gd : graphOn E g D) : E D v := by
  obtain ⟨a,_,_,oa,_,_,_,_,top,rule⟩ := bv
  obtain ⟨i,W,ia,w,gw⟩ := (rule _ _ top g).mp gv
  have tr : transSet E W := by
    intro x hx y hy
    obtain ⟨j,U,ji,u,xu⟩ := (rule _ _ w x).mp hx
    obtain ⟨l,V,lj,t,yv⟩ := (rule _ _ u y).mp (xu y hy)
    exact (rule _ _ w y).mpr ⟨l,V,(ordMember oa ia).1 _ ji _ lj,t,yv⟩
  refine (rule _ _ top D).mpr ⟨i,W,ia,w,?_⟩
  intro x hx
  obtain ⟨y,h⟩ := (gd.1.1 x).mp hx
  exact (insideValues tr gw h).1

section
variable {T : M} (d : Down E {x | E x T})
local notation "U" => (Subtype (fun x => E x T))
local notation "R" => (sub E (fun x => E x T))
include d

theorem domAbs (A k D : U) :
    (∀ X, R X D ↔ R X A ∧ setIncl R X k) ↔
    (∀ X, E X D.val ↔ E X A.val ∧ setIncl E X k.val) := by
  constructor
  · intro t x
    constructor
    · intro hx
      obtain ⟨xa,s⟩ := (t ⟨x,d _ _ hx D.property⟩).mp hx
      exact ⟨xa,(inclIff d _ _).mp s⟩
    rintro ⟨xa,s⟩
    exact (t ⟨x,d _ _ xa A.property⟩).mpr ⟨xa,(inclIff d _ _).mpr s⟩
  intro t x
  exact (t _).trans (and_congr Iff.rfl (inclIff d _ _).symm)

theorem preservesAbs (A O p k r g : U) (fc : FinClosed E T O.val)
    (room : ∀ D, graphOn E g.val D → E D T) :
    Preserves R (fun x => R x A) O p k r g ↔
    Preserves E (fun x => E x A.val) O.val p.val k.val r.val g.val := by
  unfold Preserves
  apply and_congr
  · constructor
    · rintro ⟨D,h,v⟩
      exact ⟨_,(domAbs d _ _ _).mp h,(graphIff d _ _).mp v⟩
    rintro ⟨D,h,v⟩
    let L : U := ⟨D,room _ v⟩
    exact ⟨L,(domAbs d _ _ _).mpr h,(graphIff d _ _).mpr v⟩
  apply and_congr
  · apply allVal d g
    intro x y
    exact and_congr Iff.rfl (and_congr (inclIff d y r) (allMem d k (fun i _ => Iff.rfl)))
  apply and_congr (valueIff d g k r)
  apply and_congr (allMem d k (fun i _ => valueIff d g i i))
  apply and_congr
  · apply exVal d g
    intro x y
    exact and_congr (binaryAbs d p k x Eq Eq (fun _ _ => Subtype.ext_iff))
      (binaryAbs d p r y Eq Eq (fun _ _ => Subtype.ext_iff))
  apply and_congr
  · apply exVal d g
    intro x y
    exact and_congr (binaryAbs d p k x E R (fun _ _ => Iff.rfl))
      (binaryAbs d p r y E R (fun _ _ => Iff.rfl))
  apply allVal d g
  intro X Y
  apply and_congr
  · apply exVal d g
    intro a b
    exact and_congr (boolAbs d k X a (fun x y => x ∧ ¬ y) (fun _ _ => And.left))
      (boolAbs d r Y b (fun x y => x ∧ ¬ y) (fun _ _ => And.left))
  apply and_congr
  · apply allVal d g
    intro u v
    apply exVal d g
    intro a b
    exact and_congr (boolAbs d X u a And (fun _ _ => And.left))
      (boolAbs d Y v b And (fun _ _ => And.left))
  apply allMem d O
  intro n hn
  apply imp_congr (not_congr (zeroAbs d n))
  apply and_congr
  · have test (m f : U) (hm : E m.val O.val) :=
      exVal d (P := fun a b => Substitution R (fun x => R x A) p k n m f X a ∧
        Substitution R (fun x => R x A) p r n m f Y b)
        (Q := fun a b => Substitution E (fun x => E x A.val) p.val k.val n.val m.val f.val X.val a ∧
        Substitution E (fun x => E x A.val) p.val r.val n.val m.val f.val Y.val b)
        g (fun a b => and_congr (substAbs d fc A p k n m f X a hn hm)
        (substAbs d fc A p r n m f Y b hn hm))
    constructor
    · intro t m f hm hf gf
      let l : U := ⟨m,d _ _ hm O.property⟩
      let j : U := ⟨f,d _ _ hf A.property⟩
      exact (test l j hm).mp (t l j hm hf ((intoAbs d _ _ _).mpr gf))
    exact fun t m f hm hf gf => (test m f hm).mpr (t _ _ hm hf ((intoAbs d _ _ _).mp gf))
  apply allMem d n
  intro i _
  apply exVal d g
  intro a b
  exact and_congr (projAbs d fc A p k n i X a hn) (projAbs d fc A p r n i Y b hn)

theorem legalAbs (Z : modelsZF E) (A P O k r g : U) (fc : FinClosed E T O.val)
    (room : ∀ D, graphOn E g.val D → E D T) :
    Legal R (fun x => R x A) (fun x => R x P) O k r g ↔
    Legal E (fun x => E x A.val) (fun x => E x P.val) O.val k.val r.val g.val := by
  unfold Legal
  iterate 5 apply and_congr Iff.rfl
  apply and_congr
  · constructor
    · intro t x hx
      exact ⟨fun xa => (t ⟨x,d _ _ xa A.property⟩ ((inclIff d _ _).mpr hx)).mp xa,
        fun xp => (t ⟨x,d _ _ xp P.property⟩ ((inclIff d _ _).mpr hx)).mpr xp⟩
    exact fun t x hx => t _ ((inclIff d _ _).mp hx)
  apply and_congr (inaccessibleAbs d Z A O r)
  have tail (p : U) := and_congr (completeAbs d A O p k r g)
    (and_congr (missingAbs d A p k r g r) (allMem d
      (P := fun l => ¬ Missing R (fun x => R x A) p k r g l)
      (Q := fun l => ¬ Missing E (fun x => E x A.val) p.val k.val r.val g.val l)
      r (fun l _ => not_congr (missingAbs d A p k r g l))))
  constructor
  · rintro ⟨p,pa,pk,pr,pres,t⟩
    exact ⟨_,pa,(codeAbs Z d _ _).mp pk,(codeAbs Z d _ _).mp pr,
      (preservesAbs d A O p k r g fc room).mp pres,(tail p).mp t⟩
  rintro ⟨p,pa,pk,pr,pres,t⟩
  let q : U := ⟨p,d _ _ pa A.property⟩
  exact ⟨q,pa,(codeAbs Z d _ _).mpr pk,(codeAbs Z d _ _).mpr pr,
      (preservesAbs d A O q k r g fc room).mpr pres,(tail q).mpr t⟩
end


namespace Formula
open InternalEvaluation.Syntax
variable {α : Type}
attribute [local instance] Syntax.World.ne

theorem missing (A p k r g l : α) : Express.{u} (fun W s =>
    Missing W.rel (fun x => W.rel x (s A)) (s p) (s k) (s r) (s g) (s l)) := by
  unfold Missing Present
  repeat' first
    | apply AtomEqForm | apply AtomMemForm | apply setInclForm | apply graph | apply value
    | apply member | apply Syntax.neg | apply both | apply implies | apply equiv
    | apply allQ | apply Syntax.someQ

theorem inaccessible (A o r : α) : Express.{u} (fun W s =>
    Inaccessible W.rel (fun x => W.rel x (s A)) (s o) (s r)) := by
  unfold Inaccessible
  repeat' first
    | apply ordered | apply intoForm | apply setInclForm | apply graph | apply value
    | apply member | apply equal | apply Syntax.neg | apply both | apply implies
    | apply allQ | apply Syntax.someQ

theorem complete (A o p k r g : α) : Express.{u} (fun W s =>
    InternalIteration.Complete W.rel (fun x => W.rel x (s A)) (s o) (s p) (s k) (s r) (s g)) := by
  unfold InternalIteration.Complete Meets
  repeat' first
    | apply foldForm | apply intoForm | apply setInclForm | apply graph | apply value
    | apply member | apply both | apply implies | apply allQ | apply Syntax.someQ

theorem subst (A p a n m f X Y : α) : Express.{u} (fun W s =>
    Substitution W.rel (fun x => W.rel x (s A)) (s p) (s a) (s n) (s m) (s f) (s X) (s Y)) := by
  unfold Substitution
  repeat' first
    | apply tupleForm | apply value | apply member | apply both | apply implies
    | apply equiv | apply allQ | apply Syntax.someQ

theorem proj (A p a n i X Y : α) : Express.{u} (fun W s =>
    Projection W.rel (fun x => W.rel x (s A)) (s p) (s a) (s n) (s i) (s X) (s Y)) := by
  unfold Projection
  repeat' first
    | apply tupleForm | apply PairForm | apply value | apply member | apply both | apply implies
    | apply equiv | apply allQ | apply Syntax.someQ

theorem preserves (A o p k r g : α) : Express.{u} (fun W s =>
    Preserves W.rel (fun x => W.rel x (s A)) (s o) (s p) (s k) (s r) (s g)) := by
  unfold Preserves Binary
  repeat' first
    | apply subst | apply proj | apply ZeroForm | apply intoForm | apply PairForm
    | apply setInclForm | apply graph | apply value | apply member | apply equal
    | apply Syntax.neg | apply both | apply implies | apply equiv | apply allQ | apply Syntax.someQ

theorem legal (A P o k r g : α) : Express.{u} (fun W s =>
    Legal W.rel (fun x => W.rel x (s A)) (fun x => W.rel x (s P)) (s o) (s k) (s r) (s g)) := by
  unfold Legal
  repeat' first
    | apply inaccessible | apply CodingForm | apply preserves | apply complete | apply missing
    | apply setInclForm | apply member | apply Syntax.neg | apply both | apply implies
    | apply equiv | apply allQ | apply Syntax.someQ
end Formula

/-- Recover the ambient domain of g from the internal witness by extensionality. -/
theorem domainRoom (Z : modelsZF E) {T : M} (d : Down E {x | E x T})
    (A P O k r g : {x // E x T})
    (l : Legal (sub E {x | E x T}) (fun x => E x.val A.val) (fun x => E x.val P.val) O k r g) :
    ∀ D, graphOn E g.val D → E D T := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨⟨a,_,h⟩,_⟩,_⟩ := l
  have ga := (graphIff d _ _).mp h
  intro D gd
  have eq := (extensionalitySemantics E).mp (Z _ ((memZF _).mpr (.inl rfl))) D a.val
    (fun x => (gd.1.1 x).trans (ga.1.1 x).symm)
  rw [eq]; exact a.property


/-- Transfer the cut formula and finite graph extension separately. Only the
large comparison structure needs to be a limit rank. -/
theorem legal : Expected.legal.{u} := by
  intro M ne E o t D Z ho tree _ diagram i j b k r g β B C U J γ P F W K δ Q L X N
    hi nj active ri rb rj v T q bv tv tt ov ot _ _ _ transfer qo _
    A P' k' r' g' bv' pv kv rv gv at' pt kt rt gt qa qp qk qr qg
  have zf : modelsZF E := fun _ h => Z _ (.inr h)
  have st := InternalStages.stages E Z o ho t o (.inr rfl) tree
  have step := diagram.steps i j b k r g β B C U J γ P F W K δ Q L X N hi nj active ri rb rj
  have li := (diagram.levels _ _ _ _ _ _ ri).2
  have lb := (diagram.levels _ _ _ _ _ _ rb).2
  have leg := original Z ho (st.models i li.1.1) li step.supplier step.room.2.1 step.room.1
    (st.models b lb.1.1) lb step.parent (InternalStages.activeData tree hi active).2.1
  let V : Set M := fun x => E x v
  let H : Set M := fun x => E x T
  let : Nonempty V := ⟨⟨o,ov⟩⟩
  let : Nonempty H := ⟨⟨o,ot⟩⟩
  have dv : Down E V := fun _ _ h w => tv _ w _ h
  have dt : Down E H := fun _ _ h w => tt _ w _ h
  let wV : Syntax.World := ⟨V,inferInstance,sub E V⟩
  let wT : Syntax.World := ⟨H,inferInstance,sub E H⟩
  have ev := extendRank zf bv dv
  have et : Extend (sub E H) := by
    obtain ⟨φ,hφ⟩ := extendForm.{u}
    let s : Fin 1 → H := fun _ => ⟨o,ot⟩
    let w : Fin 1 → V := fun _ => ⟨o,ov⟩
    exact (hφ wT s).mp ((transfer φ s w (fun _ => qo)).mpr ((hφ wV w).mpr ev))
  have closedV := finClosed zf ho dv ov ev
  have closedT := finClosed zf ho dt ot et
  obtain ⟨φ,hφ⟩ := Formula.legal.{u} (0 : Fin 6) 1 2 3 4 5
  let s : Fin 6 → H := ![⟨A,at'⟩,⟨P',pt⟩,⟨o,ot⟩,⟨k',kt⟩,⟨r',rt⟩,⟨g',gt⟩]
  let w : Fin 6 → V := ![⟨B,bv'⟩,⟨P,pv⟩,⟨o,ov⟩,⟨k,kv⟩,⟨r,rv⟩,⟨g,gv⟩]
  have lV := (legalAbs dv zf (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
    closedV (fun _ h => domainBelow bv gv h)).mpr leg
  have maps : ∀ i, graphValue E q (w i).val (s i).val := by
    intro i
    fin_cases i
    · exact qa
    · exact qp
    · exact qo
    · exact qk
    · exact qr
    · exact qg
  have lT := (hφ wT s).mp ((transfer φ s w maps).mpr ((hφ wV w).mpr lV))
  exact (legalAbs dt zf (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) closedT
    (domainRoom zf dt _ _ _ _ _ _ lT)).mp lT

end PC2D1.FND06.DescentCutLegal

