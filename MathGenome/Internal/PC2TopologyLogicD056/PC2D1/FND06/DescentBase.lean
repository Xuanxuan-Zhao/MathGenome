import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentBase
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteClosure
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CopyCut
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.ChangeBase

open JointFoundations.FND02 FirstOrder.Language
namespace PC2D1.FND06.DescentBase
open Iteration FiniteClosure DescentDiagram PreExtender ChangeBase ExtenderTruth
open ChangeBase.OrdCode CopyCut CopyCut.SegmentTruth
universe u
noncomputable section

section
variable {M N : Type u} [Nonempty M] [Nonempty N] {r : M → M → Prop}
  {s : N → N → Prop} {i : M → N} {b : M} {d : N}

private theorem mem (e : SetTheory.elementary r s i) (x y) : r x y ↔ s (i x) (i y) :=
  e (Core.mem (0 : Fin 2) 1) ![x,y]

private theorem inj (e : SetTheory.elementary r s i) : Function.Injective i :=
  fun x y h => (e (Core.eq (0 : Fin 2) 1) ![x,y]).mpr h

private def up (e : SetTheory.elementary r s i) (h : i b = d) (x : Below r b) :
    Below s d := ⟨i x.val,h ▸ (mem e _ _).mp x.property⟩

private theorem pull (e : SetTheory.elementary r s i) (h : i b = d)
    (wf : WellFounded s) (C : Coding s d) {j : TupleForm 5} (P : Presents C j)
    {f g : M} (V : Valid r b (entry r j f g)) :
    ∃ D : Coding r b, (∀ x y z : Below r b,
      entry r j f g x.val y.val z.val ↔ D.pair x y = z) ∧
      ∀ x y, up e h (D.pair x y) = C.pair (up e h x) (up e h y) := by
  subst d
  have W : Valid s (i b) (entry s j (i f) (i g)) :=
    (validR s j 0 1 2 (i ∘ ![b,f,g])).mp
      ((e (validF j 0 1 2) ![b,f,g]).mp ((validR r j 0 1 2 ![b,f,g]).mpr V))
  obtain ⟨a,c,A⟩ := P
  let U := up e (b := b) rfl
  have link (x y z : Below r b) (v : entry r j f g x.val y.val z.val) :
      C.pair (U x) (U y) = U z := by
    apply (A _ _ _).mp
    apply uniqueCode C.ord wf W (valid A) _ (U z).property _ (U x).property _ (U y).property
    have t := (e j ![f,g,x.val,y.val,z.val]).mp v
    have eq : i ∘ ![f,g,x.val,y.val,z.val] = ![i f,i g,i x.val,i y.val,i z.val] := by
      funext l
      fin_cases l <;> rfl
    rw [eq] at t
    exact t
  have ui : Function.Injective U := fun _ _ t => Subtype.ext (inj e (congrArg Subtype.val t))
  have total (x y : Below r b) : ∃ z : Below r b, entry r j f g x.val y.val z.val := by
    obtain ⟨z,hz,t⟩ := V.1 _ x.property _ y.property
    exact ⟨⟨z,hz⟩,t⟩
  choose p hp using total
  have eq (x y) := link x y (p x y) (hp x y)
  have test (x y z : Below r b) : entry r j f g x.val y.val z.val ↔ p x y = z :=
    ⟨fun t => ui ((eq x y).symm.trans (link x y z t)),by rintro rfl; exact hp x y⟩
  have o : IsOrdinal r b :=
    (elementaryFinite e (Core.ordinal ()) (fun _ => b)).mpr C.ord
  refine ⟨⟨o,p,?_,?_,?_⟩,test,fun x y => (eq x y).symm⟩
  · intro z
    obtain ⟨x,hx,y,hy,t⟩ := V.2.1 _ z.property
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,(test _ _ _).mp t⟩
  · intro x y l m t
    obtain ⟨u,v⟩ := C.inj _ _ _ _ ((eq x y).trans ((congrArg U t).trans (eq l m).symm))
    exact ⟨ui u,ui v⟩
  · intro x y l m
    exact V.2.2 _ x.property _ y.property _ (p x y).property _ l.property _ m.property
      _ (p l m).property (hp x y) (hp l m)

end


section
variable {M Q : Type u} [Nonempty M] [Nonempty Q] {B : Base M Q}
private theorem kurR {α : Type} (r : M → M → Prop) (x y z : α) (s : α → M) :
    @Formula.Realize L M (Core.interpret r) α (Core.pair x y z) s ↔
    Core.kuratowski r (s x) (s y) (s z) := (graphFormulas r s x y z).1

private def graphF {α : Type} (b f g : α) : Form α :=
  Core.exist (Core.univ (Core.univ
    ((Core.eval (some (some none)) (some none) none).iff
      (Core.mem none (some (some (some b))) ⊓
        Core.bex (some (some (some b))) (Core.bex (some (some (some (some b))))
          (Core.pair (some none) none (some (some (some none))) ⊓
            entryF forward (some (some (some (some (some f)))))
              (some (some (some (some (some g))))) (some none) none (some (some none))))))))

private def dataF : TupleForm 2 :=
  Core.exist (Core.exist
    (validF forward (some (some 0)) (some none) none ⊓
      (validF forward (some (some 1)) (some none) none ⊓
        graphF (some (some 1)) (some none) none)))

private theorem dataR (r : M → M → Prop) (v : Fin 2 → M) :
    Core.truth r dataF v ↔ ∃ f g, Valid r (v 0) (entry r forward f g) ∧
      Valid r (v 1) (entry r forward f g) ∧
      ∃ h, ∀ p z, Core.graphValue r h p z ↔ r z (v 1) ∧
        ∃ x, r x (v 1) ∧ ∃ y, r y (v 1) ∧ Core.kuratowski r x y p ∧
          entry r forward f g x y z := by
  let _ := Core.interpret r
  simp only [Core.truth,dataF,graphF,existClause,univClause,Formula.realize_inf,
    Formula.realize_iff,validR,evalReal,Core.bex,memR,kurR,entryR,Option.elim]

omit [Nonempty Q] in
private theorem supplyData (Z : SupportFragment B) :
    Core.truth B.r dataF ![B.κ,B.support] ∧ Presents B.small forward := by
  obtain ⟨f,g,E⟩ := supportPresentation Z
  have D (x y z : B.K) :
      entry B.r forward f g x.val y.val z.val ↔ B.small.pair x y = z := by
    refine (E (B.lift x) (B.lift y) (B.lift z)).trans ?_
    rw [Subtype.ext_iff,Subtype.ext_iff, B.restrictPair]
    rfl
  refine ⟨(dataR _ _).mpr ⟨f,g,valid D,valid E,?_⟩,f,g,D⟩
  obtain ⟨h,H⟩ := B.ambientCode
  refine ⟨h,fun p z => (H p z).trans ?_⟩
  constructor
  · rintro ⟨x,y,t,rfl⟩
    exact ⟨(B.large.pair x y).property,_,x.property,_,y.property,t,(E x y _).mpr rfl⟩
  · rintro ⟨hz,x,hx,y,hy,t,l⟩
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,t,congrArg Subtype.val ((E _ _ ⟨z,hz⟩).mp l)⟩

omit [Nonempty M] in
private theorem projectionData (H : Fragment B) :
    Presents B.ground projections ∧ Core.truth B.s projectionsExist (fun _ => B.cut) := by
  obtain ⟨f,hf⟩ := proj H 0
  obtain ⟨g,hg⟩ := proj H 1
  suffices P : Presents B.ground projections by
    obtain ⟨a,b,t⟩ := P
    exact ⟨⟨a,b,t⟩,(projectionsReal _ _).mpr ⟨a,b,valid t⟩⟩
  refine ⟨f.val,g.val,fun x y z => ?_⟩
  obtain ⟨l,rfl⟩ := B.identify.surjective z
  obtain ⟨a,b,rfl⟩ := B.small.onto l
  let _ := Core.interpret B.s
  unfold entry projections Core.truth
  rw [Formula.realize_inf,evalReal,evalReal,B.samePair]
  have coord (t : Fn B) (i : B.K) (q : Below B.s B.cut)
      (u : value t (B.small.pair a b) = ground i) :
      Core.graphValue B.s t.val (B.ground.pair (B.identify a) (B.identify b)).val q.val ↔
        q = B.identify i := by
    rw [← B.samePair]
    have w := readVal t (B.small.pair a b)
    rw [u] at w
    exact ⟨fun v => Subtype.ext ((t.property.1.2 _ (B.identify _).property).unique v w),
      by rintro rfl; exact w⟩
  exact ((coord f a x (hf ![a,b])).and (coord g b y (hg ![a,b]))).trans
    ⟨fun t => congrArg₂ B.ground.pair t.1 t.2,B.ground.inj _ _ _ _⟩
end


open DomainCopy
section
variable {M Q : Type u} {B : Base M Q} {m : M → ZFSet.{u}} {q : Q → ZFSet.{u}}

private theorem matchValues (hm : Mostowski.Images B.r m) (hq : Mostowski.Images B.s q)
    (im : Function.Injective m) (iq : Function.Injective q)
    (eq : ∀ i : B.K, q (ground i) = m i.val) {x y}
    (hx : Sub B.s x B.cut) (hy : Sub B.r y B.κ) :
    (∀ i : B.K, B.s (ground i) x ↔ B.r i.val y) ↔ q x = m y := by
  constructor
  · intro e
    apply ZFSet.ext
    intro z
    rw [hq,hm]
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨i,hi⟩ := B.identify.surjective ⟨j,hx _ hj⟩
      have t : ground i = j := congrArg Subtype.val hi
      rw [← t] at hj ⊢
      exact ⟨_,(e i).mp hj,(eq i).symm⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨_,(e ⟨j,hy _ hj⟩).mpr hj,eq _⟩
  · intro e i
    have left : q (ground i) ∈ q x ↔ B.s (ground i) x := by
      rw [hq]
      exact ⟨fun ⟨_,h,t⟩ => iq t ▸ h,fun h => ⟨_,h,rfl⟩⟩
    rw [← left,e,eq,hm]
    exact ⟨fun ⟨_,h,t⟩ => im t ▸ h,fun h => ⟨_,h,rfl⟩⟩

private theorem agreeIff :
    Agree B ↔ (∀ x, Sub B.s x B.cut → ∃ y, SubsetName B x y) ∧
      (∀ y, Sub B.r y B.κ → ∃ x, SubsetName B x y) := by
  constructor
  · intro A
    constructor
    · intro x hx
      obtain ⟨y,hy,t⟩ := (A {i | B.s (ground i) x}).mp ⟨x,hx,fun _ => Iff.rfl⟩
      exact ⟨y,hx,hy,t⟩
    · intro y hy
      obtain ⟨x,hx,t⟩ := (A {i | B.r i.val y}).mpr ⟨y,hy,fun _ => Iff.rfl⟩
      exact ⟨x,hx,hy,fun i => (t i).symm⟩
  · rintro ⟨l,r⟩ A
    constructor
    · rintro ⟨x,hx,t⟩
      obtain ⟨y,_,hy,v⟩ := l x hx
      exact ⟨y,hy,fun i => (t i).trans (v i)⟩
    · rintro ⟨y,hy,t⟩
      obtain ⟨x,hx,_,v⟩ := r y hy
      exact ⟨x,hx,fun i => (t i).trans (v i).symm⟩

private theorem subMap [Nonempty M] [Nonempty Q] {r : M → M → Prop} {s : Q → Q → Prop}
    {i : M → Q} (e : SetTheory.elementary r s i) {b d} (h : i b = d) (x) :
    Sub r x b ↔ Sub s (i x) d := by
  subst d
  have t := e (Core.ball (0 : Fin 2) (Core.mem none (some 1))) ![x,b]
  let _ := Core.interpret r
  let _ := Core.interpret s
  simp only [Core.satisfies,Core.ball,univClause,Formula.realize_imp,memR,Option.elim] at t
  exact t
end

private theorem wfModel (M : Model.{u}) : WellFounded M.S.r :=
  Subrelation.wf (r := InvImage (· < ·) (fun x => (M.val x).rank))
    (fun h => ZFSet.rank_lt_of_mem ((memCollapse M.images M.inj).mpr h))
    (InvImage.wf _ wellFounded_lt)

private theorem same {h : Hull.{u}} {x y X Y} (a : h.Lifts x X) (b : h.Lifts y Y) :
    x = y ↔ X = Y := by
  obtain ⟨i,rfl,rfl⟩ := a
  obtain ⟨j,rfl,rfl⟩ := b
  rw [h.H.inj.eq_iff,h.V.inj.eq_iff,(inj h.elem).eq_iff]

private theorem belongs {h : Hull.{u}} {x y X Y} (a : h.Lifts x X) (b : h.Lifts y Y) :
    x ∈ y ↔ X ∈ Y := by
  obtain ⟨i,rfl,rfl⟩ := a
  obtain ⟨j,rfl,rfl⟩ := b
  rw [memCollapse h.H.images h.H.inj,memCollapse h.V.images h.V.inj,mem h.elem]

private theorem localDown {X S : Model.{u}} {σ : X.S.X → S.S.X}
    (e : SetTheory.elementary X.S.r S.S.r σ) {r d} (h : σ r = d)
    (H : LocalTheory S.S d) : LocalTheory X.S r := by
  subst d
  refine ⟨?_,reflectInstances e r H.2⟩
  intro p hp
  apply (elementaryFinite e p default).mpr
  rw [Subsingleton.elim (σ ∘ (default : Empty → X.S.X)) (default : Empty → S.S.X)]
  exact H.1 p hp


private theorem commonCut {X Y : Model.{u}} {k : X.S.X} {c : Y.S.X}
    (hc : Y.val c = X.val k) :
    ∃ l : Below X.S.r k ≃ Below Y.S.r c, ∀ i, Y.val (l i).val = X.val i.val := by
  have total (i : Below X.S.r k) : ∃ j : Below Y.S.r c, Y.val j.val = X.val i.val := by
    obtain ⟨j,hj,e⟩ := (Y.images c (X.val i.val)).mp
      (hc.symm ▸ (memCollapse X.images X.inj).mpr i.property)
    exact ⟨⟨j,hj⟩,e⟩
  choose f hf using total
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,hf⟩
  · intro i j e
    apply Subtype.ext
    apply X.inj
    rw [← hf i,← hf j,e]
  · intro j
    obtain ⟨i,hi,t⟩ := (X.images k (Y.val j.val)).mp
      (hc ▸ (memCollapse Y.images Y.inj).mpr j.property)
    exact ⟨⟨i,hi⟩,Subtype.ext (Y.inj ((hf _).trans t))⟩

set_option maxHeartbeats 1200000 in
theorem reflect : expected.{u} := by
  intro S P T X Y a gs hs hp h ls lp σ π es ep xs yp k r c hk hr hc
  have zs := localDown es hr hs
  have zp := localDown ep hc hp
  have Z : SupportFragment a.B := by
    apply supportOfAxioms
    · rw [a.supply]
      exact hs.1 _ (.inl (by simp))
    · intro n p
      rw [a.supply]
      exact hs.1 _ (.inr ⟨_,_,rfl⟩)
  have E : SetTheory.elementary X.S.r a.B.r σ := by rw [a.supply]; exact es
  have F : SetTheory.elementary Y.S.r a.B.s π := by rw [a.parent]; exact ep
  have W : WellFounded a.B.r := by rw [a.supply]; exact gs.1
  have V : WellFounded a.B.s := by rw [a.parent]; exact wfModel P
  obtain ⟨dat,smallP⟩ := supplyData Z
  have t : Core.truth X.S.r dataF ![k,r] := by
    apply (E dataF ![k,r]).mpr
    have eq : σ ∘ ![k,r] = ![a.B.κ,a.B.support] := by
      funext j
      fin_cases j
      · exact hk
      · exact hr
    rw [eq]
    exact dat
  obtain ⟨f,g,vk,vr,w,hw⟩ := (dataR _ _).mp t
  obtain ⟨K,_,km⟩ := pull E hk W a.B.small smallP vk
  obtain ⟨R,readR,rm⟩ := pull E hr W a.B.large (supportPresentation Z) vr
  have code : R.coded := by
    refine ⟨w,fun p z => (hw p z).trans ?_⟩
    constructor
    · rintro ⟨hz,x,hx,y,hy,u,v⟩
      exact ⟨⟨x,hx⟩,⟨y,hy⟩,u,congrArg Subtype.val ((readR _ _ ⟨z,hz⟩).mp v)⟩
    · rintro ⟨x,y,u,rfl⟩
      exact ⟨(R.pair x y).property,_,x.property,_,y.property,u,(readR x y _).mpr rfl⟩
  obtain ⟨G,H⟩ := projectionData a.fragment
  have pr : Core.truth Y.S.r projectionsExist (fun _ => c) := by
    apply (F projectionsExist (fun _ => c)).mpr
    change Core.truth a.B.s projectionsExist (fun _ => π c)
    rwa [hc]
  obtain ⟨_,_,v⟩ := (projectionsReal _ _).mp pr
  obtain ⟨C,_,cm⟩ := pull F hc V a.B.ground G v
  obtain ⟨cut,coord⟩ := groundCollapse a gs S.images P.images
  have cut' : Y.val c = X.val k := (same (yp c) (xs k)).mpr (by rw [hc,hk,cut])
  obtain ⟨l,hl⟩ := commonCut cut'
  have comm (i) : up F hc (l i) = a.B.identify (up E hk i) := by
    apply Subtype.ext
    apply P.inj
    exact ((same (yp (l i).val) (xs i.val)).mp (hl i)).trans (coord (up E hk i)).symm
  have incl (x) (hx : X.S.r x k) : X.S.r x r := by
    apply (mem E _ _).mpr
    rw [hr]
    exact a.B.incl _ (up E hk ⟨x,hx⟩).property
  let B : Base X.S.X Y.S.X :=
    { r := X.S.r
      s := Y.S.r
      κ := k
      support := r
      cut := c
      lt := (mem E _ _).mpr (by rw [hk,hr]; exact a.B.lt)
      small := K
      large := R
      ambientCode := code
      ground := C
      incl := incl
      identify := l
      sameOrder := by
        intro i j
        rw [← memCollapse Y.images Y.inj,hl,hl,memCollapse X.images X.inj]
      samePair := by
        intro i j
        have eq := comm (K.pair i j)
        rw [km,a.B.samePair,← comm,← comm,← cm] at eq
        exact Subtype.ext (inj F (congrArg Subtype.val eq))
      restrictPair := by
        intro x y
        apply inj E
        exact (congrArg Subtype.val (km x y)).trans
          ((a.B.restrictPair _ _).trans (congrArg Subtype.val
            (rm ⟨x.val,incl _ x.property⟩ ⟨y.val,incl _ y.property⟩)).symm) }
  have sm : Mostowski.Images a.B.r S.val := by rw [a.supply]; exact S.images
  have pm : Mostowski.Images a.B.s P.val := by rw [a.parent]; exact P.images
  have mt := @matchValues _ _ a.B _ _ sm pm S.inj P.inj coord
  have mb := @matchValues _ _ B _ _ X.images Y.images X.inj Y.inj hl
  have compatible (x y) : SubsetName B x y ↔ SubsetName a.B (π x) (σ y) := by
    have u := subMap F hc x
    have v := subMap E hk y
    constructor
    · rintro ⟨hx,hy,t'⟩
      exact ⟨u.mp hx,v.mp hy,(mt (u.mp hx) (v.mp hy)).mpr
        ((same (yp x) (xs y)).mp ((mb hx hy).mp t'))⟩
    · rintro ⟨hx,hy,t'⟩
      exact ⟨u.mpr hx,v.mpr hy,(mb (u.mpr hx) (v.mpr hy)).mpr
        ((same (yp x) (xs y)).mpr ((mt hx hy).mp t'))⟩
  have agree : Agree B := by
    obtain ⟨L,D⟩ := agreeIff.mp a.agree
    apply agreeIff.mpr
    constructor
    · intro x hx
      obtain ⟨y,hy⟩ := L (π x) ((subMap F hc x).mp hx)
      have eq := (mt hy.1 hy.2.1).mp hy.2.2
      have m : Y.val x ∈ X.set := (belongs (yp x) ls).mpr
        (ZFSet.mem_range.mpr ⟨y,eq.symm⟩)
      obtain ⟨z,hz⟩ := ZFSet.mem_range.mp m
      have ez := S.inj (((same (xs z) (yp x)).mp hz).trans eq)
      exact ⟨z,(compatible x z).mpr (by rw [ez]; exact hy)⟩
    · intro y hy
      obtain ⟨x,hx⟩ := D (σ y) ((subMap E hk y).mp hy)
      have eq := (mt hx.1 hx.2.1).mp hx.2.2
      have m : X.val y ∈ Y.set := (belongs (xs y) lp).mpr (ZFSet.mem_range.mpr ⟨x,eq⟩)
      obtain ⟨z,hz⟩ := ZFSet.mem_range.mp m
      have ez := P.inj (((same (yp z) (xs y)).mp hz).trans eq.symm)
      exact ⟨z,(compatible z y).mpr (by rw [ez]; exact hx)⟩
  refine ⟨B,rfl,rfl,rfl,rfl,rfl,⟨agree,a.agree,F,E,hc,hk,hr,
    fun x y => (compatible x y).mp,?_,Z⟩,?_⟩
  · exact supportOfAxioms (zs.1 _ (.inl (by simp))) (fun _ _ => zs.1 _ (.inr ⟨_,_,rfl⟩))
  · exact ofProjections (B := B) (wfModel Y) zp.2 (fun _ _ => zp.1 _ (.inr ⟨_,_,rfl⟩)) pr

end
end PC2D1.FND06.DescentBase
