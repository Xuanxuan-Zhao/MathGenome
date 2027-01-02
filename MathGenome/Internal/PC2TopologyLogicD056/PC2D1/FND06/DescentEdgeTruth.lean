import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DescentEdgeTruth
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalCuts
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Hulls

open FirstOrder.Language
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Truth Core.Omega Codes Core.Absolute
universe u
namespace PC2D1.FND06.DescentEdgeTruth
open InternalIteration InternalCuts InternalDescentDiagram Reflection
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o t i j : M}
  {I : Machine E o} {p : Programs} {S T : Set M}

open Codes.Grid

private theorem omegaEq (Z : modelsZF E) {a b : M} (h : leastInductive E a)
    (k : leastInductive E b) : a = b :=
  (extensionalitySemantics E).mp (Z _ (by simp [Core.ZF])) a b fun x =>
    ⟨h.2 b k.1 x,k.2 a h.1 x⟩

abbrev Dom (E : M → M → Prop) (o t i : M) : Set M := Domain E o t i

theorem fixes (Z : modelsZF E) (ho : leastInductive E o)
    (st : InternalStages.Result E o t o) (a : Ancestor E o t i j)
    [Nonempty ↥(Dom E o t i)] [Nonempty ↥(Dom E o t j)]
    (f : Dom E o t i → Dom E o t j)
    (m : ∀ x y, Map E o t i j x.val y.val ↔ f x = y)
    (el : SetTheory.elementary (sub E (Dom E o t i)) (sub E (Dom E o t j)) f) :
    ∀ x, E x.val o ∨ x.val = o → (f x).val = x.val := by
  let A := Dom E o t i
  let B := Dom E o t j
  have d : Down E A := (st.models i a.1).2.1
  have e : Down E B := (st.models j a.2.1).2.1
  have ord := Heights.omegaOrdinal Z ho
  have sm : o ∈ A := st.ordinals _ a.1 _ ord
  have tm : o ∈ B := st.ordinals _ a.2.1 _ ord
  intro x hx
  rcases hx with hx|hx
  · suffices h : Map E o t i j x.val x.val from
      congrArg Subtype.val ((m x ⟨_,st.ordinals _ a.2.1 _ (ordMember ord hx)⟩).mp h)
    by_contra bad
    let P := fun z => E z o ∧ ¬ Map E o t i j z z
    have df : D E (fun s : Unit → M => P (s ())) :=
      (ExtenderTruth.Codes.memC E () o).and ((InternalCuts.Definability.mapD E (0 : Fin 6) 1 2 3 4 5).sub
        ![.inr o,.inr t,.inr i,.inr j,.inl (),.inl ()]).neg
    obtain ⟨z,⟨_,⟨hz,fail⟩,mn⟩,_⟩ := Reflection.least Z (P := P) df
      ⟨_,ordMember ord hx,hx,bad⟩
    let u : A := ⟨z,d _ _ hz sm⟩
    apply fail
    apply (m u ⟨z,e _ _ hz tm⟩).mpr
    apply Subtype.ext
    apply (extensionalitySemantics E).mp (Z _ (by simp [Core.ZF]))
    intro w
    rcases ((omegaOrder E Z o ho).2 z hz).2.2.1 with emp|⟨l,hl,n⟩
    · have v : voidSet (sub E B) (f u) := (sat_empty (f ∘ ![u]) 0).mp
        ((el (Core.empty 0) ![u]).mp ((sat_empty ![u] 0).mpr (fun x => emp x.val)))
      exact ⟨fun h => (voidUp e v w h).elim,fun h => (emp w h).elim⟩
    · let y : A := ⟨l,d _ _ hl sm⟩
      have fixed : (f y).val = l := by
        apply congrArg Subtype.val (a₂ := (⟨l,e _ _ hl tm⟩ : B))
        apply (m y _).mp
        by_contra no
        exact mn l ((n l).mpr (.inr rfl)) ⟨hl,no⟩
      have ny : nextSet (sub E A) y u := fun q =>
        (n q.val).trans (or_congr Iff.rfl (show q.val = y.val ↔ q = y from Subtype.ext_iff.symm))
      have v : nextSet (sub E B) (f y) (f u) := (Compiler.sat_succ (f ∘ ![y,u]) 0 1).mp
        ((el (Core.successor 0 1) ![y,u]).mp ((Compiler.sat_succ ![y,u] 0 1).mpr ny))
      have g := nextUp e v w
      rw [fixed] at g
      exact g.trans (n w).symm
  · have ex : x = (⟨o,sm⟩ : A) := Subtype.ext hx
    subst x
    have v : leastInductive (sub E B) (f ⟨o,sm⟩) := (omegaReal (f ∘ ![⟨o,sm⟩]) 0).mp
      ((el (omegaForm 0) ![(⟨o,sm⟩ : A)]).mp ((omegaReal ![(⟨o,sm⟩ : A)] 0).mpr (omegaDown d ho sm)))
    have zb : modelsZF (sub E B) := fun σ h => Heights.submodel (st.models j a.2.1) σ (.inr h)
    exact congrArg Subtype.val (omegaEq zb v (omegaDown e ho tm))

private def output (q : TupleForm 5) : TupleForm 5 :=
  Core.univ ((Formula.relabel ![some 0,some 1,some 2,some 3,none] q).iff
    (Core.eq none (some 4)))

private theorem outputReal (q : TupleForm 5) (s : Fin 5 → M) :
    Core.satisfies E (output q) s ↔
      ∀ y, Core.satisfies E q ![s 0,s 1,s 2,s 3,y] ↔ y = s 4 := by
  simp only [output,sat_all,sat_iff,Option.elim]
  refine forall_congr' fun y => iff_congr ?_ Iff.rfl
  let _ := Core.interpret E
  unfold Core.satisfies
  refine Formula.realize_relabel.trans ?_
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

theorem fromRoot (Z : modelsZF E) (tree : OmegaTree E o t)
    (st : InternalStages.Result E o t o) (hi : Node E o t i)
    [Nonempty ↥(Dom E o t i)] :
    ∃ f : M → Dom E o t i, SetTheory.elementary E (sub E (Dom E o t i)) f ∧
      ∀ x, E x o ∨ x = o → (f x).val = x := by
  obtain ⟨z,hz,emp⟩ := tree.1.1.1
  have a := Heights.rootAncestor Z tree hz emp hi.1
  obtain ⟨s,w,f,m,el⟩ := st.elementary _ _ a
  let A := Dom E o t z
  let : Nonempty A := ⟨⟨o,st.root z emp o⟩⟩
  let up : M → A := fun x => ⟨x,st.root z emp x⟩
  have root : SetTheory.elementary E (sub E A) up := by
    let _ := Core.interpret E
    let _ := Core.interpret (sub E A)
    let e : L.Equiv M A := {
      toFun := up
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_fun' := fun f => nomatch f
      map_rel' := fun _ _ => Iff.rfl }
    intro n φ v
    exact (StrongHomClass.realize_formula e φ (v := v)).symm
  exact ⟨f ∘ up,fun q v => (root q v).trans (el q (up ∘ v)),
    fun x => fixes Z tree.1 st a f m el (up x)⟩

theorem program [Nonempty S] (C : Context I p) (d : Down E S) (so : o ∈ S)
    (f : M → S) (el : SetTheory.elementary E (sub E S) f)
    (fix : ∀ x, E x o ∨ x = o → (f x).val = x) :
    (pull (o := (⟨o,so⟩ : S)) d I).represents p := by
  intro k i j c y
  let a := liftNum E S i
  let b := liftNum E S j
  let h := liftNum E S c
  let v := I.exec k a b h
  have w := (outputReal (E := sub E S) (p k) _).mp
    ((el (output (p k)) ![o,a.val,b.val,h.val,v.val]).mp
      ((outputReal _ _).mpr (C.R k a b h))) y
  have fo : f o = ⟨o,so⟩ := Subtype.ext (fix o (.inr rfl))
  have fi : f a.val = i.val := Subtype.ext (fix _ (.inl a.property))
  have fj : f b.val = j.val := Subtype.ext (fix _ (.inl b.property))
  have fc : f h.val = c.val := Subtype.ext (fix _ (.inl h.property))
  have fv : f v.val = ((pull (o := (⟨o,so⟩ : S)) d I).exec k i j c).val := by
    apply Subtype.ext
    exact (fix _ (.inl v.property)).trans (congrArg Subtype.val (pullExec d I k i j c)).symm
  change Core.satisfies _ _ ![f o,f a.val,f b.val,f h.val,y] ↔ y = f v.val at w
  rwa [fo,fi,fj,fc,fv] at w

theorem stageTruth (C : Context I p) (tree : OmegaTree E o t)
    (st : InternalStages.Result E o t o) (hi : Node E o t i)
    [Nonempty ↥(Dom E o t i)] :
    let A := Dom E o t i
    (∃ (w : A) (J : Machine (sub E A) w), Context J p) ∧
    ∀ (m e c s : A), StructureOK E false m.val e.val m.val → E c.val o →
      finiteSeq E m.val o s.val →
      (TrueAt (sub E A) p false m e m c s ↔ TrueAt E p false m.val e.val m.val c.val s.val) := by
  let A := Dom E o t i
  have model := st.models i hi
  have d : Down E A := model.2.1
  have z : modelsZF (sub E A) := fun σ h => Heights.submodel model σ (.inr h)
  obtain ⟨f,el,fix⟩ := fromRoot C.H tree st hi
  obtain ⟨F,hF,supply⟩ := powerFragment.{u}
  obtain ⟨w,hw,hw',pow⟩ := supply E C.H A d (fun σ h => z σ (hF h))
  have so : o ∈ A := st.ordinals i hi o (Heights.omegaOrdinal C.H C.ho)
  let u : A := ⟨o,so⟩
  have eq : w = u := Subtype.ext (omegaEq C.H hw' C.ho)
  subst w
  let J := pull (o := u) d I
  have l : J.Laws := pullLaws (o := u) d I C.Lw
  have r : J.represents p := program C d u.property f el fix
  have syn : Core.Absolute.Syntax E A p I J :=
    ⟨l,r,separateCodes z l r,pullExec (o := u) d I,pullAccept (o := u) d I,pullSection (o := u) d I⟩
  have tables : Tables J p := by
    intro b m e a h
    obtain ⟨g,v,t⟩ := internalTruth _ z u hw J p l r b m e a h
    exact ⟨g,v,fun c hc q hq => ((t c hc).2 q hq).1⟩
  refine ⟨⟨u,J,z,hw,l,r⟩,?_⟩
  intro m e c s h hc hs
  exact truthUp d C syn (z _ (by simp [Core.ZF])) pow tables h ⟨c,hc⟩ hs

private def memCodeF {α : Type} (m e : α) : Form α :=
  structureForm false m e m ⊓ Core.univ (Core.univ
    ((Core.eval (some (some e)) (some none) none).iff
      (Core.mem (some none) (some (some m)) ⊓
        (Core.mem none (some (some m)) ⊓ Core.mem (some none) none))))

private theorem memCodeReal {α : Type} (s : α → M) (m e : α) :
    Core.satisfies E (memCodeF m e) s ↔ Membership E (s m) (s e) := by
  simp only [memCodeF,sat_inf,structSpec,sat_all,sat_iff,sat_eval,memClause,Option.elim,InternalDescentDiagram.Membership]

theorem membershipCode (C : Context I p) {v : M} (hv : ¬ voidSet E v) :
    ∃ e, Membership E v e := by
  obtain ⟨e,h,he,_⟩ := setSatGuard E C.H o C.ho I p C.Lw C.R v hv
  refine ⟨e,h,fun x y => ⟨?_,fun ⟨hx,hy,t⟩ => (he x y hx hy).mpr t⟩⟩
  intro g
  obtain ⟨z,hz,hxy⟩ := g
  obtain ⟨a,ha,b,hb,hab⟩ := h.2.1 z hz
  obtain ⟨rfl,rfl⟩ := (pairEquality E C.H _ _ _ _ _ _ hxy hab).mp rfl
  exact ⟨ha,hb,(he _ _ ha hb).mp ⟨z,hz,hxy⟩⟩

omit [Nonempty M] in
theorem membershipUp (d : Down E S) (m e : S)
    (h : Membership (sub E S) m e) : Membership E m.val e.val := by
  obtain ⟨⟨ne,dom,_⟩,val⟩ := h
  refine ⟨⟨fun n => ne (fun z hz => n _ hz),?_,by simp⟩,?_⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,k⟩ := dom ⟨z,d _ _ hz e.property⟩ hz
    exact ⟨_,hx,_,hy,pairUp d k⟩
  · intro x y
    constructor
    · intro g
      obtain ⟨hx,hy⟩ := valueMem d (f := e) g
      exact (val ⟨x,hx⟩ ⟨y,hy⟩).mp ((valueIff d _ _ _).mpr g)
    · rintro ⟨hx,hy,r⟩
      let a : S := ⟨x,d _ _ hx m.property⟩
      let b : S := ⟨y,d _ _ hy m.property⟩
      exact (valueIff d e a b).mp ((val a b).mpr ⟨hx,hy,r⟩)

open Levels Core.ClassRec in
theorem canonicalLevel (Z : modelsZF E) (st : InternalStages.Result E o t o)
    {a A : M} (lev : Level E (Dom E o t i) a A)
    {p q : Rel 0} (can : Canonical.{u} p q) : At E o t i q a A := by
  let S := Dom E o t i
  let : Nonempty S := ⟨⟨a,lev.1⟩⟩
  have model := st.models i lev.1.1
  have z : modelsZF (rel E S) := fun σ h => Heights.submodel model σ (.inr h)
  obtain ⟨V,v,_⟩ := (can _ z).2.2.1 ⟨a,lev.1⟩ (ordDown model.2.1 lev.2.2.1)
  have atV : At E o t i q a V.val := (atIff lev.1 V.property).mpr v
  have eq := Ladder.agree Z lev (level st can lev.2.2.1 atV)
    (fun _ _ _ _ _ _ _ => Iff.rfl)
  rw [eq]
  exact atV

theorem imageLevel (Z : modelsZF E) (st : InternalStages.Result E o t o)
    {a A b B : M} (lev : Level E (Dom E o t i) a A)
    (ma : Map E o t i j a b) (lev' : Level E (Dom E o t j) b B) :
    Map E o t i j A B := by
  obtain ⟨p,q,can⟩ := Levels.canonicalExists.{u}
  obtain ⟨s,w,f,m,el⟩ := st.elementary i j ma.1
  let X : Dom E o t i := ⟨A,lev.2.1⟩
  have mx := (m X (f X)).mpr rfl
  obtain ⟨Y,my,idx⟩ := indexMove st (canonicalLevel Z st lev can) ma mx
  have eq := ((st.evaluated j ma.1.2.1).total i j (.inr rfl) ma.1 A lev.2.1).unique my mx
  subst Y
  have h := Levels.level st can lev'.2.2.1 idx
  have e := Ladder.agree Z lev' h (fun _ _ _ _ _ _ _ => Iff.rfl)
  rwa [e]

section Transfer
variable [Nonempty S] [Nonempty T] {f : S → T}

private theorem moveTruth (el : SetTheory.elementary (sub E S) (sub E T) f)
    (P : Programs) (A e c s : S) :
    TrueAt (sub E S) P false A e A c s ↔
      TrueAt (sub E T) P false (f A) (f e) (f A) (f c) (f s) := by
  have h := el (satisfaction P false 0 1 2 3 4) ![A,e,A,c,s]
  have eq : f ∘ ![A,e,A,c,s] = ![f A,f e,f A,f c,f s] := by
    funext i
    fin_cases i <;> rfl
  rw [eq] at h
  exact h

private theorem moveSequence (d : Down E S) (e : Down E T)
    (el : SetTheory.elementary (sub E S) (sub E T) f)
    (A w s : S) (hs : finiteSeq E A.val w.val s.val) :
    finiteSeq E (f A).val (f w).val (f s).val := by
  have h := el (seqForm 0 1 2) ![A,w,s]
  exact (finiteIff e _ _ _).mp ((seqSpec (f ∘ ![A,w,s]) 0 1 2).mp
    (h.mp ((seqSpec ![A,w,s] 0 1 2).mpr ((finiteIff d _ _ _).mpr hs))))

private theorem moveValue (d : Down E S) (e : Down E T)
    (el : SetTheory.elementary (sub E S) (sub E T) f)
    (s i x : S) (hs : graphValue E s.val i.val x.val) :
    graphValue E (f s).val (f i).val (f x).val := by
  have h := el (Core.eval 0 1 2) ![s,i,x]
  exact (valueIff e _ _ _).mp ((sat_eval (f ∘ ![s,i,x]) 0 1 2).mp
    (h.mp ((sat_eval ![s,i,x] 0 1 2).mpr ((valueIff d _ _ _).mpr hs))))
end Transfer

theorem restriction (Z : SetTheory.models E Core.ZFC) (C : Context I p)
    (tree : OmegaTree E o t) (st : InternalStages.Result E o t o)
    {P U J : M} (hp : Domain E o t i P) (ne : ¬ voidSet E P)
    (image : Map E o t i j P U) (gj : graphOn E J P)
    (vals : ∀ x y, graphValue E J x y ↔ E x P ∧ Map E o t i j x y) :
    Embedding E I P U J := by
  let A := Dom E o t i
  let B := Dom E o t j
  have a := image.1
  obtain ⟨s,w,f,m,el⟩ := st.elementary i j a
  let V : A := ⟨P,hp⟩
  let : Nonempty A := ⟨V⟩
  let : Nonempty B := ⟨f V⟩
  have d : Down E A := (st.models i a.1).2.1
  have e : Down E B := (st.models j a.2.1).2.1
  have fx := fixes C.H C.ho st a f m el
  have unique := (st.evaluated j a.2.1).total i j (.inr rfl) a
  have eq := (unique P hp).unique image ((m V (f V)).mpr rfl)
  subst U
  have into : Into E J P (f V).val := by
    refine ⟨gj,?_⟩
    intro x y h
    obtain ⟨hx,xy⟩ := (vals x y).mp h
    exact Heights.mapMem st xy image hx
  obtain ⟨⟨ω,K,ctx⟩,small⟩ := stageTruth C tree st a.1
  have large := (stageTruth C tree st a.2.1).2
  obtain ⟨b,mb⟩ := membershipCode ctx (v := V) (fun h => ne (voidUp d h))
  have mb' : Membership (sub E B) (f V) (f b) :=
    (memCodeReal (f ∘ ![V,b]) 0 1).mp
      ((el (memCodeF 0 1) ![V,b]).mp ((memCodeReal ![V,b] 0 1).mpr mb))
  have src := membershipUp d V b mb
  have dst := membershipUp e (f V) (f b) mb'
  obtain ⟨R,gR,_⟩ := graphExists C false P b.val P
  obtain ⟨L,gL,_⟩ := graphExists C false (f V).val (f b).val (f V).val
  refine ⟨into,_,_,R,L,src,dst,gR,gL,?_⟩
  intro h hs
  have sh : h ∈ A := st.closed i a.1 o (D01_09b1.Internal.omegaLength Z C.ho) h hs.1
    (fun l x v => d _ _ (hs.2 _ _ v) hp)
  let H : A := ⟨h,sh⟩
  let O : A := ⟨o,st.ordinals i a.1 _ (Heights.omegaOrdinal C.H C.ho)⟩
  have moved := moveSequence d e el V O H hs
  have fo : (f O).val = o := fx O (.inr rfl)
  rw [fo] at moved
  refine ⟨(f H).val,moved,?_,?_⟩
  · intro l x y v g
    have hl := (hs.1.1.1 l).mpr ⟨_,v⟩
    let n : A := ⟨l,d _ _ hl O.property⟩
    let X : A := ⟨x,d _ _ (hs.2 _ _ v) hp⟩
    have my := (vals _ _).mp g
    have ey := (unique x X.property).unique my.2 ((m X (f X)).mpr rfl)
    have fn : (f n).val = l := fx n (.inl hl)
    have read := moveValue d e el H n X v
    rwa [fn,← ey] at read
  · intro c _
    let n : A := ⟨c.val,d _ _ c.property O.property⟩
    have fn : (f n).val = c.val := fx n (.inl c.property)
    have hn : E (f n).val o := fn.symm ▸ c.property
    have result := (small V b n H src.1 c.property hs).symm.trans
      ((moveTruth el p V b n H).trans
        (large (f V) (f b) (f n) (f H) dst.1 hn moved))
    rw [fn] at result
    rw [← trueSpec C src.1 gR,← trueSpec C dst.1 gL]
    exact result

theorem elementary : Expected.elementary.{u} := by
  intro M _ E Z o ho t tree _ D diag i j b k r g β B C U J γ P F W K δ Q R X N
    hi next act row parent child I p laws rep
  have z : modelsZF E := fun σ h => Z σ (.inr h)
  have st := InternalStages.stages E Z o ho t o (.inr rfl) tree
  have step := diag.steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hi next act row parent child
  have lev := (diag.levels _ _ _ _ _ _ parent).2
  obtain ⟨h,mh,_,lh⟩ := step.image
  have im := imageLevel z st lev mh lh
  obtain ⟨hk,_⟩ := step.parent.2.2.2
  exact restriction Z (p := p) ⟨z,ho,laws,rep⟩ tree st lev.2.1 (fun v => v k hk)
    im step.map.1 step.map.2

end PC2D1.FND06.DescentEdgeTruth
