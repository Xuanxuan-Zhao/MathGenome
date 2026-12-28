import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SymmetricTruth
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SymmetricSets
import Batteries.Tactic.OpenPrivate

universe w u
open FirstOrder FirstOrder.Language
namespace JointFoundations.FND02.SymmetricSets
open Core Core.Names Core.Forcing Core.Reduction Core.Symmetry Core.ForcingSyntax
open Core.ClassRec NameProof SyntaxProof Reduction Symmetry SymmetricTruth
open Specs.JointFoundations.FND02.SymmetricSets Specs.JointFoundations.FND02.SymmetricTruth
open private two power memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private unfoldName pairReal graphDown graphUp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private rankMove nameExt dst externalCheck from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SymmetricNames
open private mapF mapReal childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
open private separate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingSyntax
local notation "B" M:max => inner (fun x y : ZFSet => x ∈ y) M
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
variable {A : Type w} [Nonempty A] {E : A → A → Prop}
  {P R D F f x y a b p r o : A} {c : Rel 1} {C : Atomic.Codes} {J : Names.Codes} {n : ℕ}
set_option maxHeartbeats 1500000
section
variable (H : modelsZF E) (S : PreSystem E P R o D F) (T : action E c P D)
include H S

theorem preSupport (v : Fin n → A) (hv : ∀ i, HS E c P D F (v i)) :
    ∃ U, E U F ∧ ∀ f, E f U → ∀ i, trName E c f (v i) (v i) := by
  induction n with
  | zero =>
    obtain ⟨U,hU⟩ := S.nonempty
    exact ⟨U,hU,fun _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨U,hU,u⟩ := ih (fun i => v i.succ) (fun i => hv i.succ)
    obtain ⟨V,hV,k⟩ := ((unfoldHS H c P D F _).mp (hv 0)).2.1
    obtain ⟨W,hW,j⟩ := S.inter U V hU hV
    refine ⟨W,hW,?_⟩
    intro f hf i
    obtain ⟨l,m⟩ := (j f).mp hf
    cases i using Fin.cases with
    | zero => exact ((k f).mp m).2
    | succ i => exact u f l i

include T
theorem preSupported {U : A} (hU : E U F) (ny : isName E P y)
    (move : ∀ f, E f U → ∀ s p t q, graphValue E y s p → trName E c f s t →
      graphValue E f p q → graphValue E y t q) : symmetric E c D F y := by
  have sub := (S.valid U hU).1
  have fix (f) (hf : E f U) : trName E c f y y := by
    obtain ⟨z,k,_⟩ := (T f (sub f hf)).1 y
    obtain ⟨nz,eq⟩ := (T f (sub f hf)).2 _ _ ny k
    suffices z = y by exact this ▸ k
    apply nameExt H nz ny
    intro t q
    rw [eq]
    constructor
    · rintro ⟨s,p,j,m,l⟩
      exact move f hf _ _ _ _ j m l
    intro h
    obtain ⟨g,hg,iv⟩ := (S.valid U hU).2.2.1 f hf
    obtain ⟨nt,hq⟩ := childName H ny h
    obtain ⟨s,l,_⟩ := (T g (sub g hg)).1 t
    obtain ⟨p,i⟩ := ((S.auto f (sub f hf)).onto q).mp hq
    have rev : inv E g f := by
      intro a b j
      have ha := ((S.auto g (sub g hg)).fn.1.1 a).mpr ⟨b,j⟩
      obtain ⟨d,r⟩ := ((S.auto f (sub f hf)).onto a).mp ha
      exact ((S.auto g (sub g hg)).fn.1.2 a ha).unique (iv d a r) j ▸ r
    exact ⟨s,p,move g hg _ _ _ _ h l (iv p q i),preUndo H S T (sub g hg) (sub f hf) rev nt l,i⟩
  obtain ⟨V,v⟩ := separate H D (fun _ : Unit => y)
    (mapF c none (some ()) (some ())) (fun f => trName E c f y y)
    (fun _ => mapReal c _ _ _ _)
  have inc : setIncl E U V := fun f hf => (v f).mpr ⟨sub f hf,fix f hf⟩
  refine ⟨V,S.up U V hU inc (fun f h => ((v f).mp h).1) ?_,v⟩
  obtain ⟨i,hi⟩ := (S.valid U hU).2.1
  refine ⟨⟨i,inc i hi⟩,?_,?_⟩
  · intro f hf
    obtain ⟨d,m⟩ := (v f).mp hf
    obtain ⟨g,hg,iv⟩ := S.group.2.1 f d
    exact ⟨g,(v g).mpr ⟨hg,preUndo H S T d hg iv ny m⟩,iv⟩
  intro f hf g hg
  obtain ⟨d,m⟩ := (v f).mp hf
  obtain ⟨e,l⟩ := (v g).mp hg
  obtain ⟨h,hh,k⟩ := S.group.2.2 f d g e
  exact ⟨h,(v h).mpr ⟨hh,preComposition H S T d e hh k y ny y y l m⟩,k⟩
end

private theorem filterProduct (H : modelsZF E) (X P R D F : A)
    (v : Fin n → A) (φ : Form (Option (Fin n))) (C : Atomic.Codes) (c : Rel 1) :
    ∃ y, ∀ z, E z y ↔ ∃ x, E x X ∧ ∃ p, E p P ∧ kuratowski E x p z ∧
      forces E C P R (HS E c P D F) (fun i => i.elim x v) (parse φ) Fin.elim0 p := by
  obtain ⟨code,h⟩ := codeExists.{w} C c φ
  obtain ⟨U,u,_⟩ := existsProduct E H X P
  let s := args P R D F P v
  let up : Slots (Fin n) → Option (Option (Option (Slots (Fin n)))) :=
    fun i => some (some (some i))
  let j := args (up (some none)) (up (some (some none))) (up (some (some (some none))))
    (up (some (some (some (some none))))) none
    (fun i : Option (Fin n) => i.elim (some none)
      (fun k => up (some (some (some (some (some k)))))))
  let f := exist (exist (Core.pair (some none) none (some (some none)) ⊓
    Formula.relabel j code))
  let Q := fun x p => forces E C P R (HS E c P D F) (fun i => i.elim x v) (parse φ) Fin.elim0 p
  have test (z) : satisfies E f (fun i => i.elim z s) ↔ ∃ x p, kuratowski E x p z ∧ Q x p := by
    let _ := interpret E
    simp only [f,Core.satisfies,existClause,Formula.realize_inf,pairReal,Formula.realize_relabel,Option.elim]
    apply exists_congr
    intro x
    apply exists_congr
    intro p
    apply and_congr Iff.rfl
    have e : (fun i => Option.elim i p (fun i => i.elim x (fun i => i.elim z s))) ∘ j =
        args P R D F p (fun i : Option (Fin n) => i.elim x v) := by
      funext i
      rcases i with _|(_|(_|(_|(_|(_|i))))) <;> rfl
    exact (iff_of_eq (congrArg (Formula.Realize code) e)).trans (h E P R D F p _)
  obtain ⟨y,hy⟩ := separate H U s f _ test
  refine ⟨y,fun z => (hy z).trans ?_⟩
  constructor
  · rintro ⟨hz,x,p,k,l⟩
    obtain ⟨a,ha,b,hb,m⟩ := (u z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k m).mp rfl
    exact ⟨x,ha,p,hb,k,l⟩
  rintro ⟨x,hx,p,hp,k,l⟩
  exact ⟨(u z).mpr ⟨x,hx,p,hp,k⟩,x,p,k,l⟩


theorem preCollectionNames (H : modelsZF E) (S : PreSystem E P R o D F) (T : action E c P D)
    (l : laws E J) (cl : Atomic.clauses E C P R) : collect E C c J P R D F := by
  intro a n φ v hv
  obtain ⟨X,hX⟩ := (bounded H l c P D F a).2
  obtain ⟨y,hy⟩ := filterProduct H X P R D F v φ C c
  have ny : isName E P y := by
    apply (unfoldName H P y).mpr
    intro z hz
    obtain ⟨x,hx,p,hp,k,_⟩ := (hy z).mp hz
    exact ⟨x,((hX x).mp hx).2.1,p,hp,k⟩
  have e (x p) : graphValue E y x p ↔ level E J P a x ∧ HS E c P D F x ∧ E p P ∧
      forces E C P R (HS E c P D F) (fun i => i.elim x v) (parse φ) Fin.elim0 p := by
    constructor
    · rintro ⟨z,hz,k⟩
      obtain ⟨t,ht,q,hq,m,f⟩ := (hy z).mp hz
      obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k m).mp rfl
      exact ⟨((hX x).mp ht).1,((hX x).mp ht).2,hq,f⟩
    rintro ⟨hx,s,hp,f⟩
    obtain ⟨z,k,_⟩ := pairExists E H x p
    exact ⟨z,(hy z).mpr ⟨x,(hX x).mpr ⟨hx,s⟩,p,hp,k,f⟩,k⟩
  refine ⟨y,(unfoldHS H c P D F y).mpr ⟨ny,?_,fun x p h => ((e x p).mp h).2.1⟩,e,?_⟩
  · obtain ⟨U,hu,u⟩ := preSupport H S v hv
    apply preSupported H S T hu ny
    intro f hf x p t q k m d
    have j := (S.valid U hu).1 f hf
    obtain ⟨⟨nx,r,hr,rk⟩,sx,_,g⟩ := (e x p).mp k
    have st := preMoveHS H S T j _ sx _ m
    refine (e t q).mpr ⟨⟨st.1,r,hr,rankMove H S T l j x nx t m r rk⟩,st,dst (S.auto f j) d,?_⟩
    refine (preEquivariant H S T cl j (fun i => i.elim x v) (fun i => i.elim t v) ?_
      (parse φ) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) p q d).mp g
    rintro (_|i)
    · exact ⟨nx,m⟩
    exact ⟨(hv i).1,u f hf i⟩
  intro ta r hr t ht
  have rk := l.2.2.2.2.2
  obtain ⟨x,⟨p,k⟩,s,hs,h⟩ := ((rk.2 _ _ hr).2 t).mp ht
  obtain ⟨b,hb,m⟩ := ((e x p).mp k).1.2
  obtain rfl := (rk.1 x).unique hs m
  exact h.elim (ta s hb t) (fun e => e.symm ▸ hb)

theorem preGround : preGround_type.{w} := by
  obtain ⟨C,c,_,h⟩ := SymmetricTruth.preSymmetry.{w}
  obtain ⟨J,_,k⟩ := names.{w}
  refine ⟨C,c,J,?_⟩
  intro A _ E H P R o D F S
  obtain ⟨cl,T,_⟩ := h E H P R o D F S
  have l := ((k E).2 H).1
  exact ⟨cl,l,T,preCollectionNames H S T l cl⟩


open private ambient from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01

section
variable {M W G : ZFSet.{u}} [Nonempty ↥M] {P R o D F : ↥M} {N : Names.Codes}

def world (N : Names.Codes) (c : Rel 1) (P D F : ↥M) (G W : ZFSet.{u}) :=
  ∀ z, z ∈ W ↔ ∃ x : ↥M, HS (B M) c P D F x ∧ val Vmem N G x.val z

theorem preExtension (tr : transSet Vmem M) (H : modelsZF (B M))
    (S : PreSystem (B M) P R o D F) (T : action (B M) c P D)
    (Lw : laws (M := ZFSet.{u}) Vmem N) (l : laws (B M) J)
    (gen : isGeneric Vmem M P.val R.val G) :
    ∃ W, world N c P D F G W ∧ transSet Vmem W ∧ M ⊆ W := by
  let I := {x : ↥M // HS (B M) c P D F x}
  have ev (x : I) := ((Lw.2.2.2.2.1 G).1 x.val.val).exists
  choose f hf using ev
  let W := ZFSet.range f
  have hw : world N c P D F G W := by
    intro z
    rw [show W = ZFSet.range f from rfl,ZFSet.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,hf x⟩
    rintro ⟨x,hx,k⟩
    exact ⟨⟨x,hx⟩,((Lw.2.2.2.2.1 G).1 x.val).unique (hf ⟨x,hx⟩) k⟩
  refine ⟨W,hw,?_,?_⟩
  · intro z hz t ht
    obtain ⟨x,n,v⟩ := (hw z).mp hz
    obtain ⟨s,⟨p,_,i⟩,vs⟩ := ((Lw.2.2.2.2.1 G).2 _ _ v t).mp ht
    obtain ⟨hs,mp,r⟩ := graphDown tr (x := x) i
    exact (hw t).mpr ⟨⟨s,hs⟩,((unfoldHS H c P D F x).mp n).2.2 _ _ r,vs⟩
  intro z hz
  obtain ⟨x,ck,_⟩ := (l.2.2.1 o).1 ⟨z,hz⟩
  have g := (ExternalGround.groundGeneric M tr P R G (fun _ h => gen.1.1 _ h)).mpr gen
  obtain ⟨p,hp⟩ := g.1.2.1
  have ho : o.val ∈ G := g.1.2.2.1 p hp o S.pos.2.1 (S.pos.2.2 p (g.1.1 p hp))
  exact (hw z).mpr ⟨x,(preCheckFixed H S T l _ x ck).1,externalCheck tr H Lw l ho z hz x ck⟩

variable [Nonempty ↥W]

def represents (N : Names.Codes) (c : Rel 1) (P D F : ↥M) (G : ZFSet.{u}) (x : ↥M) (z : ↥W) :=
  HS (B M) c P D F x ∧ val Vmem N G x.val z.val

def small (N J : Names.Codes) (c : Rel 1) (P D F : ↥M) (G : ZFSet.{u}) (a : ↥M) (z : ↥W) :=
  ∃ x : ↥M, represents N c P D F G x z ∧ level (B M) J P a x

def truthAt (C : Atomic.Codes) (N : Names.Codes) (c : Rel 1) (P R D F : ↥M) (G : ZFSet.{u}) :=
  ∀ {α : Type} (φ : Form α) (v : α → ↥M), (∀ i, HS (B M) c P D F (v i)) →
    (holds N c M P D F G v φ ↔ ∃ p : ↥M, p.val ∈ G ∧
      forces (B M) C P R (HS (B M) c P D F) v (parse φ) Fin.elim0 p)

theorem realized (Lw : laws (M := ZFSet.{u}) Vmem N) (hw : world N c P D F G W)
    {α : Type} (φ : Form α) (v : α → ↥M) (w : α → ↥W)
    (ev : ∀ i, val Vmem N G (v i).val (w i).val) :
    holds N c M P D F G v φ ↔ Core.satisfies (B W) φ w := by
  constructor
  · rintro ⟨U,hu,u,h,k⟩
    have e : U = W := ZFSet.ext fun z => (hu z).trans (hw z).symm
    subst U
    have d : u = w := funext fun i =>
      Subtype.ext (((Lw.2.2.2.2.1 G).1 (v i).val).unique (h i) (ev i))
    exact d ▸ k
  exact fun h => ⟨W,hw,w,ev,h⟩

theorem evaluateCollection (tr : transSet Vmem M)
    (Lw : laws (M := ZFSet.{u}) Vmem N) (hw : world N c P D F G W)
    (gen : isGeneric Vmem M P.val R.val G) (col : collect (B M) C c J P R D F) (truth : truthAt C N c P R D F G)
    (a : ↥M) (φ : Form (Option (Fin n))) (w : Fin n → ↥W) :
    ∃ (b : ↥W) (y : ↥M), represents N c P D F G y b ∧
      (transSet (B M) a → ∀ r, nameRank (B M) J y r → setIncl (B M) r a) ∧
      ∀ z : ↥W, (B W) z b ↔ small N J c P D F G a z ∧
        Core.satisfies (B W) φ (fun i => i.elim z w) := by
  choose v hv using fun i => (hw _).mp (w i).property
  obtain ⟨y,sy,e,bound⟩ := col a φ v (fun i => (hv i).1)
  obtain ⟨b,hb,_⟩ := (Lw.2.2.2.2.1 G).1 y.val
  refine ⟨⟨b,(hw b).mpr ⟨y,sy,hb⟩⟩,y,⟨sy,hb⟩,bound,?_⟩
  intro z
  have test (x : ↥M) (hx : represents N c P D F G x z) :=
    (realized Lw hw φ (fun i => i.elim x v) (fun i => i.elim z w)
      (by rintro (_|i); exact hx.2; exact (hv i).2)).symm.trans
    (truth φ _ (by rintro (_|i); exact hx.1; exact (hv i).1))
  change z.val ∈ b ↔ _
  refine ((Lw.2.2.2.2.1 G).2 _ _ hb z.val).trans ?_
  constructor
  · rintro ⟨s,⟨p,hp,i⟩,vs⟩
    obtain ⟨hs,mp,r⟩ := graphDown tr (x := y) i
    obtain ⟨l,h,_,k⟩ := (e _ _).mp r
    exact ⟨⟨⟨s,hs⟩,⟨h,vs⟩,l⟩,(test ⟨s,hs⟩ ⟨h,vs⟩).mpr ⟨⟨p,mp⟩,hp,k⟩⟩
  rintro ⟨⟨x,hx,l⟩,t⟩
  obtain ⟨p,hp,k⟩ := (test x hx).mp t
  have pp : (B M) p P := by
    exact gen.1.1 _ hp
  exact ⟨x.val,⟨p.val,hp,graphUp tr ((e x p).mpr ⟨l,hx.1,pp,k⟩)⟩,hx.2⟩


variable (tr : transSet Vmem M) (H : modelsZF (B M))
  (Lw : laws (M := ZFSet.{u}) Vmem N) (l : laws (B M) J)
  (hw : world N c P D F G W) (tw : transSet Vmem W)
  (gen : isGeneric Vmem M P.val R.val G) (col : collect (B M) C c J P R D F)
  (ht : truthAt C N c P R D F G)

omit [Nonempty ↥W] in
include tr H Lw l in
theorem child {x r : ↥M} {z t : ↥W} (hx : represents N c P D F G x z)
    (hr : nameRank (B M) J x r) (h : (B W) t z) : small N J c P D F G r t := by
  obtain ⟨s,⟨p,_,k⟩,v⟩ := ((Lw.2.2.2.2.1 G).2 _ _ hx.2 t.val).mp h
  obtain ⟨hs,mp,j⟩ := graphDown tr (x := x) k
  have a := ((unfoldHS H c P D F x).mp hx.1).2.2 _ _ j
  have rk := l.2.2.2.2.2
  obtain ⟨b,hb,_⟩ := rk.1 ⟨s,hs⟩
  exact ⟨⟨s,hs⟩,⟨a,v⟩,a.1,b,((rk.2 _ _ hr).2 b).mpr
    ⟨⟨s,hs⟩,⟨⟨p,mp⟩,j⟩,b,hb,.inr rfl⟩,hb⟩

omit [Nonempty ↥W] in
include tw in
theorem extW {b t : ↥W} (e : ∀ z, (B W) z b ↔ (B W) z t) : b = t := by
  apply Subtype.ext
  apply ZFSet.ext
  intro z
  exact ⟨fun h => (e ⟨z,tw _ b.property _ h⟩).mp h,
    fun h => (e ⟨z,tw _ t.property _ h⟩).mpr h⟩

include tr H Lw l hw tw gen col ht
theorem subsetBound {x r : ↥M} {z t : ↥W} (hx : represents N c P D F G x z)
    (hr : nameRank (B M) J x r) (sub : setIncl (B W) t z) :
    ∃ y s : ↥M, represents N c P D F G y t ∧ nameRank (B M) J y s ∧ setIncl (B M) s r := by
  obtain ⟨b,y,hy,bound,hb⟩ := evaluateCollection tr Lw hw gen col ht r
    (mem none (some 0)) ![t]
  have e : b = t := by
    apply extW tw
    intro u
    exact (hb u).trans ⟨fun h => h.2,fun h => ⟨child tr H Lw l hx hr (sub u h),h⟩⟩
  subst b
  have rk := l.2.2.2.2.2
  obtain ⟨s,hs,_⟩ := rk.1 y
  exact ⟨y,s,hy,hs,bound (rk.2 _ _ hr).1.1 s hs⟩

theorem powers : Core.satisfies (B W) powerSetAx default := by
  apply (powerSetSemantics _).mpr
  intro z
  obtain ⟨x,hx,v⟩ := (hw _).mp z.property
  obtain ⟨r,hr,_⟩ := l.2.2.2.2.2.1 x
  obtain ⟨a,ha⟩ := power H r
  obtain ⟨b,_,_,_,hb⟩ := evaluateCollection tr Lw hw gen col ht a
    (Core.subset none (some 0)) ![z]
  refine ⟨b,fun t => (hb t).trans ?_⟩
  have e : Core.satisfies (B W) (Core.subset none (some (0 : Fin 1)))
      (fun i => i.elim t ![z]) ↔ setIncl (B W) t z := by
    let _ := interpret (B W)
    simp only [Core.satisfies,Core.subset,Core.ball,univClause,Formula.realize_imp,memReal,Option.elim]
    rfl
  refine ⟨fun h => e.mp h.2,fun h => ⟨?_,e.mpr h⟩⟩
  obtain ⟨y,s,k,m,d⟩ := subsetBound tr H Lw l hw tw gen col ht (z := z) (t := t)
    ⟨hx,v⟩ hr h
  exact ⟨y,k,k.1.1,s,(ha s).mpr d,m⟩

omit tw in
theorem unions : Core.satisfies (B W) unionAx default := by
  apply (unionSemantics _).mpr
  intro z
  obtain ⟨x,hx,v⟩ := (hw _).mp z.property
  have rk := l.2.2.2.2.2
  obtain ⟨r,hr,_⟩ := rk.1 x
  let φ : Form (Option (Fin 1)) := Core.bex (some 0) (mem (some none) none)
  obtain ⟨b,_,_,_,hb⟩ := evaluateCollection tr Lw hw gen col ht r φ ![z]
  refine ⟨b,fun t => (hb t).trans ?_⟩
  have e : Core.satisfies (B W) φ (fun i => i.elim t ![z]) ↔
      ∃ u, (B W) u z ∧ (B W) t u := by
    let _ := interpret (B W)
    simp only [φ,Core.satisfies,Core.bex,existClause,Formula.realize_inf,memReal,Option.elim]
    rfl
  refine ⟨fun h => e.mp h.2,fun h => ⟨?_,e.mpr h⟩⟩
  obtain ⟨u,hu,i⟩ := h
  obtain ⟨y,hy,_,s,hs,m⟩ := child tr H Lw l (z := z) ⟨hx,v⟩ hr hu
  obtain ⟨d,hd,nd,q,hq,j⟩ := child tr H Lw l hy m i
  exact ⟨d,hd,nd,q,(rk.2 _ _ hr).1.1 s hs q hq,j⟩


omit tw in
theorem pairs : Core.satisfies (B W) pairingAx default := by
  apply (pairingSemantics _).mpr
  intro z t
  obtain ⟨x,hx,v⟩ := (hw _).mp z.property
  obtain ⟨y,hy,u⟩ := (hw _).mp t.property
  have rk := l.2.2.2.2.2
  obtain ⟨r,hr,_⟩ := rk.1 x
  obtain ⟨s,hs,_⟩ := rk.1 y
  obtain ⟨a,ha⟩ := two H r s
  let φ : Form (Option (Fin 2)) := Core.eq none (some 0) ⊔ Core.eq none (some 1)
  obtain ⟨b,_,_,_,hb⟩ := evaluateCollection tr Lw hw gen col ht a φ ![z,t]
  refine ⟨b,fun d => (hb d).trans ?_⟩
  have e : Core.satisfies (B W) φ (fun i => i.elim d ![z,t]) ↔ d = z ∨ d = t := by
    let _ := interpret (B W)
    exact Formula.realize_sup
  refine ⟨fun h => e.mp h.2,fun h => ⟨?_,e.mpr h⟩⟩
  rcases h with rfl|rfl
  · exact ⟨x,⟨hx,v⟩,hx.1,r,(ha r).mpr (.inl rfl),hr⟩
  exact ⟨y,⟨hy,u⟩,hy.1,s,(ha s).mpr (.inr rfl),hs⟩

omit tw in
theorem separates (φ : Form (Option (Fin n))) : Core.satisfies (B W) (separation φ) default := by
  apply (separationSemantics _ φ).mpr
  intro z w
  obtain ⟨x,hx,v⟩ := (hw _).mp z.property
  obtain ⟨r,hr,_⟩ := l.2.2.2.2.2.1 x
  let ψ : Form (Option (Fin (n+1))) := mem none (some 0) ⊓ Formula.relabel (Option.map Fin.succ) φ
  obtain ⟨b,_,_,_,hb⟩ := evaluateCollection tr Lw hw gen col ht r ψ (Fin.cons z w)
  refine ⟨b,fun t => (hb t).trans ?_⟩
  have e : Core.satisfies (B W) ψ (fun i => i.elim t (Fin.cons z w)) ↔
      (B W) t z ∧ Core.satisfies (B W) φ (fun i => i.elim t w) := by
    let _ := interpret (B W)
    have h : (fun i => Option.elim i t (Fin.cons z w)) ∘ Option.map Fin.succ =
        fun i => i.elim t w := by
      funext i
      cases i <;> simp [Option.elim]
    simp only [Core.satisfies,ψ,Formula.realize_inf,Formula.realize_relabel,h,memReal]
    rfl
  exact ⟨fun h => e.mp h.2,fun h => ⟨child tr H Lw l (z := z) ⟨hx,v⟩ hr h.1,e.mpr h⟩⟩
end

section
variable {M W : ZFSet.{u}} [Nonempty ↥M] [Nonempty ↥W]
theorem inherited (tr : transSet Vmem M) (H : modelsZF (B M))
    (tw : transSet Vmem W) (inc : M ⊆ W) :
    Core.satisfies (B W) extensionalityAx default ∧ Core.satisfies (B W) emptySetAx default ∧
    Core.satisfies (B W) infinityAx default ∧ Core.satisfies (B W) foundationAx default := by
  obtain ⟨a,⟨e,he,em⟩,succ⟩ := (infinitySemantics _).mp
    (H _ ((memZF _).mpr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  let j : ↥M → ↥W := fun x => ⟨x.val,inc x.property⟩
  have emptyW (z : ↥W) (h : (B W) z (j e)) : False := em ⟨z.val,tr _ e.property _ h⟩ h
  refine ⟨(extensionalitySemantics _).mpr (fun _ _ => extW tw),
    (emptySetSemantics _).mpr ⟨j e,emptyW⟩,
    (infinitySemantics _).mpr ⟨j a,⟨j e,he,emptyW⟩,?_⟩,(foundationSemantics _).mpr ?_⟩
  · intro t ht
    let b : ↥M := ⟨t.val,tr _ a.property _ ht⟩
    obtain ⟨u,hu,h⟩ := succ b ht
    refine ⟨j u,hu,fun s => ⟨?_,?_⟩⟩
    · intro hs
      rcases (h ⟨s.val,tr _ u.property _ hs⟩).mp hs with q|q
      · exact .inl q
      exact .inr (Subtype.ext (congrArg (fun d : ↥M => d.val) q))
    rintro (hs|rfl)
    · exact (h ⟨s.val,tr _ b.property _ hs⟩).mpr (.inl hs)
    exact (h b).mpr (.inr rfl)
  rintro x ⟨y,hy⟩
  obtain ⟨t,ht,k⟩ := (foundationSemantics _).mp
    (ambient.{u} _ ((memZF _).mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
      x.val ⟨y.val,hy⟩
  exact ⟨⟨t,tw _ x.property _ ht⟩,ht,fun z => k z.val⟩
end


section
variable {M W G : ZFSet.{u}} [Nonempty ↥M] [Nonempty ↥W] {P R o D F : ↥M} {N : Names.Codes}

theorem fragmentReal (tr : transSet Vmem M) (H : modelsZF (B M))
    (Lw : laws (M := ZFSet.{u}) Vmem N) (l : laws (B M) J)
    (hw : world N c P D F G W) (tw : transSet Vmem W) (inc : M ⊆ W)
    (gen : isGeneric Vmem M P.val R.val G) (col : collect (B M) C c J P R D F)
    (ht : truthAt C N c P R D F G) :
    ∀ σ, fragment σ → Core.satisfies (B W) σ default := by
  obtain ⟨ext,em,inf,fd⟩ := inherited tr H tw inc
  rintro σ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨n,φ,rfl⟩)
  · exact ext
  · exact em
  · exact pairs tr H Lw l hw gen col ht
  · exact unions tr H Lw l hw gen col ht
  · exact powers tr H Lw l hw tw gen col ht
  · exact inf
  · exact fd
  exact separates tr H Lw l hw gen col ht φ

def extensionResult (N J : Names.Codes) (c : Rel 1) (P R D F : ↥M) :=
  ∀ G, isGeneric Vmem M P.val R.val G →
    ∃ W : ZFSet.{u}, world N c P D F G W ∧ transSet Vmem W ∧ M ⊆ W ∧
      ∃ _ : Nonempty ↥W, (∀ σ, fragment σ → Core.satisfies (B W) σ default) ∧
        ∀ x r : ↥M, HS (B M) c P D F x → nameRank (B M) J x r →
          ∀ z, val Vmem N G x.val z → ∀ t ∈ W, t ⊆ z →
            ∃ y s : ↥M, HS (B M) c P D F y ∧ nameRank (B M) J y s ∧
              setIncl (B M) s r ∧ val Vmem N G y.val t

theorem preGenericResult (tr : transSet Vmem M) (H : modelsZF (B M))
    (S : PreSystem (B M) P R o D F) (T : action (B M) c P D)
    (Lw : laws (M := ZFSet.{u}) Vmem N) (l : laws (B M) J)
    (col : collect (B M) C c J P R D F)
    (ht : ∀ G, isGeneric Vmem M P.val R.val G → truthAt C N c P R D F G) :
    extensionResult N J c P R D F := by
  intro G gen
  obtain ⟨W,hw,tw,inc⟩ := preExtension tr H S T Lw l gen
  let _ : Nonempty ↥W := ⟨⟨P.val,inc P.property⟩⟩
  refine ⟨W,hw,tw,inc,inferInstance,fragmentReal tr H Lw l hw tw inc gen col (ht G gen),?_⟩
  intro x r hx hr z vz t mt sub
  obtain ⟨y,s,⟨sy,v⟩,hs,d⟩ := subsetBound tr H Lw l hw tw gen col (ht G gen)
    (z := ⟨z,(hw z).mpr ⟨x,hx,vz⟩⟩) (t := ⟨t,mt⟩) ⟨hx,vz⟩ hr (fun _ h => sub h)
  exact ⟨y,s,sy,hs,d,v⟩
end


/- Formulas used to bring the entire symmetric system down to an elementary collapse. -/
section
open private realGraph realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {α : Type}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))

private def posCode (P R o : α) : Form α :=
  ((exist (mem v0 (↑₁ P)) ⊓
    (Core.ball R (Core.bex (↑₁ P) (Core.bex (↑₂ P) (Core.pair v1 v0 v2))) ⊓
    (Core.ball P (Core.eval (↑₁ R) v0 v0) ⊓
      univ (univ (univ ((mem v2 (↑₃ P)).imp ((mem v1 (↑₃ P)).imp ((mem v0 (↑₃ P)).imp
        ((Core.eval (↑₃ R) v2 v1).imp ((Core.eval (↑₃ R) v1 v0).imp (Core.eval (↑₃ R) v2 v0))))))))))) ⊓
    (mem o P ⊓ Core.ball P (Core.eval (↑₁ R) v0 (↑₁ o))))

private theorem posReal (P R o : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (posCode P R o) s ↔ (isPreorder E (s P) (s R) ∧ greatest E (s P) (s R) (s o)) := by
  let _ := interpret E
  simp only [posCode,Core.ball,Core.bex,existClause,univClause,Formula.realize_inf,
    Formula.realize_imp,memReal,pairReal,realEval,Option.elim]
  rfl

private def autoCode (P R f : α) : Form α :=
  functionGraph f P ⊓
    (univ ((mem v0 (↑₁ P)).iff (exist (Core.eval (↑₂ f) v0 v1))) ⊓
    (univ (univ (univ ((Core.eval (↑₃ f) v2 v0).imp
      ((Core.eval (↑₃ f) v1 v0).imp (Core.eq v2 v1))))) ⊓
    univ (univ (univ (univ ((Core.eval (↑₄ f) v3 v1).imp ((Core.eval (↑₄ f) v2 v0).imp
      ((Core.eval (↑₄ R) v3 v2).iff (Core.eval (↑₄ R) v1 v0)))))))))

private theorem autoReal (P R f : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (autoCode P R f) s ↔ Auto E (s P) (s R) (s f) := by
  let _ := interpret E
  simp only [autoCode,existClause,univClause,Formula.realize_inf,Formula.realize_iff,
    Formula.realize_imp,memReal,realGraph,realEval,eqReal,Option.elim]
  constructor
  · rintro ⟨h,k,i,j⟩
    exact ⟨h,k,i _ _ _,j _ _ _ _⟩
  exact fun h => ⟨h.fn,h.onto,fun _ _ _ => h.inj,fun _ _ _ _ => h.order⟩

private def inverseCode (f g : α) :=
  univ (univ ((Core.eval (↑₂ f) v1 v0).imp (Core.eval (↑₂ g) v0 v1)))

private def compositionCode (f g h : α) :=
  univ (univ (univ ((Core.eval (↑₃ g) v2 v1).imp
    ((Core.eval (↑₃ f) v1 v0).imp (Core.eval (↑₃ h) v2 v0)))))

private def groupCode (D : α) :=
  exist (mem v0 (↑₁ D)) ⊓
    (Core.ball D (Core.bex (↑₁ D) (inverseCode v1 v0)) ⊓
      Core.ball D (Core.ball (↑₁ D) (Core.bex (↑₂ D) (compositionCode v2 v1 v0))))

private theorem groupReal (D : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (groupCode D) s ↔ subgroup E (s D) := by
  let _ := interpret E
  simp only [groupCode,inverseCode,compositionCode,Core.ball,Core.bex,existClause,univClause,
    Formula.realize_inf,Formula.realize_imp,memReal,realEval,Option.elim]
  rfl

private def conjugateCode (f g h : α) :=
  univ (univ (univ (univ ((Core.eval (↑₄ g) v3 v2).imp ((Core.eval (↑₄ f) v3 v1).imp
    ((Core.eval (↑₄ f) v2 v0).imp (Core.eval (↑₄ h) v1 v0)))))))

private def systemCode (P R o D F : α) :=
  posCode P R o ⊓
  (Core.ball D (Core.eval v0 (↑₁ o) (↑₁ o)) ⊓
  (Core.ball D (autoCode (↑₁ P) (↑₁ R) v0) ⊓
  (groupCode D ⊓
  (exist (mem v0 (↑₁ F)) ⊓
  (Core.ball F (Core.subset v0 (↑₁ D) ⊓ groupCode v0) ⊓
  (univ (univ ((mem v1 (↑₂ F)).imp ((Core.subset v1 v0).imp
    ((Core.subset v0 (↑₂ D)).imp ((groupCode v0).imp (mem v0 (↑₂ F))))))) ⊓
  (univ (univ ((mem v1 (↑₂ F)).imp ((mem v0 (↑₂ F)).imp (Core.bex (↑₂ F)
    (univ ((mem v0 v1).iff (mem v0 v3 ⊓ mem v0 v2))))))) ⊓
  Core.ball D (Core.ball (↑₁ F) (Core.bex (↑₂ F)
    (univ ((mem v0 v1).iff (mem v0 (↑₄ D) ⊓ Core.bex v2 (conjugateCode v4 v0 v1)))))))))))))

private theorem systemReal (P R o D F : α) (s : α → A) :
    @Formula.Realize L A (interpret E) α (systemCode P R o D F) s ↔
      PreSystem E (s P) (s R) (s o) (s D) (s F) := by
  let _ := interpret E
  simp only [systemCode,posReal,autoReal,groupReal,conjugateCode,Core.subset,Core.ball,Core.bex,
    existClause,univClause,Formula.realize_inf,Formula.realize_iff,Formula.realize_imp,
    memReal,realEval,Option.elim]
  constructor
  · rintro ⟨p,f,a,g,n,v,b,i,j⟩
    exact ⟨p,f,a,g,n,v,b,i,j⟩
  exact fun h => ⟨h.pos,h.fixed,h.auto,h.group,h.nonempty,h.valid,h.up,h.inter,h.normal⟩
end


private theorem liftForcing (tests : Specs.JointFoundations.FND02.LocalTest.setTransfer_type.{u})
    (C : Atomic.Codes) (c : Rel 1) (σ : L.Sentence)
    (test : ∀ (K : ZFSet.{u}) [Nonempty ↥K], transSet Vmem K → modelsZF (B K) →
      Countable ↥K → ∀ P R o D F : ↥K, PreSystem (B K) P R o D F →
      ∀ p, (B K) p P → forces (B K) C P R (HS (B K) c P D F) default (parse σ) Fin.elim0 p)
    (M : ZFSet.{u}) [Nonempty ↥M] (tr : transSet Vmem M) (H : modelsZF (B M))
    (P R o D F : ↥M) (S : PreSystem (B M) P R o D F) (p : ↥M) (hp : (B M) p P) :
    forces (B M) C P R (HS (B M) c P D F) default (parse σ) Fin.elim0 p := by
  obtain ⟨K,g,j,b,_,e,el⟩ := tests M tr ∅ (by simp) ![P,R,o,D,F,p]
  let _ : Nonempty ↥K := g.1
  have HK : modelsZF (B K) := by
    intro τ hτ
    apply (el τ default).mpr
    have eq : j ∘ (default : Empty → ↥K) = default := funext fun i => nomatch i
    rw [eq]
    exact H τ hτ
  have sk : PreSystem (B K) (b 0) (b 1) (b 2) (b 3) (b 4) := by
    apply (systemReal (E := B K) 0 1 2 3 4 b).mp
    apply (el _ b).mpr
    rw [e]
    exact (systemReal (E := B M) 0 1 2 3 4 ![P,R,o,D,F,p]).mpr S
  have pk : (B K) (b 5) (b 0) := by
    apply (el (mem 5 0) b).mpr
    rw [e]
    exact hp
  obtain ⟨code,h⟩ := codeExists.{u+1} C c σ
  have t := test K g.2.1 HK g.2.2.1 _ _ _ _ _ sk _ pk
  have m := (transportCode (E := B K) h (B M) j (el code)
    (b 0) (b 1) (b 3) (b 4) (b 5) default).mp t
  have eq : j ∘ (default : Empty → ↥K) = default := funext fun i => nomatch i
  have eb (i) : j (b i) = ![P,R,o,D,F,p] i := congrFun e i
  rw [eq,eb,eb,eb,eb,eb] at m
  exact m

section
open TruthProof
open private useT useReal witnessF witReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "↑₁" x:max => some x
local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))
local notation "↑₄" x:max => some (some (some (some x)))
local notation "↑₅" x:max => some (some (some (some (some x))))
local notation "↑₆" x:max => some (some (some (some (some (some x)))))

private def clauseCode {α : Type} (C : Atomic.Codes) (P R : α) :=
  (univ (univ (univ ((useT C.member (↑₃ P) (↑₃ R) v2 v1 v0).iff
    (Core.ball (↑₃ P) ((Core.eval (↑₄ R) v0 v1).imp (Core.bex (↑₄ P)
      (Core.eval (↑₅ R) v0 v1 ⊓ witnessF C (↑₅ P) (↑₅ R) v4 v3 v0)))))))) ⊓
  (univ (univ (univ ((useT C.inclusion (↑₃ P) (↑₃ R) v2 v1 v0).iff
    (univ (univ ((Core.eval v4 v1 v0).imp (Core.ball (↑₅ P)
      ((Core.eval (↑₆ R) v0 v3).imp ((Core.eval (↑₆ R) v0 v1).imp
        (useT C.member (↑₆ P) (↑₆ R) v2 v4 v0)))))))))) ⊓
  univ (univ (Core.ball (↑₂ P) ((useT C.equal (↑₃ P) (↑₃ R) v2 v1 v0).iff
    (useT C.inclusion (↑₃ P) (↑₃ R) v2 v1 v0 ⊓ useT C.inclusion (↑₃ P) (↑₃ R) v1 v2 v0)))))

private theorem clauseReal {α : Type} (C : Atomic.Codes) (P R : α) (s : α → A) :
    Core.truth E (clauseCode C P R) s ↔ Atomic.clauses E C (s P) (s R) := by
  let _ := interpret E
  simp only [Core.truth,clauseCode,Core.ball,Core.bex,univClause,existClause,
    Formula.realize_inf,Formula.realize_iff,Formula.realize_imp,memReal,realEval,
    useReal,witReal,Option.elim]
  rfl
end

open LocalTest
open private hull collapse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalTest

/-- In the metatheory, a well-founded membership structure also admits the
countable test directly. The hull includes every parameter of the system. -/
private theorem wellFoundedTest (C : Atomic.Codes) (c : Rel 1)
    (test : ∀ (K : ZFSet.{u}) [Nonempty ↥K], transSet Vmem K → modelsZF (B K) →
      ∀ P R o D F : ↥K, PreSystem (B K) P R o D F → Atomic.clauses (B K) C P R ∧
      ∀ σ, fragment σ → ∀ p, (B K) p P →
        forces (B K) C P R (HS (B K) c P D F) default (parse σ) Fin.elim0 p)
    {X : Type (u+1)} [Nonempty X] (E : X → X → Prop) (h : modelsZF E) (wf : WellFounded E)
    (P R o D F : X) (S : PreSystem E P R o D F) (p : X) (hp : E p P) :
    Atomic.clauses E C P R ∧ ∀ σ, fragment σ →
      forces E C P R (HS E c P D F) default (parse σ) Fin.elim0 p := by
  let _ := interpret E
  let a := ![P,R,o,D,F,p]
  obtain ⟨H,hc,hn,ha⟩ := hull a
  let r : H → H → Prop := fun x y => E x.val y.val
  have ext : ∀ x y, (∀ z, r z x ↔ r z y) → x = y := by
    apply (extensionalitySemantics r).mp
    apply (H.subtype.map_formula Core.extensionalityAx default).mp
    exact h _ ((memZF _).mpr (.inl rfl))
  obtain ⟨K,tk,e,he⟩ := collapse r (InvImage.wf (fun x : H => x.val) wf) ext
  let _ := interpret (B K)
  let _ : Nonempty ↥K := hn.map e
  let iso : H ≃[L] ↥K := {
    toEquiv := e
    map_fun' := fun f => nomatch f
    map_rel' := fun R v => he (v (Fin.cast R.down.symm 0)) (v (Fin.cast R.down.symm 1)) }
  let j : ↥K → X := H.subtype ∘ e.symm
  have el {β : Type} (φ : Form β) (v : β → ↥K) :
      Core.truth (B K) φ v ↔ Core.truth E φ (j ∘ v) :=
    (StrongHomClass.realize_formula iso.symm φ (v := v)).symm.trans
      (H.subtype.map_formula φ (e.symm ∘ v)).symm
  let b := fun i => e ⟨a i,ha i⟩
  have eb : j ∘ b = a := by
    funext i
    change (e.symm (e (⟨a i,ha i⟩ : H))).val = _
    rw [e.symm_apply_apply]
  have eq : j ∘ (default : Empty → ↥K) = default := funext fun i => nomatch i
  have hk : modelsZF (B K) := by
    intro τ hτ
    apply (el τ default).mpr
    rw [eq]
    exact h τ hτ
  have sk : PreSystem (B K) (b 0) (b 1) (b 2) (b 3) (b 4) := by
    apply (systemReal (E := B K) 0 1 2 3 4 b).mp
    apply (el _ b).mpr
    rw [eb]
    exact (systemReal (E := E) 0 1 2 3 4 a).mpr S
  have pk : (B K) (b 5) (b 0) := by
    apply (el (mem 5 0) b).mpr
    rw [eb]
    exact hp
  obtain ⟨cl,f⟩ := test K tk hk _ _ _ _ _ sk
  constructor
  · apply (clauseReal (E := E) C 0 1 a).mp
    rw [← eb]
    exact (el _ b).mp ((clauseReal _ _ _ _).mpr cl)
  intro σ hσ
  obtain ⟨code,comp⟩ := codeExists.{u+1} C c σ
  have m := (transportCode (E := B K) comp E j (el code)
    (b 0) (b 1) (b 3) (b 4) (b 5) default).mp (f σ hσ _ pk)
  have ea (i) : j (b i) = a i := congrFun eb i
  rw [eq,ea,ea,ea,ea,ea] at m
  exact m


private theorem results : preActual_type.{u} ∧ preForcing_type.{u} := by
  obtain ⟨tests,C,N,c,Lw,act,t⟩ := SymmetricTruth.preTruth.{u}
  obtain ⟨J,_,k⟩ := names.{u+1}
  have main (M : ZFSet.{u}) [Nonempty ↥M] (tr : transSet Vmem M) (H : modelsZF (B M))
      (P R o D F : ↥M) (S : PreSystem (B M) P R o D F) :
      laws (B M) J ∧ Atomic.clauses (B M) C P R ∧ action (B M) c P D ∧
      collect (B M) C c J P R D F ∧ extensionResult N J c P R D F := by
    have l := ((k _).2 H).1
    have T := act _ H P R o D F S
    have pos := S.pos.1
    obtain ⟨_,_,_,sub,u⟩ := t c emptySetAx
    have cl := (u M tr (fun σ h => H σ (sub h)) P R pos).1
    have col := preCollectionNames H S T l cl
    refine ⟨l,cl,T,col,preGenericResult tr H S T Lw l col ?_⟩
    intro G gen α φ v hv
    obtain ⟨_,_,_,d,m⟩ := t c φ
    exact ((m M tr (fun σ h => H σ (d h)) P R pos).2 D F v hv).2.1 G gen
  have forceAll (M : ZFSet.{u}) [Nonempty ↥M] (tr : transSet Vmem M) (H : modelsZF (B M))
      (P R o D F : ↥M) (S : PreSystem (B M) P R o D F) :
      ∀ σ, fragment σ → ∀ p, (B M) p P →
        forces (B M) C P R (HS (B M) c P D F) default (parse σ) Fin.elim0 p := by
    intro σ hσ
    refine liftForcing tests.1 C c σ ?_ M tr H P R o D F S
    intro K _ tk hk count Q A a U V sys p hp
    have pos := sys.pos.1
    obtain ⟨_,_,_,sub,u⟩ := t c σ
    have d := (u K tk (fun τ h => hk τ (sub h)) Q A pos).2 U V default
      (fun i => nomatch i)
    apply (d.2.2 count p hp).mpr
    intro G gen _
    obtain ⟨W,hw,_,_,ne,frag,_⟩ := (main K tk hk Q A a U V sys).2.2.2.2 G gen
    exact ⟨W,hw,default,(fun i => nomatch i),frag σ hσ⟩
  refine ⟨⟨tests,C,c,J,N,Lw,?_⟩,⟨C,c,J,?_⟩⟩
  · intro M _ tr H P R o D F S
    obtain ⟨l,cl,T,col,ex⟩ := main M tr H P R o D F S
    exact ⟨l,cl,T,col,ex,forceAll M tr H P R o D F S⟩
  intro X _ E H wf P R o D F S
  have test := wellFoundedTest.{u} C c (fun K _ tr h Q A a U V sys =>
    ⟨(main K tr h Q A a U V sys).2.1,forceAll K tr h Q A a U V sys⟩) E H wf P R o D F S
  have cl := (test o S.pos.2.1).1
  have l := ((k E).2 H).1
  have T := act E H P R o D F S
  exact ⟨cl,l,T,preCollectionNames H S T l cl,fun σ hσ p hp => (test p hp).2 σ hσ⟩

theorem preActual : preActual_type.{u} := results.{u}.1

theorem preForcing : preForcing_type.{u} := results.{u}.2

-- Specializations retaining the original partial-order interfaces.
section
variable (H : modelsZF E) (S : System E P R o D F) (T : action E c P D)
include H S

theorem support (v : Fin n → A) (hv : ∀ i, HS E c P D F (v i)) :
    ∃ U, E U F ∧ ∀ f, E f U → ∀ i, trName E c f (v i) (v i) :=
  preSupport H (toPreSystem S) v hv

include T
theorem supported {U : A} (hU : E U F) (ny : isName E P y)
    (move : ∀ f, E f U → ∀ s p t q, graphValue E y s p → trName E c f s t →
      graphValue E f p q → graphValue E y t q) : symmetric E c D F y :=
  preSupported H (toPreSystem S) T hU ny move
end

theorem collectionNames (H : modelsZF E) (S : System E P R o D F) (T : action E c P D)
    (l : laws E J) (cl : Atomic.clauses E C P R) : collect E C c J P R D F :=
  preCollectionNames H (toPreSystem S) T l cl

section
variable {M W G : ZFSet.{u}} [Nonempty ↥M] {P R o D F : ↥M} {N : Names.Codes}
theorem extension (tr : transSet Vmem M) (H : modelsZF (B M))
    (S : System (B M) P R o D F) (T : action (B M) c P D)
    (Lw : laws (M := ZFSet.{u}) Vmem N) (l : laws (B M) J)
    (gen : isGeneric Vmem M P.val R.val G) :
    ∃ W, world N c P D F G W ∧ transSet Vmem W ∧ M ⊆ W :=
  preExtension tr H (toPreSystem S) T Lw l gen

theorem genericResult (tr : transSet Vmem M) (H : modelsZF (B M))
    (S : System (B M) P R o D F) (T : action (B M) c P D)
    (Lw : laws (M := ZFSet.{u}) Vmem N) (l : laws (B M) J)
    (col : collect (B M) C c J P R D F)
    (ht : ∀ G, isGeneric Vmem M P.val R.val G → truthAt C N c P R D F G) :
    extensionResult N J c P R D F :=
  preGenericResult tr H (toPreSystem S) T Lw l col ht
end

theorem ground : ground_type.{w} := by
  obtain ⟨C,c,J,h⟩ := preGround.{w}
  exact ⟨C,c,J,fun E H P R o D F S => h E H P R o D F (toPreSystem S)⟩

theorem actual : actual_type.{u} := by
  obtain ⟨tests,C,c,J,N,l,h⟩ := preActual.{u}
  exact ⟨tests,C,c,J,N,l,fun M _ tr H P R o D F S => h M tr H P R o D F (toPreSystem S)⟩

theorem forcing : forcing_type.{u} := by
  obtain ⟨C,c,J,h⟩ := preForcing.{u}
  exact ⟨C,c,J,fun E H wf P R o D F S => h E H wf P R o D F (toPreSystem S)⟩

end JointFoundations.FND02.SymmetricSets
