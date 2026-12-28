import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SymmetricSets
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SymmetricModel
import Batteries.Tactic.OpenPrivate

universe w u
open FirstOrder FirstOrder.Language
namespace JointFoundations.FND02.SymmetricModel
open Core Core.ClassRec Core.Names Core.Forcing Core.Symmetry Core.Reduction Core.ForcingSyntax
open Symmetry SymmetricTruth SymmetricSets NameProof HierarchyProof
open Specs.JointFoundations.FND02.SymmetricModel Specs.JointFoundations.FND02.SymmetricTruth
open Specs.JointFoundations.FND02.SymmetricSets
open private pairReal graphDown graphUp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private witnessRank witnessReal leastCode leastReal leastUnique successorOrd from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private nameExt dst rankMove from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SymmetricNames
open private childName from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ForcingConventions
local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
local notation "B" M:max => inner Vmem M
variable {A : Type w} [Nonempty A] {E : A → A → Prop}
  {P R D F o : A} {c : Rel 1} {C : Atomic.Codes} {J : Names.Codes} {n : ℕ}
set_option maxHeartbeats 1500000

private theorem leastBound (H : modelsZF E) (l : laws E J) (f : Rel n) (v : Fin n → A) (d : A) :
    ∃ a, isOrdSet E a ∧ ∀ x, E x d → (∃ y, instanceRel E f v x y) →
      ∃ y r, instanceRel E f v x y ∧ nameRank E J y r ∧ E r a ∧
        ∀ z t, instanceRel E f v x z → nameRank E J z t → ¬ E t r := by
  let g := witnessRank J.rankF f
  have rk := l.2.2.2.2.2
  have ord (x r : A) (h : instanceRel E g v x r) : isOrdSet E r := by
    obtain ⟨y,_,k⟩ := (witnessReal J.rankF f v x r).mp h
    exact (rk.2 y r k).1
  obtain ⟨e,he⟩ := cut H d (fun x => ∃ y, instanceRel E f v x y) (exist f) v (by
    intro x
    let _ := interpret E
    simp only [Core.satisfies,existClause,instanceRel])
  have least (x : A) (hx : E x e) : ∃! r, instanceRel E (leastCode g) v x r := by
    obtain ⟨y,hy⟩ := ((he x).mp hx).2
    obtain ⟨r,hr,_⟩ := rk.1 y
    exact leastUnique H g v x (ord x) ⟨r,(witnessReal _ _ _ _ _).mpr ⟨y,hy,hr⟩⟩
  obtain ⟨b,hb⟩ := (exactImage E H (leastCode g) v e least).exists
  have ob (r) (hr : E r b) : isOrdSet E r := by
    obtain ⟨x,_,k⟩ := (hb r).mp hr
    exact ord x r ((leastReal g v x r).mp k).1
  obtain ⟨_,u,_,ou,h,_⟩ := ordinalFamily E H b ob
  obtain ⟨a,oa,ha⟩ := successorOrd H ou
  refine ⟨a,oa,?_⟩
  intro x hx ex
  have xe := (he x).mpr ⟨hx,ex⟩
  obtain ⟨r,hr,_⟩ := least x xe
  obtain ⟨k,m⟩ := (leastReal g v x r).mp hr
  obtain ⟨y,hy,ry⟩ := (witnessReal J.rankF f v x r).mp k
  exact ⟨y,r,hy,ry,(ha r).mpr (h r ((hb r).mpr ⟨x,xe,hr⟩)),
    fun z t hz ht lt => m t lt ((witnessReal J.rankF f v x t).mpr ⟨z,hz,ht⟩)⟩

local notation "up4" i:max => some (some (some (some i)))
private theorem encode (H : modelsZF E) (C : Atomic.Codes) (c : Rel 1) (P R D F : A)
    (φ : Rel n) (v : Fin n → A) :
    ∃ (f : Rel (n+4)) (u : Fin (n+4) → A), ∀ s p z, kuratowski E s p z →
      ∀ y, instanceRel E f u z y ↔ valueTest E C c P R D F φ v s y p := by
  obtain ⟨g,h⟩ := codeExists.{w} C c φ
  let i : Fin (n+4) → Option (Option (Option (Option (Fin (n+4))))) := fun j => up4 j
  let j := args (i 0) (i 1) (i 2) (i 3) none (fun a : Option (Option (Fin n)) =>
    a.elim (some (some none)) (fun b => b.elim (some none) (fun k => i k.succ.succ.succ.succ)))
  let f : Rel (n+4) := exist (exist (Core.pair (some none) none (some (some (some none))) ⊓
    (hsF c (i 0) (i 2) (i 3) (some (some none)) ⊓ Formula.relabel j g)))
  let u : Fin (n+4) → A := Fin.cons P (Fin.cons R (Fin.cons D (Fin.cons F v)))
  refine ⟨f,u,?_⟩
  intro s p z k y
  let _ := interpret E
  unfold instanceRel
  simp only [Core.satisfies,f,existClause,Formula.realize_inf,pairReal,hsReal,
    Formula.realize_relabel,Option.elim,i,u,Fin.cons_zero]
  have aux (t q : A) :
      (fun a => Option.elim a q (fun b => b.elim t (fun d => d.elim y (fun e => e.elim z u)))) ∘ j =
      args P R D F q (fun a : Option (Option (Fin n)) => a.elim y (fun b => b.elim t v)) := by
    funext a
    rcases a with _|(_|(_|(_|(_|(_|(_|a)))))) <;>
      simp only [j,args,i,Function.comp_apply,Option.elim,u,Fin.cons_zero,Fin.cons_succ] <;> rfl
  constructor
  · rintro ⟨t,q,m,hy,hg⟩
    obtain ⟨rfl,rfl⟩ := (pairEquality E H _ _ _ _ _ _ k m).mp rfl
    exact ⟨hy,(h E P R D F p _).mp ((congrArg (Formula.Realize g) (aux s p)).mp hg)⟩
  intro l
  refine ⟨s,p,k,l.1,?_⟩
  exact (congrArg (Formula.Realize g) (aux s p)).mpr ((h E P R D F p _).mpr l.2)

private theorem fixed (H : modelsZF E) (S : PreSystem E P R o D F) (T : action E c P D)
    (l : laws E J) (cl : Atomic.clauses E C P R)
    (a b : A) (hb : HS E c P D F b) (φ : Form (Option (Fin n))) (v : Fin n → A)
    (hv : ∀ i, HS E c P D F (v i))
    (e : ∀ y q, graphValue E b y q ↔ level E J P a y ∧ HS E c P D F y ∧ E q P ∧
        forces E C P R (HS E c P D F) (fun i => i.elim y v) (parse φ) Fin.elim0 q)
    (f : A) (hf : E f D) (fix : ∀ i, trName E c f (v i) (v i)) : trName E c f b b := by
  have step (g : A) (hg : E g D) (fg : ∀ i, trName E c g (v i) (v i))
      (s p t q : A) (k : graphValue E b s p) (m : trName E c g s t)
      (d : graphValue E g p q) : graphValue E b t q := by
    obtain ⟨⟨ns,r,hr,rk⟩,hs,_,h⟩ := (e s p).mp k
    have ht := preMoveHS H S T hg s hs t m
    refine (e t q).mpr ⟨⟨ht.1,r,hr,rankMove H S T l hg s ns t m r rk⟩,
      ht,dst (S.auto g hg) d,?_⟩
    apply (preEquivariant H S T cl hg (fun i => i.elim s v) (fun i => i.elim t v) ?_
      (parse φ) Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) p q d).mp h
    rintro (_|i)
    · exact ⟨ns,m⟩
    exact ⟨(hv i).1,fg i⟩
  obtain ⟨z,hz,_⟩ := (T f hf).1 b
  obtain ⟨nz,ez⟩ := (T f hf).2 b z hb.1 hz
  suffices z = b by exact this ▸ hz
  apply nameExt H nz hb.1
  intro t q
  rw [ez]
  constructor
  · rintro ⟨s,p,k,m,d⟩
    exact step f hf fix s p t q k m d
  intro k
  obtain ⟨g,hg,iv⟩ := S.group.2.1 f hf
  have rev : inv E g f := by
    intro i j d
    obtain ⟨p,hp⟩ := ((S.auto f hf).onto i).mp (((S.auto g hg).fn.1.1 i).mpr ⟨j,d⟩)
    exact ((S.auto g hg).fn.1.2 i (dst (S.auto f hf) hp)).unique (iv p i hp) d ▸ hp
  obtain ⟨nt,hq⟩ := childName H hb.1 k
  obtain ⟨p,d⟩ := ((S.auto f hf).onto q).mp hq
  obtain ⟨s,m,_⟩ := (T g hg).1 t
  exact ⟨s,p,step g hg (fun i => preUndo H S T hf hg iv (hv i).1 (fix i))
    t q s p k m (iv p q d),preUndo H S T hg hf rev nt m,d⟩

theorem imageNames (H : modelsZF E) (S : PreSystem E P R o D F) (T : action E c P D)
    (l : laws E J) (cl : Atomic.clauses E C P R) : images E C c J P R D F := by
  intro k φ v x hv hx
  obtain ⟨d,hd⟩ := (existsDomain E H x).exists
  obtain ⟨u,hu,_⟩ := existsProduct E H d P
  obtain ⟨f,w,hf⟩ := encode H C c P R D F φ v
  obtain ⟨a,oa,ha⟩ := leastBound H l f w u
  have par : ∀ i, HS E c P D F ((Fin.cons x v : Fin (k+1) → A) i) := by
    intro i
    cases i using Fin.cases <;> simp [hx,hv]
  obtain ⟨b,hb,e,_⟩ := preCollectionNames H S T l cl a (rangeFormula φ) (Fin.cons x v) par
  refine ⟨a,b,oa,hb,?_,e,?_⟩
  · intro s hs
    let V := valueTest E C c P R D F φ v s
    have bound (p) (hp : E p P) (ex : ∃ y, V y p) :
        ∃ y r, V y p ∧ nameRank E J y r ∧ E r a ∧
          ∀ z t, V z p → nameRank E J z t → ¬ E t r := by
      obtain ⟨z,hz,_⟩ := pairExists E H s p
      have iff := hf s p z hz
      obtain ⟨y,hy⟩ := ex
      obtain ⟨t,r,ht,rt,ra,m⟩ := ha z ((hu z).mpr ⟨s,(hd s).mpr hs,p,hp,hz⟩)
        ⟨y,(iff y).mpr hy⟩
      exact ⟨t,r,(iff t).mp ht,rt,ra,fun i j h => m i j ((iff i).mpr h)⟩
    intro p hp
    refine ⟨bound p hp,?_⟩
    intro dense q hq le
    obtain ⟨r,hr,j,t⟩ := dense q hq le
    obtain ⟨y,b,hy,ry,ba,_⟩ := bound r hr t
    exact ⟨r,hr,j,y,⟨hy.1.1,b,ba,ry⟩,hy⟩
  intro g hg gx gv
  apply fixed H S T l cl a b hb (rangeFormula φ) (Fin.cons x v) par e g hg
  intro i
  cases i using Fin.cases <;> simp [gx,gv]

section
variable {M G W : ZFSet.{u}} [Nonempty ↥M] [Nonempty ↥W] {N : Names.Codes}
  {P R o D F : ↥M}

theorem replacementReal (tr : transSet Vmem M) (H : modelsZF (B M))
    (Lw : laws (M := ZFSet.{u}) Vmem N)
    (hw : world N c P D F G W) (gen : isGeneric Vmem M P.val R.val G)
    (im : images (B M) C c J P R D F) (ht : truthAt C N c P R D F G)
    (φ : Rel n) : Core.satisfies (B W) (Core.replacement φ) default := by
  apply (replacementSemantics _ _).mpr
  intro a w funOn
  obtain ⟨x,hx,vx⟩ := (hw _).mp a.property
  choose v hv ev using fun i => (hw _).mp (w i).property
  obtain ⟨r,b,_,hb,bound,e,_⟩ := im φ v x hv hx
  have law := Lw.2.2.2.2.1 G
  obtain ⟨u,vu,_⟩ := law.1 b.val
  refine ⟨⟨u,(hw _).mpr ⟨b,hb,vu⟩⟩,?_⟩
  intro z
  have range (y : ↥M) (hy : HS (B M) c P D F y) (vy : val Vmem N G y.val z.val) :
      (∃ t, (B W) t a ∧ instanceRel (B W) φ w t z) ↔
      ∃ q : ↥M, q.val ∈ G ∧ forces (B M) C P R (HS (B M) c P D F)
        (fun i => i.elim y (Fin.cons x v)) (parse (rangeFormula φ)) Fin.elim0 q := by
    refine (ReplacementProof.rangeReal (B W) φ w a z).symm.trans ?_
    refine (realized Lw hw (rangeFormula φ) (fun i => i.elim y (Fin.cons x v))
      (fun i => i.elim z (Fin.cons a w)) ?_).symm.trans (ht _ _ ?_)
    · rintro (_|i)
      · exact vy
      cases i using Fin.cases with
      | zero => exact vx
      | succ i => simpa using ev i
    rintro (_|i)
    · exact hy
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => simpa using hv i
  change z.val ∈ u ↔ _
  refine (law.2 _ _ vu z.val).trans ?_
  constructor
  · rintro ⟨y,⟨q,hq,k⟩,vy⟩
    obtain ⟨ym,qm,j⟩ := graphDown tr (x := b) k
    obtain ⟨_,hy,_,h⟩ := (e _ _).mp j
    exact (range ⟨y,ym⟩ hy vy).mpr ⟨⟨q,qm⟩,hq,h⟩
  rintro ⟨t,ta,rel⟩
  obtain ⟨s,⟨q,_,k⟩,vs⟩ := (law.2 _ _ vx t.val).mp ta
  obtain ⟨sm,qm,j⟩ := graphDown tr (x := x) k
  let d : ↥M := ⟨s,sm⟩
  have hd := ((unfoldHS H c P D F x).mp hx).2.2 d ⟨q,qm⟩ j
  have test (y : ↥M) (hy : HS (B M) c P D F y) (z' : ↥W) (vy : val Vmem N G y.val z'.val) :
      instanceRel (B W) φ w t z' ↔ ∃ p : ↥M, p.val ∈ G ∧
        forces (B M) C P R (HS (B M) c P D F)
          (fun i => i.elim y (fun j => j.elim d v)) (parse φ) Fin.elim0 p := by
    refine (realized Lw hw φ (fun i => i.elim y (fun j => j.elim d v))
      (fun i => i.elim z' (fun j => j.elim t w)) ?_).symm.trans (ht _ _ ?_)
    · rintro (_|(_|i))
      · exact vy
      · exact vs
      exact ev i
    rintro (_|(_|i))
    · exact hy
    · exact hd
    exact hv i
  obtain ⟨y,hy,vy⟩ := (hw _).mp z.property
  obtain ⟨p,hp,h⟩ := (test y hy z vy).mp rel
  obtain ⟨y',l,⟨hy',h'⟩,ry,lr,_⟩ :=
    (bound d ⟨⟨q,qm⟩,j⟩ p (gen.1.1 _ hp)).1 ⟨y,hy,h⟩
  obtain ⟨z',vz',_⟩ := law.1 y'.val
  let z₁ : ↥W := ⟨z',(hw _).mpr ⟨y',hy',vz'⟩⟩
  have eq : z₁ = z := (funOn t ta).unique ((test y' hy' z₁ vz').mpr ⟨p,hp,h'⟩) rel
  have vz : val Vmem N G y'.val z.val := eq ▸ (show val Vmem N G y'.val z₁.val from vz')
  obtain ⟨p',pg,hf⟩ := (range y' hy' vz).mp ⟨t,ta,rel⟩
  exact ⟨y'.val,⟨p'.val,pg,graphUp tr ((e y' p').mpr
    ⟨⟨hy'.1,l,lr,ry⟩,hy',gen.1.1 _ pg,hf⟩)⟩,vz⟩

theorem symmetricZF (tr : transSet Vmem M) (H : modelsZF (B M))
    (Lw : laws (M := ZFSet.{u}) Vmem N) (l : laws (B M) J)
    (hw : world N c P D F G W) (tw : transSet Vmem W) (inc : M ⊆ W)
    (gen : isGeneric Vmem M P.val R.val G) (col : collect (B M) C c J P R D F)
    (im : images (B M) C c J P R D F) (ht : truthAt C N c P R D F G) : modelsZF (B W) := by
  intro σ hσ
  have cases' : fragment σ ∨ ∃ k, ∃ φ : Rel k, σ = Core.replacement φ := by
    simpa only [fragment,or_assoc] using (memZF σ).mp hσ
  rcases cases' with hf | ⟨k,φ,rfl⟩
  · exact fragmentReal tr H Lw l hw tw inc gen col ht σ hf
  exact replacementReal tr H Lw hw gen im ht φ
end

open LocalTest
open private hull collapse from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LocalTest
open private systemReal clauseReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SymmetricSets
open ExtensionProof
open private ambient ordBound from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_01
open private nameAbs rankAbs from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names

/-- Reflect a fixed test with its complete assignment. -/
private theorem reflectTest {X : Type (u+1)} [Nonempty X] (e : X → X → Prop)
    (h : modelsZF e) (wf : WellFounded e) {α : Type} [Countable α] (v : α → X) :
    ∃ K : ZFSet.{u}, transSet Vmem K ∧ Countable ↥K ∧
      ∃ _ : Nonempty ↥K, modelsZF (B K) ∧ ∃ (j : ↥K → X) (b : α → ↥K), j ∘ b = v ∧
        ∀ {β : Type} (φ : Form β) (w : β → ↥K),
          Core.truth (B K) φ w ↔ Core.truth e φ (j ∘ w) := by
  let _ := interpret e
  obtain ⟨U,ct,ne,sub⟩ := hull v
  let r : U → U → Prop := fun a b => e a.val b.val
  have ext : ∀ a b, (∀ z, r z a ↔ r z b) → a = b :=
    (extensionalitySemantics r).mp ((U.subtype.map_formula Core.extensionalityAx default).mp
      (h _ ((memZF _).mpr (.inl rfl))))
  obtain ⟨K,tr,g,mg⟩ := collapse r (InvImage.wf (fun a : U => a.val) wf) ext
  let _ := interpret (B K)
  let iso : U ≃[L] ↥K := {
    toEquiv := g
    map_fun' := fun f => nomatch f
    map_rel' := fun R w => mg (w (Fin.cast R.down.symm 0)) (w (Fin.cast R.down.symm 1)) }
  let j : ↥K → X := U.subtype ∘ g.symm
  have el {β : Type} (φ : Form β) (w : β → ↥K) :
      Core.truth (B K) φ w ↔ Core.truth e φ (j ∘ w) :=
    (StrongHomClass.realize_formula iso.symm φ (v := w)).symm.trans
      (U.subtype.map_formula φ (g.symm ∘ w)).symm
  refine ⟨K,tr,g.symm.injective.countable,ne.map g,?_,j,fun i => g ⟨v i,sub i⟩,?_,@el⟩
  · intro σ hσ
    apply (el σ default).mpr
    rw [Unique.eq_default (j ∘ (default : Empty → ↥K))]
    exact h σ hσ
  funext i
  exact congrArg Subtype.val (g.symm_apply_apply (⟨v i,sub i⟩ : U))

private theorem transfer (C : Atomic.Codes) (c : Rel 1)
    (smallTest : ∀ (K : ZFSet.{u}) [Nonempty ↥K], transSet Vmem K → modelsZF (B K) →
      Countable ↥K → ∀ P R o D F : ↥K, PreSystem (B K) P R o D F →
      Atomic.clauses (B K) C P R ∧ ∀ σ ∈ Core.ZF, ∀ p, (B K) p P →
        forces (B K) C P R (HS (B K) c P D F) default (parse σ) Fin.elim0 p)
    {X : Type (u+1)} [Nonempty X] (e : X → X → Prop) (h : modelsZF e) (wf : WellFounded e)
    (P R o D F : X) (S : PreSystem e P R o D F) (p : X) (hp : e p P) :
    Atomic.clauses e C P R ∧ ∀ σ ∈ Core.ZF,
      forces e C P R (HS e c P D F) default (parse σ) Fin.elim0 p := by
  let a := ![P,R,o,D,F,p]
  obtain ⟨K,tr,ct,ne,hk,j,b,eq,el⟩ := reflectTest e h wf a
  have sys : PreSystem (B K) (b 0) (b 1) (b 2) (b 3) (b 4) := by
    apply (systemReal (E := B K) 0 1 2 3 4 b).mp
    apply (el _ b).mpr
    rw [eq]
    exact (systemReal (E := e) 0 1 2 3 4 a).mpr S
  have pk : (B K) (b 5) (b 0) := by
    apply (el (mem 5 0) b).mpr
    rw [eq]
    exact hp
  obtain ⟨cl,force⟩ := smallTest K tr hk ct _ _ _ _ _ sys
  constructor
  · apply (clauseReal (E := e) C 0 1 a).mp
    rw [← eq]
    exact (el _ b).mp ((clauseReal _ _ _ _).mpr cl)
  intro σ hσ
  obtain ⟨code,comp⟩ := codeExists.{u+1} C c σ
  have m := (transportCode (E := B K) comp e j (el code)
    (b 0) (b 1) (b 3) (b 4) (b 5) default).mp (force σ hσ _ pk)
  have ea (i) : j (b i) = a i := congrFun eq i
  rw [Unique.eq_default (j ∘ (default : Empty → ↥K)),ea,ea,ea,ea,ea] at m
  exact m

def preForcingType : Prop :=
  ∃ (C : Atomic.Codes) (c : Rel 1) (J : Names.Codes),
    ∀ {X : Type (u+1)} [Nonempty X] (e : X → X → Prop), modelsZF e → WellFounded e →
    ∀ P R o D F, PreSystem e P R o D F → conclusion e C c J P R D F

def preActualType : Prop :=
  Specs.JointFoundations.FND02.Reduction.local_type.{u} ∧
  ∃ (C : Atomic.Codes) (c : Rel 1) (J N : Names.Codes),
    laws (M := ZFSet.{u}) Vmem N ∧
    ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M → modelsZF (B M) →
    ∀ P R o D F : ↥M, PreSystem (B M) P R o D F →
      conclusion (B M) C c J P R D F ∧
      ∀ G, isGeneric Vmem M P.val R.val G →
        ∃ W U : ZFSet.{u},
          (∀ z, z ∈ W ↔ ∃ x : ↥M, HS (B M) c P D F x ∧ val Vmem N G x.val z) ∧
          (∀ z, z ∈ U ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x z) ∧
          transSet Vmem W ∧ M ⊆ W ∧ W ⊆ U ∧
          (∀ z, isOrdSet Vmem z → (z ∈ W ↔ z ∈ M) ∧ (z ∈ U ↔ z ∈ M)) ∧
          ∃ _ : Nonempty ↥W, modelsZF (B W)


private theorem results : preForcingType.{u} ∧ preActualType.{u} := by
  obtain ⟨tests,C,N,c,Lw,act,t⟩ := SymmetricTruth.preTruth.{u}
  obtain ⟨J,_,k⟩ := names.{u+1}
  have main (M : ZFSet.{u}) [Nonempty ↥M] (tr : transSet Vmem M) (H : modelsZF (B M))
      (P R o D F : ↥M) (S : PreSystem (B M) P R o D F) :
      Atomic.clauses (B M) C P R ∧
      ∀ G, isGeneric Vmem M P.val R.val G →
        ∃ W, world N c P D F G W ∧ transSet Vmem W ∧ M ⊆ W ∧
          ∃ _ : Nonempty ↥W, modelsZF (B W) := by
    have l := ((k _).2 H).1
    have T := act _ H P R o D F S
    have pos := S.pos.1
    obtain ⟨_,_,_,sub,f⟩ := t c Core.emptySetAx
    have cl := (f M tr (fun σ h => H σ (sub h)) P R pos).1
    refine ⟨cl,?_⟩
    intro G gen
    obtain ⟨W,hw,tw,inc⟩ := preExtension tr H S T Lw l gen
    let _ : Nonempty ↥W := ⟨⟨P.val,inc P.property⟩⟩
    refine ⟨W,hw,tw,inc,⟨⟨P.val,inc P.property⟩⟩,
      symmetricZF tr H Lw l hw tw inc gen (preCollectionNames H S T l cl) (imageNames H S T l cl) ?_⟩
    intro α φ v hv
    obtain ⟨_,_,_,d,m⟩ := t c φ
    exact ((m M tr (fun σ h => H σ (d h)) P R pos).2 D F v hv).2.1 G gen
  have allGround : ∀ {X : Type (u+1)} [Nonempty X] (e : X → X → Prop), modelsZF e →
      WellFounded e → ∀ P R o D F, PreSystem e P R o D F → conclusion e C c J P R D F := by
    intro X _ e h wf P R o D F S
    have test := transfer.{u} C c (by
      intro K _ tr H ct Q A a U V sys
      obtain ⟨cl,genModel⟩ := main K tr H Q A a U V sys
      refine ⟨cl,?_⟩
      intro σ hσ p hp
      obtain ⟨_,_,_,sub,f⟩ := t c σ
      have pos := sys.pos.1
      have d := (f K tr (fun τ hτ => H τ (sub hτ)) Q A pos).2 U V default
        (fun i => nomatch i)
      apply (d.2.2 ct p hp).mpr
      intro G gen _
      obtain ⟨W,hw,_,_,ne,zf⟩ := genModel G gen
      exact ⟨W,hw,default,(fun i => nomatch i),zf σ hσ⟩) e h wf P R o D F S
    have cl := (test o S.pos.2.1).1
    have l := ((k _).2 h).1
    have T := act e h _ _ _ _ _ S
    exact ⟨cl,l,T,imageNames h S T l cl,fun σ hσ p hp => (test p hp).2 σ hσ⟩
  refine ⟨⟨C,c,J,allGround⟩,tests,C,c,J,N,Lw,?_⟩
  intro M _ tr H P R o D F S
  refine ⟨allGround _ H (InvImage.wf (fun x : ↥M => x.val) ZFSet.mem_wf) _ _ _ _ _ S,?_⟩
  intro G gen
  obtain ⟨W,hw,tw,inc,ne,zf⟩ := (main M tr H P R o D F S).2 G gen
  -- The full extension is the range of valuation on all ground names.
  let I := {x : ↥M // name Vmem N P.val x.val}
  choose f vf using fun x : I => ((Lw.2.2.2.2.1 G).1 x.val.val).exists
  let U := ZFSet.range f
  have full (z) : z ∈ U ↔ ∃ x ∈ M, name Vmem N P.val x ∧ val Vmem N G x z := by
    rw [show U = ZFSet.range f from rfl, ZFSet.mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,x.val.property,x.property,vf x⟩
    rintro ⟨x,xm,n,v⟩
    let i : I := ⟨⟨x,xm⟩,n⟩
    exact ⟨i,((Lw.2.2.2.2.1 G).1 x).unique (vf i) v⟩
  have jl := ((k Vmem).2 ambient.{u}).1
  have jm := ((k _).2 H).1
  have sub : W ⊆ U := by
    intro z hz
    obtain ⟨x,hx,vx⟩ := (hw z).mp hz
    apply (full z).mpr
    refine ⟨x.val,x.property,(Lw.1 _ _).mpr ?_,vx⟩
    exact (jl.1 _ _).mp ((nameAbs ambient tr jl jm P x).mp ((jm.1 _ _).mpr hx.1))
  have ord (z) (hz : isOrdSet Vmem z) : z ∈ U ↔ z ∈ M := by
    refine ⟨fun h => ?_,fun h => sub (inc h)⟩
    obtain ⟨x,xm,_,v⟩ := (full z).mp h
    let i : ↥M := ⟨x,xm⟩
    obtain ⟨r,hr,_⟩ := jm.2.2.2.2.2.1 i
    have rk := (rankAbs ambient tr jl jm i r).mp hr
    exact (ordBound jl G z hz x r.val (Preservation.changeVal Lw jl G z x v) rk).elim
      (tr _ r.property z) (fun eq => eq.symm ▸ r.property)
  exact ⟨W,U,hw,full,tw,inc,sub,fun z hz =>
    ⟨⟨fun h => (ord z hz).mp (sub h),fun h => inc h⟩,ord z hz⟩,ne,zf⟩

theorem preForcing : preForcingType.{u} := results.{u}.1
theorem preActual : preActualType.{u} := results.{u}.2

theorem forcing : Specs.JointFoundations.FND02.SymmetricModel.forcing_type.{u} := by
  obtain ⟨C,c,J,h⟩ := preForcing.{u}
  exact ⟨C,c,J,fun e H wf P R o D F S => h e H wf P R o D F (toPreSystem S)⟩
theorem actual : Specs.JointFoundations.FND02.SymmetricModel.actual_type.{u} := by
  obtain ⟨tests,C,c,J,N,l,h⟩ := preActual.{u}
  exact ⟨tests,C,c,J,N,l,fun M _ tr H P R o D F S => h M tr H P R o D F (toPreSystem S)⟩

open TruthProof
open private monoM from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.AtomicTruth

def preDensityType : Prop :=
  ∀ {X : Type w} [Nonempty X] (e : X → X → Prop), modelsZF e → WellFounded e →
  ∀ (C : Atomic.Codes) (c : Rel 1) (J : Names.Codes) (P R o D F : X),
    PreSystem e P R o D F → conclusion e C c J P R D F →
    ∀ {k : ℕ} (φ : Rel k) (v : Fin k → X) (x : X),
      (∀ i, HS e c P D F (v i)) → HS e c P D F x →
      ∃ a b, isOrdSet e a ∧ HS e c P D F b ∧
        (∀ y q, graphValue e b y q ↔ level e J P a y ∧ HS e c P D F y ∧ e q P ∧
          forces e C P R (HS e c P D F) (fun i => i.elim y (Fin.cons x v))
            (parse (rangeFormula φ)) Fin.elim0 q) ∧
        (∀ f, e f D → trName e c f x x → (∀ i, trName e c f (v i) (v i)) → trName e c f b b) ∧
        ∀ p₀, e p₀ P → forcesTotal e C c P R D F φ v x p₀ →
        ∀ s, subname e s x → ∀ p, e p P → stronger e R p p₀ →
          Atomic.test e C.member P R s x p →
          let T := valueTest e C c P R D F φ v s
          Atomic.denseAt e P R (fun q => ∃ y, level e J P a y ∧ T y q) p ∧
          ∃ q y r, e q P ∧ stronger e R q p ∧ T y q ∧ nameRank e J y r ∧ e r a ∧
            ∀ q' y' r', e q' P → stronger e R q' p → T y' q' → nameRank e J y' r' → ¬ e r' r

theorem preDensity : preDensityType.{w} := by
  intro X _ e H wf C c J P R o D F S h k φ v x hv hx
  obtain ⟨a,b,oa,hb,bounds,graph,fix⟩ := h.2.2.2.1 φ v x hv hx
  refine ⟨a,b,oa,hb,graph,fix,?_⟩
  intro p₀ hp₀ tot s hs p hp le mem
  have sh := ((unfoldHS H c P D F x).mp hx).2.2 s hs.choose hs.choose_spec
  let T := valueTest e C c P R D F φ v s
  have po := S.pos.1
  have trans := po.2.2.2
  have refl := po.2.2.1
  have d : Atomic.denseAt e P R (fun q => ∃ y, T y q) p := by
    intro q hq qp
    by_contra bad
    apply tot q hq (trans q p p₀ hq hp hp₀ qp le)
    intro r hr rq
    refine ⟨r,hr,refl r hr,s,sh,monoM h.1 po.2.2 hp hr (trans r q p hr hq hp rq qp) mem,?_⟩
    intro t ht tr dense
    obtain ⟨u,hu,ut,y,hy⟩ := dense t ht (refl t ht)
    exact bad ⟨u,hu,trans u t q hu ht hq ut (trans t r q ht hr hq tr rq),y,hy⟩
  have db := (bounds s hs p hp).2 d
  refine ⟨db,?_⟩
  let ranks : Set X := {r | e r a ∧ ∃ q y, e q P ∧ stronger e R q p ∧ T y q ∧ nameRank e J y r}
  have ne : ranks.Nonempty := by
    obtain ⟨q,hq,qp,y,⟨_,r,ra,ry⟩,hy⟩ := db p hp (refl p hp)
    exact ⟨r,ra,q,y,hq,qp,hy,ry⟩
  obtain ⟨r,⟨ra,q,y,hq,qp,hy,ry⟩,minr⟩ := wf.has_min ranks ne
  exact ⟨q,y,r,hq,qp,hy,ry,ra,fun t z u ht tp hz uz ur =>
    minr u ⟨oa.1 r ra u ur,t,z,ht,tp,hz,uz⟩ ur⟩

theorem density : density_type.{w} := by
  intro X _ e H wf C c J P R o D F S h k φ v x hv hx
  exact preDensity e H wf C c J P R o D F (toPreSystem S) h φ v x hv hx

end JointFoundations.FND02.SymmetricModel
