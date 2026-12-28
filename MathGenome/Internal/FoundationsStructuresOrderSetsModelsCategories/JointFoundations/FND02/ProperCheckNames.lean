import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ProperCheckNames
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.SmallNames
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.ProperCheckNames
open Core Core.ClassRec Core.Names Core.ForcingSyntax
open HProof SmallNamesProof NameProof HierarchyProof
open private inductionOn useOne oneReal pairReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Names
open private memReal extSet two from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

variable {A : Type w} [Nonempty A] {E : A → A → Prop} {N : Names.Codes}
variable {k w₀ H o x y g : A}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))

private def rows (E : A → A → Prop) (o g : A) :=
  ∀ t y, graphValue E g t y →
    (∀ i, E i t → ∃ s, graphValue E g i s) ∧
    ∀ z, E z y ↔ ∃ i, E i t ∧ ∃ s, graphValue E g i s ∧ kuratowski E s o z

private def code : TupleForm 3 :=
  exist (Core.eval v0 (some 1) (some 2) ⊓
    univ (univ ((Core.eval v2 v1 v0).imp
      (ball v1 (exist (Core.eval v4 v1 v0)) ⊓
       univ ((mem v0 v1).iff (bex v2 (exist (Core.eval v5 v1 v0 ⊓
         Core.pair v0 (some (some (some (some (some (some 0))))) ) v2))))))))

private lemma codeReal (a b c : A) :
    Core.satisfies E code ![a,b,c] ↔ ∃ f, graphValue E f b c ∧ rows E a f := by
  let _ := interpret E
  simp only [Core.satisfies,code,Core.ball,Core.bex,existClause,univClause,
    Formula.realize_inf,Formula.realize_imp,Formula.realize_iff,realEval,memReal,
    pairReal,Option.elim,rows]
  rfl

private lemma uniqueRows (h : modelsZF E) (l : laws E N) (r : rows E o g) (x : A) :
    ∀ y, graphValue E g x y → check E N o x y := by
  refine inductionOn h (fun t => ∀ y, graphValue E g t y → check E N o t y)
    (univ ((Core.eval (some (some (0 : Fin 2))) v1 v0).imp
      (useOne N.checkF (some (some 1)) v1 v0))) ![g,o] ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [point,Core.satisfies,univClause,Formula.realize_imp,realEval,oneReal,Option.elim]
    rfl
  intro t ih y hy
  obtain ⟨c,hc,_⟩ := (l.2.2.1 o).1 t
  suffices y = c by rwa [this]
  apply extSet h
  intro z
  rw [(r t y hy).2 z, (l.2.2.1 o).2 t c hc z]
  constructor
  · rintro ⟨i,hi,s,hs,p⟩
    exact ⟨i,hi,s,ih i (.inl hi) s hs,p⟩
  · rintro ⟨i,hi,s,hs,p⟩
    obtain ⟨u,hu⟩ := (r t y hy).1 i hi
    have e := ((l.2.2.1 o).1 i).unique hs (ih i (.inl hi) u hu)
    exact ⟨i,hi,u,hu,e ▸ p⟩

variable (d : Data E k w₀) (Lh : ∀ a, E a H ↔ good E k a)
include d Lh

private lemma checkIn (l : laws E N) (ho : E o H) (x : A) :
    E x H → ∀ y, check E N o x y → E y H := by
  refine inductionOn d.z (fun t => E t H → ∀ y, check E N o t y → E y H)
    ((mem v0 (some (0 : Fin 2))).imp (univ ((useOne N.checkF (some (some 1)) v1 v0).imp
      (mem v0 (some (some 0)))))) ![H,o] ?_ ?_ x
  · intro t
    let _ := interpret E
    simp only [point,Core.satisfies,univClause,Formula.realize_imp,memReal,oneReal,Option.elim]
    rfl
  intro t ih ht y hy
  obtain ⟨f,⟨hf,v⟩,_⟩ := exactGraph E d.z N.checkF (fun _ => o) t
    (fun i _ => (l.2.2.1 o).1 i)
  obtain ⟨b,hb,_⟩ := existsRange E d.z f
  obtain ⟨a,ha⟩ := two d.z o o
  obtain ⟨u,hu,su⟩ := productSmall d (rangeSmall d hf (sm d Lh ht) hb) (pairSmall d ha)
  have row := (l.2.2.1 o).2 t y hy
  refine close d Lh (sub d ?_ su) ?_
  · intro z hz
    obtain ⟨i,hi,s,hs,p⟩ := (row z).mp hz
    exact (hu z).mpr ⟨s,(hb s).mpr ⟨i,(v i s).mpr ⟨hi,hs⟩⟩,o,(ha o).mpr (.inl rfl),p⟩
  · intro z hz
    obtain ⟨i,hi,s,hs,p⟩ := (row z).mp hz
    exact kp d Lh (ih i (.inl hi) (tr d Lh _ ht _ hi) s hs) ho p

/-- Every coordinate of an entry of g belongs to H. This lets us move
the row equations in both directions, including the totality clause. -/
private lemma rowsIff (a f : Elem E H) :
    rows (inner E H) a f ↔ rows E a.val f.val := by
  have T := tr d Lh
  constructor
  · intro r t y v
    obtain ⟨ht,hy⟩ := values d Lh f.property v
    obtain ⟨tot,row⟩ := r ⟨t,ht⟩ ⟨y,hy⟩ ((valueIff d Lh f _ _).mpr v)
    constructor
    · intro i hi
      obtain ⟨s,hs⟩ := tot ⟨i,T _ ht _ hi⟩ hi
      exact ⟨s.val,(valueIff d Lh _ _ _).mp hs⟩
    intro z
    constructor
    · intro hz
      obtain ⟨i,hi,s,hs,p⟩ := (row ⟨z,T _ hy _ hz⟩).mp hz
      exact ⟨i.val,hi,s.val,(valueIff d Lh _ _ _).mp hs,(pairIff d Lh _ _ _).mp p⟩
    · rintro ⟨i,hi,s,hs,p⟩
      have sh := (values d Lh f.property hs).2
      exact (row ⟨z,kp d Lh sh a.property p⟩).mpr
        ⟨⟨i,T _ ht _ hi⟩,hi,⟨s,sh⟩,(valueIff d Lh _ _ _).mpr hs,(pairIff d Lh _ _ _).mpr p⟩
  · intro r t y v
    obtain ⟨tot,row⟩ := r t.val y.val ((valueIff d Lh f t y).mp v)
    constructor
    · intro i hi
      obtain ⟨s,hs⟩ := tot i.val hi
      exact ⟨⟨s,(values d Lh f.property hs).2⟩,(valueIff d Lh _ _ _).mpr hs⟩
    intro z
    constructor
    · intro hz
      obtain ⟨i,hi,s,hs,p⟩ := (row z.val).mp hz
      obtain ⟨ih,sh⟩ := values d Lh f.property hs
      exact ⟨⟨i,ih⟩,hi,⟨s,sh⟩,(valueIff d Lh _ _ _).mpr hs,(pairIff d Lh _ _ _).mpr p⟩
    · rintro ⟨i,hi,s,hs,p⟩
      exact (row z.val).mpr ⟨i.val,hi,s.val,(valueIff d Lh _ _ _).mp hs,
        (pairIff d Lh _ _ _).mp p⟩

/-- Use TC({x}) as the domain so that every predecessor is covered. -/
private lemma witness (l : laws E N) (ho : E o H) (hx : E x H) (hy : check E N o x y) :
    ∃ f, E f H ∧ graphValue E f x y ∧ rows E o f := by
  obtain ⟨a,W,ha,cw,tw,xw,_⟩ := singletonClosure E d.z x
  have ah := pairIn d Lh hx hx
    (show twoSet E x x a from fun j => (ha j).trans or_self_iff.symm)
  have sw := (goodIff d cw).mp ((Lh _).mp ah)
  have wh := (Lh W).mpr (covered d tw (fun _ h => h) sw)
  obtain ⟨f,⟨hf,v⟩,_⟩ := exactGraph E d.z N.checkF (fun _ => o) W
    (fun i _ => (l.2.2.1 o).1 i)
  refine ⟨f,close d Lh (graphSmall d hf sw) ?_,(v x y).mpr ⟨xw,hy⟩,?_⟩
  · intro z hz
    obtain ⟨i,hi,s,p⟩ := hf.2 z hz
    have ih := tr d Lh _ wh _ hi
    exact kp d Lh ih (checkIn d Lh l ho i ih s ((v i s).mp ⟨z,hz,p⟩).2) p
  intro t u h
  obtain ⟨ht,hu⟩ := (v t u).mp h
  constructor
  · intro i hi
    exact (hf.1.1 i).mp (tw _ ht _ hi)
  intro z
  rw [(l.2.2.1 o).2 t u hu z]
  constructor
  · rintro ⟨i,hi,s,hs,p⟩
    exact ⟨i,hi,s,(v i s).mpr ⟨tw _ ht _ hi,hs⟩,p⟩
  · rintro ⟨i,hi,s,hs,p⟩
    exact ⟨i,hi,s,((v i s).mp hs).2,p⟩

omit d Lh in
theorem checkCode : Specs.JointFoundations.FND02.ProperCheckNames.checkCode_type.{w} := by
  refine ⟨code,?_⟩
  intro A _ E z ac N l k H reg lev _ o x
  obtain ⟨w₀,D⟩ := dataOfReg z ac reg
  obtain ⟨Y,hY⟩ := level D
  have e : H = Y := (levelReal D hY ![k,H] 0 1 rfl).mp lev
  subst Y
  constructor
  · obtain ⟨c,hc,u⟩ := (l.2.2.1 o.val).1 x.val
    exact ⟨c,⟨hc,checkIn D hY l o.property x.val x.property c hc⟩,fun s hs => u s hs.1⟩
  intro c
  rw [codeReal]
  constructor
  · rintro ⟨f,v,r⟩
    exact uniqueRows z l ((rowsIff D hY o f).mp r) x.val c.val ((valueIff D hY f x c).mp v)
  · intro hc
    obtain ⟨f,hf,v,r⟩ := witness D hY l o.property x.property hc
    exact ⟨⟨f,hf⟩,(valueIff D hY _ x c).mpr v,(rowsIff D hY o _).mpr r⟩

end JointFoundations.FND02.ProperCheckNames
