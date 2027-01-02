import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BranchBoundedStep
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_09b1

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.BranchTables.Internal
open Reflection BranchLimit PreExtender ExtenderTruth ExtenderTruth.Codes ChangeBase
universe u
variable {U : Type u} [Nonempty U] {E : U → U → Prop} {W : Clock E}
  {C : BranchLimit.Branch W} {i j : W.I} {k l e : U}

namespace Action
variable (A : Action C i k l e)

private theorem inclusion : DomainCopy.Diagram A.B.s E (fun x y => x.val = y) := by
  rw [A.rel]
  constructor
  · rintro a b x y rfl rfl
    exact Subtype.ext_iff
  · rintro a b x y rfl rfl
    exact Iff.rfl
  · exact fun _ a _ => ⟨a.val,rfl⟩
  · rintro x y rfl b hb
    exact ⟨⟨b,C.trans i _ x.property _ hb⟩,rfl⟩

private theorem ambientGraph (f : Fn A.B) : graphOn E f.val.val k :=
  A.inclusion.graph (x := A.B.cut) (f := f.val) rfl A.cut f.property

private theorem ambientRead (f : Fn A.B) (a : A.B.K) :
    graphValue E f.val.val (ground a).val (value f a).val := by
  obtain ⟨b,c,rfl,rfl,h⟩ := A.inclusion.val (f := f.val) (g := f.val.val) rfl (readVal f a)
  exact h

private theorem indexMem (a : A.B.K) : E (ground a).val k :=
  (A.inclusion.mem (a := ground a) (b := (ground a).val) rfl A.cut).mp
    (A.B.identify a).property

/-- The two layers of a Kuratowski pair put every graph entry inside the shield. -/
private theorem windowMem (t s : C.M i) (tr : transSet (C.E i) t) (cut : E k t.val)
    (sh : Shield (C.E i) t s) (f : Fn A.B) (hf : ∀ a, C.E i (value f a) t) :
    f.val.val ∈ Window E t.val s.val := by
  have hit (b y) (v : graphValue E f.val.val b y) : E y t.val := by
    have hb := ((A.ambientGraph f).1.1 b).mpr ⟨_,v⟩
    have u := (A.inclusion.mem (a := (⟨b,C.trans i _ A.B.cut.property b
      (A.cut.symm ▸ hb)⟩ : C.M i)) (b := b) rfl A.cut).mpr hb
    let a := A.B.identify.symm ⟨_,u⟩
    have eq : (ground a).val = b := congrArg (fun z => z.val.val)
      (A.B.identify.apply_symm_apply ⟨_,u⟩)
    have r := A.ambientRead f a
    rw [eq] at r
    exact ((A.ambientGraph f).1.2 b hb).unique r v ▸ (show E (value f a).val t.val from hf a)
  refine ⟨sh f.val ?_,hit⟩
  have g := f.property
  rw (occs := .pos [1]) [A.rel] at g
  have ck : C.E i A.B.cut t := show E A.B.cut.val t.val from A.cut.symm ▸ cut
  intro p hp q hq z hz
  obtain ⟨b,hb,y,h⟩ := g.2 _ hp
  have hy : C.E i y t := by
    have v : graphValue A.B.s f.val b y := by rw (occs := .pos [1]) [A.rel]; exact ⟨p,hp,h⟩
    obtain ⟨_,_,rfl,rfl,v'⟩ := A.inclusion.val (g := f.val.val) rfl v
    exact hit _ _ v'
  obtain ⟨a,ha,d,hd,o⟩ := h
  rcases (o q).mp hq with rfl | rfl
  · rcases (ha z).mp hz with rfl | rfl <;> exact tr _ ck _ hb
  · rcases (hd z).mp hz with rfl | rfl
    · exact tr _ ck _ hb
    · exact hy

end Action

theorem boundedStep : boundedStepExpected.{u} := by
  intro U _ E Z law W C i j h k l e active A
  have H : modelsZF E := fun φ p => Z φ (.inr p)
  obtain ⟨_,N,d,dom,un,im,lt,cn⟩ := active
  let L := fun (f : Fn A.B) (a : A.B.Lg) x => N f.val.val (A.seeds a).val x
  have encode {g b x} (v : N g b x) :
      ∃ (f : Fn A.B) (a : A.B.Lg), f.val.val = g ∧ (A.seeds a).val = b := by
    obtain ⟨hg,hf,hb⟩ := (dom _ _).mpr ⟨_,v⟩
    have r : graphOn A.B.s (⟨g,hg⟩ : C.M i) A.B.cut :=
      A.inclusion.rev.graph (g := (⟨g,hg⟩ : C.M i)) rfl A.cut hf
    exact ⟨⟨_,r⟩,A.seeds.symm ⟨b,hb⟩,rfl,congrArg Subtype.val (A.seeds.apply_symm_apply _)⟩
  have repr (x) (hx : x ∈ C.S j) : ∃ f a, L f a x := by
    obtain ⟨g,b,v⟩ := (im x).mp hx
    obtain ⟨f,a,rfl,rfl⟩ := encode v
    exact ⟨f,a,v⟩
  have test {f a x g b y} (v : L f a x) (u : L g b y) :
      E x y ↔ Big A.F (fun w => A.B.s (value f (w a)) (value g (w b))) :=
    (lt _ _ _ _ _ _ v u).trans ((A.binary f g a b).trans (memIff A.fragment A.F _ _))
  -- Compare all predecessors in the child stage. Transitivity excludes outside witnesses.
  have agree {f a x g b y} (v : L f a x) (u : L g b y)
      (eq : Big A.F (fun w => value f (w a) = value g (w b))) : x = y := by
    apply (extensionalitySemantics E).mp (H _ ((memZF _).mpr (by simp)))
    intro z
    by_cases hz : z ∈ C.S j
    · obtain ⟨p,c,r⟩ := repr z hz
      rw [test r v,test r u]
      exact ⟨fun m => (m.meet eq).mono fun _ s => s.2 ▸ s.1,
        fun m => (m.meet eq).mono fun _ s => s.2.symm ▸ s.1⟩
    · exact ⟨fun hz' => (hz (C.trans j x ((im x).mpr ⟨_,_,v⟩) z hz')).elim,
        fun hz' => (hz (C.trans j y ((im y).mpr ⟨_,_,u⟩) z hz')).elim⟩
  have constVal (f : Fn A.B) (x : C.M i)
      (r : ∀ b, E b k → graphValue E f.val.val b x.val) (a) : value f a = x :=
    Subtype.ext (((A.ambientGraph f).1.2 _ (A.indexMem a)).unique
      (A.ambientRead f a) (r _ (A.indexMem a)))
  constructor
  · intro t s tr cut sh x hx
    let P := Window E t.val s.val
    let R := fun p y => ∃ f a, kuratowski E f a p ∧ f ∈ P ∧ N f a y
    let Q : Set U := {y | ∃ p, R p y}
    have names : Names E P Q k l e R := by
      constructor
      · intro α p y
        change D E (fun σ => ∃ f a, kuratowski E f a (σ p) ∧
          (E f s.val ∧ ∀ b z, graphValue E f b z → E z t.val) ∧ N f a (σ y))
        repeat' first | apply pairD | apply d | apply memC | apply graphD | apply D.ex
                      | apply D.and | apply D.all | apply D.imp
      · intro p
        constructor
        · rintro ⟨f,a,hp,hf,g,b⟩
          obtain ⟨y,v⟩ := (dom f a).mp ⟨C.trans i _ s.property _ hf.1,g,b⟩
          exact ⟨y,f,a,hp,hf,v⟩
        · rintro ⟨y,f,a,hp,hf,v⟩
          exact ⟨f,a,hp,hf,((dom _ _).mpr ⟨_,v⟩).2⟩
      · rintro p y z ⟨f,a,hp,_,v⟩ ⟨g,b,hq,_,u⟩
        obtain ⟨rfl,rfl⟩ := pairUnique hp hq
        exact un _ _ _ _ v u
      · exact fun _ => Iff.rfl
      -- Truncation preserves the value on the large set witnessing membership.
      · rintro y ⟨p,r,b,_,hr,v⟩ z hz
        obtain ⟨f,a,rfl,rfl⟩ := encode v
        obtain ⟨g,c,u⟩ := repr z (C.trans j y ((im y).mpr ⟨_,_,v⟩) z hz)
        choose const hc using ExtenderTruth.constant A.fragment
        obtain ⟨m,hm,he⟩ := SeedOrdinal.truncateFn A.fragment const hc f g x
        have fit : m.val.val ∈ P := by
          apply A.windowMem t s tr cut sh
          intro b
          rcases hm b with eq | ⟨d',hd⟩
          · rw [eq]; exact hx
          · rw [A.rel] at hd
            exact tr (value f d') (hr.2 _ _ (A.ambientRead f d')) _ hd
        obtain ⟨w,hw⟩ := (dom m.val.val (A.seeds c).val).mp
          ⟨m.val.property,A.ambientGraph m,(A.seeds c).property⟩
        have eq : w = z := agree (f := m) (a := c) hw u
          (((test u (show L f a y from v)).mp hz).mono fun ω hω => he _ ⟨ω a,hω⟩)
        obtain ⟨q,hq,_⟩ := pairExists E H m.val.val (A.seeds c).val
        exact ⟨q,_,_,hq,fit,eq ▸ hw⟩
      · rintro p q y z ⟨f,a,hp,_,v⟩ ⟨g,b,hq,_,u⟩
        rw [lt _ _ _ _ _ _ v u]
        constructor
        · exact fun r => ⟨_,_,_,_,hp,hq,r⟩
        · rintro ⟨_,_,_,_,hp',hq',r⟩
          obtain ⟨rfl,rfl⟩ := pairUnique hp hp'
          obtain ⟨rfl,rfl⟩ := pairUnique hq hq'
          exact r
    intro y
    obtain ⟨f,hf,v⟩ := cn x
    obtain ⟨F,a,rfl,ha⟩ := encode v
    have V : L F a (C.j h x).val := by unfold L; rw [ha]; exact v
    constructor
    · rintro ⟨g,p,hp,hg,ev⟩
      obtain ⟨r,b,hq,_,u⟩ := (law names p y).mp ev
      obtain ⟨rfl,rfl⟩ := pairUnique hp hq
      obtain ⟨G,c,rfl,hc⟩ := encode u
      have U' : L G c y := by unfold L; rw [hc]; exact u
      exact agree V U' ((bigTrue A.F).mono fun ω _ =>
        (constVal F x hf _).trans (constVal G x hg _).symm)
    · rintro rfl
      obtain ⟨p,hp,_⟩ := pairExists E H F.val.val k
      refine ⟨_,_,hp,hf,(law names _ _).mpr ⟨_,_,hp,?_,v⟩⟩
      apply A.windowMem t s tr cut sh
      intro b
      rw [constVal F x hf b]
      exact hx
  · intro y
    obtain ⟨f,a,v⟩ := repr y.val y.property
    refine ⟨f.val,?_⟩
    intro t tr ht
    obtain ⟨g,hg,u⟩ := cn t
    obtain ⟨G,b,rfl,hb⟩ := encode u
    have V : L G b (C.j h t).val := by unfold L; rw [hb]; exact u
    apply (test v V).mpr
    apply (bigTrue A.F).mono
    intro ω _
    rw [constVal G t hg, A.rel]
    -- The second coordinate belongs to the doubleton inside the graph entry.
    obtain ⟨p,hp,r,h₁,s,h₂,o⟩ := readVal f (ω a)
    rw (occs := .pos [1]) [A.rel] at hp h₂ o
    exact tr s (tr p (tr _ ht p hp) s ((o _).mpr (.inr rfl))) _ ((h₂ _).mpr (.inr rfl))

end PC2D1.FND06.BranchTables.Internal
