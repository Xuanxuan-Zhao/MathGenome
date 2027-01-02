import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ThinAbsoluteness
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Bernstein
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankSearch

import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_13
namespace PC2D1.FND06.ThinAbsoluteness
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute
open Bernstein ThinGraph RankSearch.Internal D01_13 FND05 SequenceTrees
universe u

private theorem finiteDigit (f : Cantor → Bool) (hf : Continuous f) :
    ∃ n : ℕ, ∃ t : (Fin n → Bool) → Bool, ∀ x : Cantor, t (fun j => x j.val) = f x := by
  classical
  have localConst (x : Cantor) : ∃ n, ∀ y ∈ PiNat.cylinder x n, f y = f x := by
    have op := (isOpen_discrete ({f x} : Set Bool)).preimage hf
    obtain ⟨_,⟨z,n,rfl⟩,hx,h⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open
        (show x ∈ f ⁻¹' {f x} from rfl) op
    rw [← PiNat.mem_cylinder_iff_eq.mp hx] at h
    exact ⟨n,fun _ hy => h hy⟩
  choose n hn using localConst
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => PiNat.cylinder x (n x))
    (fun x => PiNat.isOpen_cylinder _ _ _) (fun x _ => Set.mem_iUnion.mpr
      ⟨x,PiNat.self_mem_cylinder _ _⟩)
  let N := s.sup n
  refine ⟨N,fun b => f (fun i => if h : i < N then b ⟨i,h⟩ else false),?_⟩
  intro x
  obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  refine Eq.trans (hn z _ (PiNat.mem_cylinder_iff.mpr ?_)) (hn z x hx).symm
  intro i hi
  have h : i < N := hi.trans_le (Finset.le_sup hz)
  simpa only [dite_eq_left h] using (PiNat.mem_cylinder_iff.mp hx i hi)

theorem tables_conditional : Expected.tables := by
  intro A
  constructor
  · rintro ⟨f,hf,inj,mem⟩
    choose n t ht using fun i => finiteDigit (fun x => f x i) ((continuous_apply i).comp hf)
    let T : Tables := fun i => ⟨n i,t i⟩
    have e : read T = f := funext fun x => funext fun i => ht i x
    refine ⟨T,?_,?_⟩ <;> rw [e]
    · exact fun _ _ h => inj (funext h)
    · exact mem
  · rintro ⟨t,inj,mem⟩
    refine ⟨read t,continuous_pi fun i => ?_,fun x y h => inj x y (congrFun h),mem⟩
    exact (continuous_of_discreteTopology (f := (t i).2)).comp
      (continuous_pi fun j => continuous_apply j.val)

private theorem liftInjection {M : Type u} {E : M → M → Prop} {S : Set M}
    (d : Down E S) {a b : S} (h : injectsInto (sub E S) a b) :
    injectsInto E a.val b.val := by
  obtain ⟨f,g,r,j⟩ := h
  refine ⟨f.val,(graphIff d f a).mp g,?_,?_⟩
  · intro x y v
    obtain ⟨hx,hy⟩ := valueMem d (f := f) v
    exact r ⟨x,hx⟩ ⟨y,hy⟩ ((valueIff d _ _ _).mpr v)
  · intro x y z v w
    obtain ⟨hx,hz⟩ := valueMem d (f := f) v
    have hy := (valueMem d (f := f) w).1
    exact congrArg Subtype.val (j ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩
      ((valueIff d _ _ _).mpr v) ((valueIff d _ _ _).mpr w))

theorem preserveSize_conditional : Expected.preserveSize.{u} := by
  intro M _ E H S s o l G i e big small
  let _ : Nonempty S := ⟨o⟩
  have Z : modelsZF E := fun σ h => H σ (Set.mem_insert_of_mem _ h)
  have I : SetTheory.models (sub E S) Core.ZFC := s.2.2
  have W : modelsZF (sub E S) := fun σ h => I σ (Set.mem_insert_of_mem _ h)
  obtain ⟨k,⟨c,_⟩,_⟩ := cardinalExists _ W (I _ (Set.mem_insert _ _)) G
  obtain ⟨a,b⟩ := sizeInjections W c.2.1
  have large := (successorBounds _ W o l i).2.1 k c.1
    (fun h => big (injectionTrans W a h))
  have sublk : setIncl (sub E S) l k := by
    rcases large with h|h
    · exact c.1.1 l h
    · exact h ▸ fun _ h => h
  have emb := injectionTrans W (inclusionInjection W sublk) b
  exact (successorBounds E Z _ _ e).1 (injectionTrans Z (liftInjection s.2.1 emb) small)

section Transfer
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {S : Set M}

omit [Nonempty M] in
theorem selectedInterpretation {o t p r C k G} (sel : Selects E o t p r C k G) :
    Interprets E o p k G := by
  refine ⟨?_,?_⟩
  · intro b h
    obtain ⟨x,_,z,hz⟩ := sel.2.1.2 b h
    exact ⟨x,z,hz⟩
  intro x z
  constructor
  · intro v
    obtain ⟨hx,d,f,g,a,hd,hf,hg,ha,w⟩ := sel.2.2.1 x z v
    exact ⟨hx,d,f,g,a,hd,hf,hg,ha,w,
      (sel.2.2.2 x d f g a z hx hd hf hg ha w).1.mp v⟩
  · rintro ⟨hx,d,f,g,a,hd,hf,hg,ha,w,h⟩
    exact (sel.2.2.2 x d f g a z hx hd hf hg ha w).1.mpr h

omit [Nonempty M] in
private theorem binaryUp (D : Down E S) {o d : S} (h : Binary (sub E S) o d) :
    Binary E o.val d.val := by
  intro z hz
  obtain ⟨i,j,hi,hj,hij⟩ := h ⟨z,D _ _ hz d.property⟩ hz
  exact ⟨i.val,j.val,hi,hj,pairUp D hij⟩

theorem oldPoints (Z : modelsZF E) (D : Down E S) {o k G : S} {p H}
    (old : Interprets (sub E S) o p k G) (new : Interprets E o.val p k.val H)
    (up : ∀ x d f g a : S, setIncl (sub E S) x o → Binary (sub E S) o d →
      Binary (sub E S) o f → Binary (sub E S) o g → Binary (sub E S) o a →
      Matrix (sub E S) o p k x d f g a → Matrix E o.val p k.val x.val d.val f.val g.val a.val) :
    setIncl E G.val H := by
  intro b hb
  let B : S := ⟨b,D _ _ hb G.property⟩
  obtain ⟨x,z,v⟩ := old.1 B hb
  obtain ⟨hx,d,f,g,a,hd,hf,hg,ha,⟨u,w,hu,hw,hz⟩,h⟩ :=
    (old.2 x z).mp ⟨B,hb,v⟩
  obtain ⟨b',hb',v'⟩ := (new.2 x.val z.val).mpr
    ⟨(inclIff D x o).mp hx,d.val,f.val,g.val,a.val,binaryUp D hd,binaryUp D hf,
      binaryUp D hg,binaryUp D ha,⟨u.val,w.val,pairUp D hu,pairUp D hw,pairUp D hz⟩,
      up x d f g a hx hd hf hg ha h⟩
  have eq : b = b' := (pairEquality E Z _ _ _ _ _ _ (pairUp D v) v').mpr ⟨rfl,rfl⟩
  exact eq.symm ▸ hb'

theorem noNewCantor (relative : D01_13.Expected.relativeTests.{u})
    (normal : Expected.normalForm.{u}) (A : SetTheory.models E Core.ZFC)
    (wf : WellFounded E) (s : SetTheory.transitiveModel E S Core.ZFC)
    {o l k G : S} (ho : leastInductive (sub E S) o)
    (e : isSuccessorCardinal E o.val l.val)
    (hk : setIncl (sub E S) k o) {p H}
    (old : Interprets (sub E S) o p k G) (new : Interprets E o.val p k.val H)
    (thin : ThinProduct (sub E S) o G) : ThinProduct E o.val H := by
  let _ : Nonempty S := ⟨o⟩
  have Z : modelsZF E := fun σ h => A σ (Set.mem_insert_of_mem _ h)
  have I : SetTheory.models (sub E S) Core.ZFC := s.2.2
  have W : modelsZF (sub E S) := fun σ h => I σ (Set.mem_insert_of_mem _ h)
  have D : Down E S := s.2.1
  have count (a) (ord : isOrdSet E a) (h : CountableIn E o.val a) : a ∈ S := by
    obtain ⟨f,⟨g,r⟩,j⟩ := h
    exact D _ _ (((successorBounds E Z _ _ e).2.2 a).mpr ⟨ord,f,g,r,j⟩) l.property
  obtain ⟨ν,n,n',bridge⟩ := relative E A wf S s o ho count
  obtain ⟨d,hd,code⟩ := normal p {i | E (ν i).val k.val}
  obtain ⟨X,g,r,j⟩ := inclusionInjection W (show setIncl (sub E S) o o from fun _ h => h)
  obtain ⟨_,_,_,compare⟩ := bridge k d hd
  have hX : Maps (sub E S) X o o := ⟨g,r⟩
  have hx : Maps E X.val o.val o.val := by
    refine ⟨(graphIff D _ _).mp g,?_⟩
    intro x y v
    obtain ⟨xx,yy⟩ := valueMem D (f := X) v
    exact r ⟨x,xx⟩ ⟨y,yy⟩ ((valueIff D _ _ _).mpr v)
  have wi : WellFounded (sub E S) := InvImage.wf Subtype.val wf
  have wo := omegaUp Z D ho (fun n hn => ((omegaOrder _ W o ho).2 n hn).2.2.1)
  have a := code _ I wi o ho ν n k hk (fun _ => Iff.rfl) G old X hX
  have b := code E A wf o.val wo _ n' k.val ((inclIff D _ _).mp hk)
    (fun _ => Iff.rfl) H new X.val hx
  exact not_iff_not.mp ((a.trans (compare X hX).2.2).trans b.symm) |>.mp thin

open Bernstein.Trees
open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
section Definitions
variable (E : M → M → Prop) {α : Type}
local macro "deriveFormula" : tactic => `(tactic|
  (repeat' first
    | with_reducible apply Reflection.D.and
    | with_reducible apply Reflection.D.ex
    | with_reducible apply Reflection.D.all
    | with_reducible apply Reflection.D.neg
    | with_reducible apply Reflection.D.imp
    | with_reducible apply Reflection.D.mem
    | with_reducible apply eqD
    | with_reducible apply graphOnD
    | with_reducible apply Reflection.graphD
    | with_reducible apply pairD
    | with_reducible apply inclD
    | dsimp only [Function.comp_apply]))

set_option maxHeartbeats 1000000 in
private theorem hfDef (o x : α) : Reflection.D E (fun s => HF E (s o) (s x)) := by
  unfold HF injectsInto
  deriveFormula

private theorem holdsDef (o k x d f g a y : α) (v : ℕ → α) (p : Bernstein.Test) :
    Reflection.D E (fun s => Test.holds E (s o)
      (Test.oracles E (s k) (s x) (s d) (s f) (s g) (s a) (s y)) (s ∘ v) p) := by
  induction p generalizing α with
  | eq i j => exact eqD E (v i) (v j)
  | mem i j => exact Reflection.D.mem E (v i) (v j)
  | bit b i j =>
    simp only [Test.holds]
    refine (Reflection.D.mem E (v i) o).and ((Reflection.D.mem E (v j) o).and ?_)
    fin_cases b
    · exact Reflection.D.mem E (v i) k
    · exact Reflection.D.mem E (v i) x
    · exact Reflection.graphD E d (v i) (v j)
    · exact Reflection.graphD E f (v i) (v j)
    · exact Reflection.graphD E g (v i) (v j)
    · exact Reflection.graphD E a (v i) (v j)
    · exact Reflection.D.mem E (v i) y
  | neg p ih =>
    simp only [Test.holds]
    exact (ih o k x d f g a y v).neg
  | conj p q ih jh =>
    simp only [Test.holds]
    exact (ih o k x d f g a y v).and (jh o k x d f g a y v)
  | ex p ih =>
    simp only [Test.holds]
    apply Reflection.D.ex
    refine (hfDef E (some o) none).and ?_
    apply (ih (some o) (some k) (some x) (some d) (some f) (some g) (some a) (some y)
      (fun i => Nat.casesOn i none (some ∘ v))).cong
    intro s
    have h : s ∘ (fun i => Nat.casesOn i none (some ∘ v)) =
        (fun i => Nat.casesOn i (s none) ((s ∘ some) ∘ v)) := by
      funext i
      cases i <;> rfl
    rw [h]
    rfl

private theorem matrixDef (o k x d f g a : α) (p : Bernstein.Test) :
    Reflection.D E (fun s => Matrix E (s o) p (s k) (s x) (s d) (s f) (s g) (s a)) := by
  unfold Matrix
  apply Reflection.D.all
  exact (inclD E none (some o)).imp (holdsDef E (some o) (some k) (some x) (some d)
    (some f) (some g) (some a) none (fun _ => some o) p)

private theorem binDef (o d : α) : Reflection.D E (fun s => Binary E (s o) (s d)) := by
  unfold Binary
  deriveFormula

private def EntryAt (o k : M) (p : Bernstein.Test) (x z : M) :=
  setIncl E x o ∧ ∃ d f g a, Binary E o d ∧ Binary E o f ∧ Binary E o g ∧
    Binary E o a ∧ Pack E d f g a z ∧ Matrix E o p k x d f g a

set_option maxHeartbeats 1000000 in
private theorem entryDef (o k b : α) (p : Bernstein.Test) :
    Reflection.D E (fun s => ∃ x z, kuratowski E x z (s b) ∧ EntryAt E (s o) (s k) p x z) := by
  unfold EntryAt Pack
  deriveFormula
  all_goals first | apply binDef | apply matrixDef
end Definitions

/-- Bound the certificate codes by products of power sets and separate
using the actual test syntax, including its HF quantifiers. -/
theorem interpretationExists (Z : modelsZF E) (o k : M) (p : Bernstein.Test) :
    ∃ H, Interprets E o p k H := by
  obtain ⟨R,hR⟩ := power Z o
  obtain ⟨O,hO,_⟩ := existsProduct E Z o o
  obtain ⟨B,hB⟩ := power Z O
  obtain ⟨U,hU,_⟩ := existsProduct E Z B B
  obtain ⟨V,hV,_⟩ := existsProduct E Z U U
  obtain ⟨A,hA,_⟩ := existsProduct E Z R V
  have bound {d} (hd : Binary E o d) : E d B := by
    refine (hB d).mpr ?_
    intro z hz
    obtain ⟨i,j,hi,hj,h⟩ := hd z hz
    exact (hO z).mpr ⟨i,hi,j,hj,h⟩
  let Q := fun b => ∃ x z, kuratowski E x z b ∧ EntryAt E o k p x z
  have defQ : Reflection.D E (fun s : Unit → M => Q (s ())) :=
    (entryDef E (0 : Fin 3) 1 2 p).sub ![.inr o,.inr k,.inl ()]
  obtain ⟨H,hH⟩ := separate Z A Q defQ
  refine ⟨H,?_,?_⟩
  · intro b hb
    obtain ⟨_,x,z,h,_⟩ := (hH b).mp hb
    exact ⟨x,z,h⟩
  intro x z
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨_,x',z',h',w⟩ := (hH b).mp hb
    obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ h h').mp rfl
    exact w
  · intro w
    obtain ⟨b,hb,_⟩ := pairExists E Z x z
    refine ⟨b,(hH b).mpr ⟨?_,x,z,hb,w⟩,hb⟩
    obtain ⟨hx,d,f,g,a,hd,hf,hg,ha,⟨u,v,hu,hv,hz⟩,_⟩ := w
    exact (hA b).mpr ⟨x,(hR x).mpr hx,z,(hV z).mpr
      ⟨u,(hU u).mpr ⟨d,bound hd,f,bound hf,hu⟩,
       v,(hU v).mpr ⟨g,bound hg,a,bound ha,hv⟩,hz⟩,hb⟩

end Transfer

/-- Remaining reductions needed for transfer are the tree representation
of the arithmetic test and the relative normal form for Cantor copies. -/
theorem transferOfNormalForms (relative : D01_13.Expected.relativeTests.{u})
    (normal : Expected.normalForm.{u})
    (up : ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
      WellFounded E → ∀ S : Set M, SetTheory.transitiveModel E S Core.ZFC →
      ∀ o : S, leastInductive (sub E S) o → ∀ p (k : S), setIncl (sub E S) k o →
      ∀ x d f g a : S, setIncl (sub E S) x o → Binary (sub E S) o d →
      Binary (sub E S) o f → Binary (sub E S) o g → Binary (sub E S) o a →
      Matrix (sub E S) o p k x d f g a → Matrix E o.val p k.val x.val d.val f.val g.val a.val) :
    Expected.transfer.{u} := by
  intro M _ E A wf S s o l ho i e t p r C k G sel big thin
  have Z : modelsZF E := fun σ h => A σ (Set.mem_insert_of_mem _ h)
  have large := preserveSize_conditional E A S s o l G i e big
  obtain ⟨H,new⟩ := interpretationExists Z o.val k.val p
  have old := selectedInterpretation sel
  have keep := oldPoints Z s.2.1 old new (up E A wf S s o ho p k sel.1)
  exact ⟨large,H,new,keep,fun h => large (injectionTrans Z (inclusionInjection Z keep) h),
    noNewCantor relative normal A wf s ho e sel.1 old new thin⟩

section Arithmetic
open private naturalFacts from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {S : Set M} [Nonempty S]
  (Z : modelsZF E) (W : modelsZF (sub E S)) (D : Down E S)

include Z in
private theorem natFinite (wf : WellFounded E) {o : M} (ho : leastInductive E o) :
    ∀ n, E n o → Set.Finite {i | E i n} := by
  intro n
  induction n using wf.induction with
  | h n ih =>
    intro hn
    rcases (naturalFacts Z ho n hn).2.2 with z|⟨m,hm,s⟩
    · exact Set.finite_empty.subset fun i hi => (z i hi).elim
    · refine ((ih m ((s m).mpr (.inr rfl)) hm).insert m).subset ?_
      exact fun i hi => ((s i).mp hi).symm

include Z W D in
private theorem finiteClosed {o : S} (ho : leastInductive (sub E S) o)
    {x : M} (f : Set.Finite {i | E i x}) (h : ∀ i, E i x → i ∈ S) : x ∈ S := by
  have build (A : Set M) (fin : A.Finite) : A ⊆ S → ∃ b : S, ∀ i, E i b.val ↔ i ∈ A := by
    induction A,fin using Set.Finite.induction_on with
    | empty =>
      obtain ⟨z,_,hz⟩ := ho.1.1
      exact fun _ => ⟨z,fun i => iff_of_false (voidUp D hz i) id⟩
    | @insert a A _ _ ih =>
      intro subA
      obtain ⟨b,hb⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) subA)
      let j : S := ⟨a,subA (Set.mem_insert _ _)⟩
      obtain ⟨c,hc⟩ := Bernstein.Trees.adjoin (W _ (by simp [memZF]))
        (W _ (by simp [memZF])) b j
      refine ⟨c,fun i => ?_⟩
      rw [Set.mem_insert_iff,← hb]
      constructor
      · intro hi
        exact (((hc ⟨i,D _ _ hi c.property⟩).mp hi).imp id (congrArg Subtype.val)).symm
      · rintro (rfl|h)
        · exact (hc j).mpr (.inr rfl)
        · exact (hc ⟨i,D _ _ h b.property⟩).mpr (.inl h)
  obtain ⟨b,hb⟩ := build _ f (fun {i} hi => h i hi)
  have e := (extensionalitySemantics E).mp (Z _ (by simp [memZF])) b.val x hb
  exact e ▸ b.property

include Z W D in
private theorem lowerSmall {o : S} (ho : leastInductive (sub E S) o)
    (wf : WellFounded E) {d n : M} (tr : ∀ x, E x d → setIncl E x d)
    (hn : E n o.val) (h : injectsInto E d n) :
    ∃ (b m : S), b.val = d ∧ m.val = n ∧ injectsInto (sub E S) b m := by
  classical
  have wo := omegaUp Z D ho (fun i hi => ((omegaOrder _ W o ho).2 i hi).2.2.1)
  have fn := natFinite Z wf wo n hn
  obtain ⟨f,g,r,j⟩ := h
  choose y hy using fun x hx => (g.1.1 x).mp hx
  let Y : M → M := fun x => if hx : E x d then y x hx else n
  have v (x) (hx : E x d) : graphValue E f x (Y x) := by
    simpa only [Y,dite_eq_left hx] using hy x hx
  have fd : Set.Finite {x | E x d} :=
    Set.Finite.of_injOn (f := Y) (fun x hx => r x _ (v x hx))
      (fun x hx z hz e => j x z _ (v x hx) (e.symm ▸ v z hz)) fn
  have inside : ∀ x, E x d → x ∈ S := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      intro hx
      exact finiteClosed Z W D ho (fd.subset (fun {i} hi => tr x hx i hi))
        (fun i hi => ih i hi (tr x hx i hi))
  let b : S := ⟨d,finiteClosed Z W D ho fd inside⟩
  let m : S := ⟨n,D _ _ hn o.property⟩
  choose P hP using fun x => (pairExists E Z x (Y x)).exists
  have data (z) (hz : E z f) : ∃ x, E x d ∧ z = P x ∧ z ∈ S := by
    obtain ⟨x,hx,t,ht⟩ := g.2 z hz
    have gt : graphValue E f x t := ⟨z,hz,ht⟩
    obtain ⟨q,hq,_⟩ := pairExists _ W (⟨x,inside x hx⟩ : S)
      ⟨t,D _ _ (r x t gt) m.property⟩
    exact ⟨x,hx,(pairEquality E Z _ _ _ _ _ _ ht (hP x)).mpr
      ⟨rfl,(g.1.2 x hx).unique gt (v x hx)⟩,
      ((pairExists E Z x t).unique (pairUp D hq) ht) ▸ q.property⟩
  have ff : Set.Finite {z | E z f} := by
    apply (fd.image P).subset
    intro z hz
    obtain ⟨x,hx,e,_⟩ := data z hz
    exact ⟨x,hx,e.symm⟩
  let F : S := ⟨f,finiteClosed Z W D ho ff (fun z hz => by
    obtain ⟨_,_,_,h⟩ := data z hz
    exact h)⟩
  refine ⟨b,m,rfl,rfl,F,(graphIff D F b).mpr g,?_,?_⟩
  · exact fun x z h => r _ _ ((valueIff D F x z).mp h)
  · exact fun x y z h k => Subtype.ext (j _ _ _ ((valueIff D F x z).mp h)
      ((valueIff D F y z).mp k))

include Z W D in
theorem hfAgreement {o : S} (ho : leastInductive (sub E S) o) (wf : WellFounded E) :
    (∀ x : S, HF (sub E S) o x → HF E o.val x.val) ∧
    ∀ x, HF E o.val x → ∃ i : S, i.val = x ∧ HF (sub E S) o i := by
  constructor
  · rintro x ⟨b,m,hx,tr,hm,h⟩
    exact ⟨b.val,m.val,hx,(transIff D b).mp tr,hm,liftInjection D h⟩
  · rintro x ⟨d,n,hx,tr,hn,h⟩
    obtain ⟨b,m,rfl,rfl,hb⟩ := lowerSmall Z W D ho wf tr hn h
    exact ⟨⟨x,D _ _ hx b.property⟩,rfl,b,m,hx,(transIff D b).mpr tr,hn,hb⟩

include Z W D in
theorem testAgreement {o : S} (ho : leastInductive (sub E S) o) (wf : WellFounded E)
    {V : Fin 7 → S → S → Prop} {U : Fin 7 → M → M → Prop}
    (bits : ∀ b (i j : S), V b i j ↔ U b i.val j.val)
    (s : ℕ → S) (p : Bernstein.Test) :
    Test.holds (sub E S) o V s p ↔ Test.holds E o.val U (Subtype.val ∘ s) p := by
  induction p generalizing s with
  | eq i j => exact Subtype.val_inj.symm
  | mem i j => exact Iff.rfl
  | bit b i j => exact and_congr Iff.rfl (and_congr Iff.rfl (bits b (s i) (s j)))
  | neg p ih => exact not_congr (ih s)
  | conj p q ih jh => exact and_congr (ih s) (jh s)
  | ex p ih =>
    have hf := hfAgreement Z W D ho wf
    have step (x : S) := ih (Test.push s x)
    have push (x : S) : Subtype.val ∘ Test.push s x = Test.push (Subtype.val ∘ s) x.val := by
      funext n
      cases n <;> rfl
    simp only [push] at step
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x.val,hf.1 x hx,(step x).mp h⟩
    · rintro ⟨x,hx,h⟩
      obtain ⟨i,rfl,hi⟩ := hf.2 x hx
      exact ⟨i,hi,(step i).mpr h⟩

include Z W D in
theorem matrixDown {o : S} (ho : leastInductive (sub E S) o) (wf : WellFounded E)
    (p : Bernstein.Test) (k x d f g a : S)
    (h : Matrix E o.val p k.val x.val d.val f.val g.val a.val) :
    Matrix (sub E S) o p k x d f g a := by
  intro y hy
  have bits : ∀ b (i j : S), Test.oracles (sub E S) k x d f g a y b i j ↔
      Test.oracles E k.val x.val d.val f.val g.val a.val y.val b i.val j.val := by
    intro b i j
    fin_cases b
    · rfl
    · rfl
    · exact valueIff D d i j
    · exact valueIff D f i j
    · exact valueIff D g i j
    · exact valueIff D a i j
    · rfl
  exact (testAgreement Z W D ho wf bits (fun _ => o) p).mpr
    (h y.val ((inclIff D y o).mp hy))
end Arithmetic

namespace Coding

def index : Digit → ℕ
  | .inl n => Nat.pair 0 n
  | .inr (a,i,j) => Nat.pair (a.val + 1) (Nat.pair i j)

theorem indexInj : Function.Injective index := by
  rintro (n|⟨a,i,j⟩) (m|⟨b,k,l⟩) h <;> simp only [index,Nat.pair_eq_pair] at h
  · exact congrArg Sum.inl h.2
  · exact (Nat.succ_ne_zero _ h.1.symm).elim
  · exact (Nat.succ_ne_zero _ h.1).elim
  · obtain ⟨e,rfl,rfl⟩ := h
    rw [show a = b from Fin.ext (Nat.succ.inj e)]

/-- Record an input prefix by adjoining one binary digit at a time. -/
def word : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0,_ => 0
  | n+1,b => Nat.pair (b 0).toNat (word n (fun i => b i.succ))

theorem wordInj (n : ℕ) : Function.Injective (word n) := by
  induction n with
  | zero => exact fun _ _ _ => funext fun i => Fin.elim0 i
  | succ n ih =>
    intro b c h
    rw [word,word,Nat.pair_eq_pair] at h
    funext i
    refine Fin.cases ?_ (fun j => congrFun (ih h.2) j) i
    have e := h.1
    cases hb : b 0 <;> cases hc : c 0 <;> simp_all

/-- A zero slot stores the depth. Positive slots contain Boolean answers
(with all nonzero answers read as true), so every real gives total tables. -/
def decode (y : Baire) : Tables := fun i =>
  ⟨y (Nat.pair (index i) 0), fun b =>
    decide (y (Nat.pair (index i) (word _ b + 1)) ≠ 0)⟩

theorem decodeSurjective : Function.Surjective decode := by
  classical
  intro t
  let row (i : Digit) : ℕ → ℕ
    | 0 => (t i).1
    | n+1 => if ∃ b, word (t i).1 b = n ∧ (t i).2 b = true then 1 else 0
  let unindex := Function.invFun index
  let y : Baire := fun m => row (unindex m.unpair.1) m.unpair.2
  have get (i : Digit) (j : ℕ) : y (Nat.pair (index i) j) = row i j := by
    simp only [y,Nat.unpair_pair,unindex,Function.leftInverse_invFun indexInj i]
  refine ⟨y,?_⟩
  funext i
  unfold decode
  rw [get]
  change (⟨(t i).1,fun b => decide (y (Nat.pair (index i) (word _ b + 1)) ≠ 0)⟩ :
    Σ n, (Fin n → Bool) → Bool) = t i
  conv => rhs; rw [← Sigma.eta (t i)]
  congr 1
  funext b
  rw [get]
  simp [row,(wordInj _).eq_iff]

theorem realWitness (A : Set (Digit → Bool)) :
    (∃ f : Cantor → Digit → Bool, Continuous f ∧ Function.Injective f ∧ ∀ x, f x ∈ A) ↔
    ∃ y : Baire, (∀ x z, (∀ i, read (decode y) x i = read (decode y) z i) → x = z) ∧
      ∀ x, read (decode y) x ∈ A := by
  rw [tables_conditional A]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨y,rfl⟩ := decodeSurjective t
    exact ⟨y,h⟩
  · rintro ⟨y,h⟩
    exact ⟨decode y,h⟩

end Coding

namespace Approx
open Bernstein.Trees Core.Recursion
variable {M : Type u}
abbrev Rows (M : Type u) := ℕ → Set M
abbrev Bits (M : Type u) := Fin 7 → M → M → Prop

def useY (V : Bits M) (Y : Set M) : Bits M :=
  fun b i j => if b = 6 then i ∈ Y else V b i j

/-- Row zero records the guessed real. Row one is a domain on which its
answers are final. Remaining rows bound the successive HF quantifiers. -/
def eval (E : M → M → Prop) (o : M) (V : Bits M) (w : Rows M)
    (n : ℕ) (s : ℕ → M) : Test → Prop
  | .eq i j => s i = s j
  | .mem i j => E (s i) (s j)
  | .bit b i j => E (s i) o ∧ E (s j) o ∧ useY V (w 0) b (s i) (s j)
  | .neg p => ¬ eval E o V w n s p
  | .conj p q => eval E o V w n s p ∧ eval E o V w n s q
  | .ex p => ∃ x ∈ w (n+2), eval E o V w (n+1) (Test.push s x) p

def stable (E : M → M → Prop) (o : M) (V : Bits M) (w v : Rows M)
    (n : ℕ) (s : ℕ → M) : Test → Prop
  | .neg p => stable E o V w v n s p
  | .conj p q => stable E o V w v n s p ∧ stable E o V w v n s q
  | .ex p =>
    (eval E o V w n s (.ex p) ↔ eval E o V v n s (.ex p)) ∧
    w 1 ⊆ v (n+2) ∧
    ∀ x ∈ w (n+2), HF E o x ∧ x ∈ w 1 ∧ x ∈ v (n+2) ∧
      stable E o V w v (n+1) (Test.push s x) p
  | _ => True

def advances (E : M → M → Prop) (o : M) (w v : Rows M) :=
  w 1 ⊆ v 1 ∧
  (∀ x, HF E o x → (∀ i, E i x → i ∈ w 1) → x ∈ v 1) ∧
  w 0 ⊆ v 0 ∧ ∀ x ∈ w 1, x ∈ v 0 → x ∈ w 0

variable {E : M → M → Prop} {o : M} {V : Bits M} {w : ℕ → Rows M}

private theorem commonStage (h : ∀ n, advances E o (w n) (w (n+1)))
    (A : Set M) (fin : A.Finite) (ha : ∀ i ∈ A, ∃ n, i ∈ w n 1) :
    ∃ n, A ⊆ w n 1 := by
  have mono : Monotone (fun n => w n 1) := monotone_nat_of_le_succ fun i => (h i).1
  induction A, fin using Set.Finite.induction_on with
  | empty => exact ⟨0,Set.empty_subset _⟩
  | @insert x A _ _ ih =>
    obtain ⟨m,hm⟩ := ih fun i hi => ha i (.inr hi)
    obtain ⟨n,hn⟩ := ha x (.inl rfl)
    exact ⟨max m n,Set.insert_subset (mono (le_max_right m n) hn)
      (hm.trans (mono (le_max_left m n)))⟩

variable [Nonempty M]
private theorem hfFinite (Z : modelsZF E) (wf : WellFounded E) (ho : leastInductive E o)
    {x} (hx : HF E o x) : Set.Finite {i | E i x} := by
  classical
  obtain ⟨d,n,xd,tr,hn,f,g,r,j⟩ := hx
  choose y hy using fun i hi => (g.1.1 i).mp hi
  let Y : M → M := fun i => if hi : E i d then y i hi else n
  have v (i) (hi : E i x) : graphValue E f i (Y i) := by
    have hd := tr x xd i hi
    simpa only [Y,dite_eq_left hd] using hy i hd
  exact Set.Finite.of_injOn (f := Y) (fun i hi => r i _ (v i hi))
    (fun i hi z hz e => j i z _ (v i hi) (e.symm ▸ v z hz)) (natFinite Z wf ho n hn)

private theorem exhaustive (Z : modelsZF E) (wf : WellFounded E) (ho : leastInductive E o)
    (h : ∀ n, advances E o (w n) (w (n+1))) :
    ∀ x, HF E o x → ∃ n, x ∈ w n 1 := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro hx
    obtain ⟨m,hm⟩ := commonStage h _ (hfFinite Z wf ho hx) (by
      intro i hi
      obtain ⟨d,n,xd,tr,hn,inj⟩ := hx
      exact ih i hi ⟨d,n,tr x xd i hi,tr,hn,inj⟩)
    exact ⟨m+1,(h m).2.1 x hx (fun _ => @hm _)⟩

omit [Nonempty M] in
private theorem limitEval (h : ∀ n, advances E o (w n) (w (n+1)))
    (cover : ∀ x, HF E o x → ∃ n, x ∈ w n 1)
    (Y : Set M) (lim : ∀ x, E x o → (x ∈ Y ↔ ∃ n, x ∈ w n 0))
    (p : Test) (n : ℕ) (s : ℕ → M) (m : ℕ)
    (known : ∀ i, E (s i) o → s i ∈ w m 1)
    (run : ∀ k ≥ m, stable E o V (w k) (w (k+1)) n s p) :
    eval E o V (w m) n s p ↔ Test.holds E o (useY V Y) s p := by
  have mono : Monotone (fun n => w n 1) := monotone_nat_of_le_succ fun i => (h i).1
  have inc : Monotone (fun n => w n 0) := monotone_nat_of_le_succ fun i => (h i).2.2.1
  induction p generalizing n s m with
  | eq | mem => exact Iff.rfl
  | bit b i j =>
    simp only [eval,Test.holds,useY]
    by_cases e : b = 6
    · simp only [ite_eq_left e]
      refine ⟨fun a => ⟨a.1,a.2.1,(lim _ a.1).mpr ⟨m,a.2.2⟩⟩,fun a => ⟨a.1,a.2.1,?_⟩⟩
      obtain ⟨k,hk⟩ := (lim _ a.1).mp a.2.2
      rcases le_total k m with le|le
      · exact inc le hk
      induction k,le using Nat.le_induction with
      | base => exact hk
      | succ k le ih => exact ih ((h k).2.2.2 _ (mono le (known i a.1)) hk)
    · simp only [ite_eq_right e]
  | neg p ih => exact not_congr (ih n s m known (fun k hk => run k hk))
  | conj p q ih jh =>
    exact and_congr (ih n s m known (fun k hk => (run k hk).1))
      (jh n s m known (fun k hk => (run k hk).2))
  | ex p ih =>
    have ext (k) (hk : m ≤ k) : eval E o V (w m) n s (.ex p) ↔
        eval E o V (w k) n s (.ex p) := by
      induction k,hk using Nat.le_induction with
      | base => rfl
      | succ k le prev => exact prev.trans (run k le).1
    have child (k) (hk : m ≤ k) (x) (hx : x ∈ w k (n+2)) :
        eval E o V (w k) (n+1) (Test.push s x) p ↔
        Test.holds E o (useY V Y) (Test.push s x) p := by
      apply ih
      · rintro (_|i) hi
        · exact ((run k hk).2.2 x hx).2.1
        · exact mono hk (known i hi)
      · intro l hl
        have mem : x ∈ w l (n+2) := by
          induction l,hl using Nat.le_induction with
          | base => exact hx
          | succ l le prev => exact ((run l (hk.trans le)).2.2 x prev).2.2.1
        exact ((run l (hk.trans hl)).2.2 x mem).2.2.2
    rw [Test.holds]
    constructor
    · rintro ⟨x,hx,hp⟩
      exact ⟨x,((run m le_rfl).2.2 x hx).1,(child m le_rfl x hx).mp hp⟩
    · rintro ⟨x,hx,hp⟩
      obtain ⟨l,hl⟩ := cover x hx
      have hk := le_max_left m l
      have hv := (run _ hk).2.1 (mono (le_max_right m l) hl)
      exact (ext _ (Nat.le_succ_of_le hk)).mpr
        ⟨x,hv,(child _ (Nat.le_succ_of_le hk) x hv).mpr hp⟩

section Bounds
omit [Nonempty M]
private def Small (H B : Set M) := B.Finite ∧ B ⊆ H
private def cons (A : Set M) (t : Rows M) : Rows M := fun i => Nat.casesOn i A t

/-- Nested eventuality on finite subsets. A bound on a later row may
depend on all the earlier finite choices. -/
private def large (H : Set M) : ℕ → (Rows M → Prop) → Prop
  | 0,P => P (fun _ => ∅)
  | n+1,P => ∃ B, Small H B ∧ ∀ A, Small H A → B ⊆ A →
    large H n (fun t => P (cons A t))

variable {H : Set M} {P Q : Rows M → Prop} {n : ℕ}

private theorem largeMono (h : large H n P) (l : ∀ t, P t → Q t) : large H n Q := by
  induction n generalizing P Q with
  | zero => exact l _ h
  | succ n ih =>
    obtain ⟨B,b,k⟩ := h
    exact ⟨B,b,fun A a e => ih (k A a e) (fun _ => l _)⟩

private theorem largeAll (h : ∀ t, P t) : large H n P := by
  induction n generalizing P with
  | zero => exact h _
  | succ n ih =>
    exact ⟨∅,⟨Set.finite_empty,Set.empty_subset _⟩,fun _ _ _ => ih (fun _ => h _)⟩

private theorem largeAnd (h : large H n P) (l : large H n Q) :
    large H n (fun t => P t ∧ Q t) := by
  induction n generalizing P Q with
  | zero => exact ⟨h,l⟩
  | succ n ih =>
    obtain ⟨B,⟨b,b'⟩,k⟩ := h
    obtain ⟨C,⟨c,c'⟩,j⟩ := l
    exact ⟨B ∪ C,⟨b.union c,Set.union_subset b' c'⟩,fun A a e =>
      ih (k A a (Set.subset_union_left.trans e)) (j A a (Set.subset_union_right.trans e))⟩

private theorem largeFinite {F : M → Rows M → Prop} {A : Set M} (fin : A.Finite)
    (h : ∀ x ∈ A, large H n (F x)) : large H n (fun t => ∀ x ∈ A, F x t) := by
  induction A,fin using Set.Finite.induction_on with
  | empty => exact largeAll (by simp)
  | @insert x A _ _ ih =>
    apply largeMono (largeAnd (h x (.inl rfl)) (ih fun i hi => h i (.inr hi)))
    rintro t ⟨hx,ht⟩ y (rfl|hy)
    · exact hx
    · exact ht y hy

private def depth : Test → ℕ
  | .neg p => depth p
  | .conj p q => max (depth p) (depth q)
  | .ex p => depth p + 1
  | _ => 0

private def fit (E : M → M → Prop) (o : M) (U : Bits M)
    (s : ℕ → M) (t : Rows M) : Test → Prop
  | .neg p => fit E o U s t p
  | .conj p q => fit E o U s t p ∧ fit E o U s t q
  | .ex p =>
    (Test.holds E o U s (.ex p) → ∃ x ∈ t 0, Test.holds E o U (Test.push s x) p) ∧
    ∀ x ∈ t 0, fit E o U (Test.push s x) (fun i => t (i+1)) p
  | _ => True

private theorem fitLarge (U : Bits M) (p : Test) (s : ℕ → M) (n) (le : depth p ≤ n) :
    large {x | HF E o x} n (fun t => fit E o U s t p) := by
  induction p generalizing n s with
  | eq | mem | bit => exact largeAll fun _ => trivial
  | neg p ih => exact ih s n le
  | conj p q ih jh =>
    exact largeAnd (ih s n (max_le_iff.mp le).1) (jh s n (max_le_iff.mp le).2)
  | ex p ih =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ n =>
      have b : ∃ B, Small {x | HF E o x} B ∧
          (Test.holds E o U s (.ex p) → ∃ x ∈ B, Test.holds E o U (Test.push s x) p) := by
        by_cases h : Test.holds E o U s (.ex p)
        · obtain ⟨x,hx,hp⟩ := h
          exact ⟨{x},⟨Set.finite_singleton _,Set.singleton_subset_iff.mpr hx⟩,
            fun _ => ⟨x,rfl,hp⟩⟩
        · exact ⟨∅,⟨Set.finite_empty,Set.empty_subset _⟩,fun t => (h t).elim⟩
      obtain ⟨B,hB,wit⟩ := b
      refine ⟨B,hB,?_⟩
      intro A a e
      have h := largeFinite (F := fun x t => fit E o U (Test.push s x) t p)
        a.1 (fun x _ => ih _ n (Nat.le_of_succ_le_succ le))
      refine largeMono h (fun t ht => ⟨?_,ht⟩)
      intro ex
      obtain ⟨x,hx,hp⟩ := wit ex
      exact ⟨x,e hx,hp⟩

private theorem realizeLarge (h : large H n P) {B : Set M} (b : Small H B) :
    ∃ t, P t ∧ (∀ i < n, B ⊆ t i) ∧ (∀ i ≥ n, t i = ∅) ∧
      ∃ K, Small H K ∧ B ⊆ K ∧ ∀ i, t i ⊆ K := by
  induction n generalizing P with
  | zero =>
    exact ⟨fun _ => ∅,h,by simp,fun _ _ => rfl,B,b,Set.Subset.rfl,fun _ => Set.empty_subset _⟩
  | succ n ih =>
    obtain ⟨A,a,k⟩ := h
    obtain ⟨t,ht,low,zero,K,small,subB,subT⟩ := ih
      (k (A ∪ B) ⟨a.1.union b.1,Set.union_subset a.2 b.2⟩ Set.subset_union_left)
    refine ⟨cons (A ∪ B) t,ht,?_,?_,A ∪ K,
      ⟨a.1.union small.1,Set.union_subset a.2 small.2⟩,subB.trans Set.subset_union_right,?_⟩
    · rintro (_|i) hi
      · exact Set.subset_union_right
      · exact low i (Nat.lt_of_succ_lt_succ hi)
    · rintro (_|i) hi
      · exact (Nat.not_succ_le_zero _ hi).elim
      · exact zero i (Nat.le_of_succ_le_succ hi)
    · rintro (_|i)
      · exact Set.union_subset Set.subset_union_left (subB.trans Set.subset_union_right)
      · exact (subT i).trans Set.subset_union_right

private def Good (E : M → M → Prop) (o : M) (V : Bits M) (Y : Set M)
    (p : Test) (w : Rows M) :=
  Small {x | HF E o x} (w 1) ∧ w 0 = Y ∩ w 1 ∧
  (∀ i, w (i+2) ⊆ w 1) ∧ (∀ i ≥ depth p, w (i+2) = ∅) ∧
  fit E o (useY V Y) (fun _ => o) (fun i => w (i+2)) p

private theorem goodExists (V : Bits M) (Y : Set M) (p : Test) {B : Set M}
    (b : Small {x | HF E o x} B) :
    ∃ w, Good E o V Y p w ∧ B ⊆ w 1 ∧ ∀ i < depth p, B ⊆ w (i+2) := by
  obtain ⟨t,h,l,z,K,k,b',s⟩ := realizeLarge
    (fitLarge (E := E) (o := o) (useY V Y) p (fun _ => o) _ le_rfl) b
  exact ⟨cons (Y ∩ K) (cons K t),⟨k,rfl,s,z,h⟩,b',l⟩

private theorem fitEval {Y : Set M} {t : Rows M} {p : Test} (g : Good E o V Y p t)
    (q : Test) (n) (s : ℕ → M) (known : ∀ i, E (s i) o → s i ∈ t 1)
    (f : fit E o (useY V Y) s (fun i => t (n+i+2)) q) :
    eval E o V t n s q ↔ Test.holds E o (useY V Y) s q := by
  induction q generalizing n s with
  | eq | mem => exact Iff.rfl
  | bit b i j =>
    simp only [eval,Test.holds,useY,g.2.1]
    by_cases e : b = 6
    · simp only [ite_eq_left e,Set.mem_inter_iff]
      exact ⟨fun a => ⟨a.1,a.2.1,a.2.2.1⟩,fun a => ⟨a.1,a.2.1,a.2.2,known i a.1⟩⟩
    · simp only [ite_eq_right e]
  | neg q ih => exact not_congr (ih n s known f)
  | conj q r ih jh => exact and_congr (ih n s known f.1) (jh n s known f.2)
  | ex q ih =>
    have child (x) (hx : x ∈ t (n+2)) :
        eval E o V t (n+1) (Test.push s x) q ↔ Test.holds E o (useY V Y) (Test.push s x) q := by
      apply ih
      · rintro (_|i) hi
        · exact g.2.2.1 n hx
        · exact known i hi
      · simp only [Nat.add_right_comm n 1]
        exact f.2 x hx
    constructor
    · rintro ⟨x,hx,hp⟩
      exact ⟨x,g.1.2 (g.2.2.1 n hx),(child x hx).mp hp⟩
    · intro a
      obtain ⟨x,hx,hp⟩ := f.1 a
      exact ⟨x,hx,(child x hx).mpr hp⟩

private theorem fitStable {Y : Set M} {t v : Rows M} {p : Test} (g : Good E o V Y p t)
    (j : Good E o V Y p v) (sub : t 1 ⊆ v 1) (inc : ∀ i < depth p, t 1 ⊆ v (i+2))
    (q : Test) (n) (s : ℕ → M) (known : ∀ i, E (s i) o → s i ∈ t 1)
    (bound : n + depth q ≤ depth p)
    (f : fit E o (useY V Y) s (fun i => t (n+i+2)) q)
    (a : fit E o (useY V Y) s (fun i => v (n+i+2)) q) :
    stable E o V t v n s q := by
  induction q generalizing n s with
  | eq | mem | bit => trivial
  | neg q ih => exact ih n s known bound f a
  | conj q r ih jh =>
    simp only [depth] at bound
    exact ⟨ih n s known (by omega) f.1 a.1,jh n s known (by omega) f.2 a.2⟩
  | ex q ih =>
    have e := (fitEval g (.ex q) n s known f).trans
      (fitEval j (.ex q) n s (fun i h => sub (known i h)) a).symm
    simp only [depth] at bound
    have l := inc n (by omega)
    refine ⟨e,l,?_⟩
    intro x hx
    have b := g.2.2.1 n hx
    refine ⟨g.1.2 b,b,l b,ih (n+1) (Test.push s x) ?_ (by omega) ?_ ?_⟩
    · rintro (_|i) hi
      · exact b
      · exact known i hi
    · simp only [Nat.add_right_comm n 1]
      exact f.2 x hx
    · simp only [Nat.add_right_comm n 1]
      exact a.2 x (l b)

private def Link (E : M → M → Prop) (o : M) (V : Bits M) (p : Test) (v t : Rows M) :=
  advances E o t v ∧ ¬ eval E o V t 0 (fun _ => o) p ∧
    stable E o V t v 0 (fun _ => o) p

end Bounds
private theorem goodNext (Z : modelsZF E) (wf : WellFounded E) {Y : Set M} {t : Rows M}
    {p : Test} (g : Good E o V Y p t)
    (bad : ¬ Test.holds E o (useY V Y) (fun _ => o) p) :
    ∃ v, Good E o V Y p v ∧ Link E o V p v t := by
  let A := {x | HF E o x ∧ ∀ i, E i x → i ∈ t 1}
  have fin : A.Finite := by
    refine Set.Finite.of_injOn (f := fun x => {i | E i x}) ?_ ?_ g.1.1.powerset
    · exact fun x h i hi => h.2 i hi
    · intro x _ y _ e
      exact (extensionalitySemantics E).mp (Z _ (by simp [memZF])) x y
        fun i => Set.ext_iff.mp e i
  obtain ⟨v,j,l,m⟩ := goodExists (E := E) (o := o) V Y p (B := t 1 ∪ A)
    ⟨g.1.1.union fin,Set.union_subset g.1.2 (fun _ h => h.1)⟩
  have sub : t 1 ⊆ v 1 := Set.subset_union_left.trans l
  have k : ∀ i : ℕ, E o o → o ∈ t 1 := fun _ h => (wf.irrefl.irrefl o h).elim
  have f := g.2.2.2.2
  have a := j.2.2.2.2
  refine ⟨v,j,⟨sub,fun x hx h => l (.inr ⟨hx,h⟩),?_,?_⟩,
    fun h => bad ((fitEval g p 0 (fun _ => o) k ?_).mp h),
    fitStable g j sub (fun i h => Set.subset_union_left.trans (m i h)) p 0 _ k
      (by simp) ?_ ?_⟩
  · rw [g.2.1,j.2.1]
    exact Set.inter_subset_inter_right _ sub
  · rw [g.2.1,j.2.1]
    exact fun _ hx h => ⟨h.1,hx⟩
  all_goals simp only [Nat.zero_add]; assumption

open private naturalFacts nextEq voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
variable {ν : ℕ → M}

omit [Nonempty M] in
theorem nums (ho : leastInductive E o) : ∃ ν, Numerals E o ν := by
  obtain ⟨z,hz,h0⟩ := ho.1.1
  choose next hn hs using fun x : {x // E x o} => ho.1.2 x.val x.property
  let f : ℕ → {x // E x o} := Nat.rec ⟨z,hz⟩ (fun _ x => ⟨next x,hn x⟩)
  exact ⟨fun n => (f n).val,h0,fun n => hs (f n),fun n => (f n).property⟩

omit [Nonempty M] in
theorem numInj (wf : WellFounded E) (N : Numerals E o ν) : Function.Injective ν := by
  have lt : ∀ i j, i < j → E (ν i) (ν j) := by
    intro i j h
    induction j,h using Nat.le_induction with
    | base => exact (N.2.1 i _).mpr (.inr rfl)
    | succ j _ ih => exact (N.2.1 j _).mpr (.inl ih)
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (wf.irrefl.irrefl _ (e ▸ lt i j h : E (ν j) (ν j))).elim
  · exact h
  · exact (wf.irrefl.irrefl _ (e ▸ lt j i h : E (ν j) (ν j))).elim

theorem numOnto (Z : modelsZF E) (wf : WellFounded E) (ho : leastInductive E o)
    (N : Numerals E o ν) : ∀ x, E x o → ∃ i, ν i = x := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro hx
    rcases (naturalFacts Z ho x hx).2.2 with z|⟨y,hy,s⟩
    · exact ⟨0,voidEq Z N.1 z⟩
    obtain ⟨i,rfl⟩ := ih y ((s y).mpr (.inr rfl)) hy
    exact ⟨i+1,nextEq Z (N.2.1 i) s⟩

private theorem hfBound (Z : modelsZF E) (wf : WellFounded E) (ho : leastInductive E o)
    (N : Numerals E o ν) : ∃ H, ∀ x, HF E o x → E x H := by
  obtain ⟨r,q,laws⟩ := cumulativeHierarchy.{u}
  have h := laws E Z Fin.elim0
  have ord := Verify.omegaOrd Z ho
  obtain ⟨H,b,_⟩ := h.2.2.1 o ord
  choose A hA using fun n => (h.2.2.1 (ν n) (ordMember ord (N.2.2 n))).exists
  have step (n) := (h.2.2.2.1 _ _ (hA n)).2.2.1 _ _ (hA (n+1)) (N.2.1 n)
  have mono : Monotone (fun n => {x | E x (A n)}) := by
    apply monotone_nat_of_le_succ
    intro n
    exact fun x hx => (step n x).mpr ((h.2.2.2.1 _ _ (hA n)).1 x hx)
  have cov : ∀ x, HF E o x → ∃ n, E x (A n) := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      intro hx
      have F := hfFinite Z wf ho hx
      obtain ⟨d,n,xd,tr,hn,inj⟩ := hx
      have aux (B : Set M) (fin : B.Finite) (sub : ∀ i ∈ B, E i x) :
          ∃ k, ∀ i ∈ B, E i (A k) := by
        induction B,fin using Set.Finite.induction_on with
        | empty => exact ⟨0,by simp⟩
        | @insert i B _ _ prev =>
          have hi := sub i (.inl rfl)
          obtain ⟨m,hm⟩ := ih i hi ⟨d,n,tr x xd i hi,tr,hn,inj⟩
          obtain ⟨k,hk⟩ := prev fun j hj => sub j (.inr hj)
          refine ⟨max m k,?_⟩
          rintro j (rfl|hj)
          · exact mono (le_max_left m k) hm
          · exact mono (le_max_right m k) (hk j hj)
      obtain ⟨k,hk⟩ := aux _ F (fun _ h => h)
      exact ⟨k+1,(step k x).mpr hk⟩
  refine ⟨H,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := cov x hx
  exact (h.2.2.2.1 _ _ (hA n)).2.2.2.2.1 o H b (N.2.2 n) x hn

def rowsOf (E : M → M → Prop) (ν : ℕ → M) (a : M) : Rows M :=
  fun i => {x | graphValue E a (ν i) x}

private theorem finiteSet (Z : modelsZF E) (ho : leastInductive E o)
    (B : Set M) (fin : B.Finite) : ∃ a, ∀ x, E x a ↔ x ∈ B := by
  induction B,fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨z,_,hz⟩ := ho.1.1
    exact ⟨z,fun i => iff_of_false (hz i) id⟩
  | @insert x A _ _ ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := adjoin (Z _ (by simp [memZF])) (Z _ (by simp [memZF])) a x
    exact ⟨b,fun i => (hb i).trans (by rw [ha,Set.mem_insert_iff,or_comm])⟩

open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
private theorem rowSpace (Z : modelsZF E) (wf : WellFounded E) (ho : leastInductive E o)
    (N : Numerals E o ν) :
    ∃ A, ∀ (t : Rows M) (p : Test) (V : Bits M) (Y : Set M), Good E o V Y p t →
      ∃ a, E a A ∧ rowsOf E ν a = t := by
  obtain ⟨H,hH⟩ := hfBound Z wf ho N
  obtain ⟨O,hO,_⟩ := existsProduct E Z o H
  obtain ⟨A,hA⟩ := power Z O
  refine ⟨A,?_⟩
  intro t p V Y g
  choose P hP using fun ix : ℕ × M => (pairExists E Z (ν ix.1) ix.2).exists
  have sub (i) : t i ⊆ t 1 := by
    match i with
    | 0 => rw [g.2.1]; exact Set.inter_subset_right
    | 1 => exact Set.Subset.rfl
    | i+2 => exact g.2.2.1 i
  let B : Set (ℕ × M) := {ix | ix.2 ∈ t ix.1}
  have fin : B.Finite := by
    apply ((Set.finite_Iio (depth p + 2)).prod g.1.1).subset
    rintro ⟨i,x⟩ (hx : x ∈ t i)
    refine ⟨?_,sub i hx⟩
    change i < depth p + 2
    by_contra h
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
    rw [g.2.2.2.1 j (by omega)] at hx
    exact hx
  obtain ⟨a,ha⟩ := finiteSet Z ho _ (fin.image P)
  refine ⟨a,(hA a).mpr ?_,?_⟩
  · intro z hz
    obtain ⟨⟨i,x⟩,hx,rfl⟩ := (ha z).mp hz
    exact (hO _).mpr ⟨ν i,N.2.2 i,x,hH _ (g.1.2 (sub i hx)),hP (i,x)⟩
  funext i
  ext x
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨⟨j,y⟩,hy,rfl⟩ := (ha z).mp hz
    obtain ⟨e,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ h (hP (j,y))).mp rfl
    have ij : i = j := numInj wf N e
    exact ij.symm ▸ (show x ∈ t j from hy)
  · intro hx
    exact ⟨P (i,x),(ha _).mpr ⟨(i,x),hx,rfl⟩,hP (i,x)⟩

section Definability
variable (E : M → M → Prop) (ν : ℕ → M) {α : Type}

private theorem rowD (t : α) (i : ℕ) (x : α) :
    Reflection.D E (fun s => s x ∈ rowsOf E ν (s t) i) :=
  (Reflection.graphD E (0 : Fin 3) 1 2).sub ![.inl t,.inr (ν i),.inl x]

private theorem rowSubD (t v : α) (i j : ℕ) :
    Reflection.D E (fun s => rowsOf E ν (s t) i ⊆ rowsOf E ν (s v) j) := by
  change Reflection.D E (fun s => ∀ x, x ∈ rowsOf E ν (s t) i → x ∈ rowsOf E ν (s v) j)
  apply Reflection.D.all
  exact (rowD E ν (some t) i none).imp (rowD E ν (some v) j none)

private theorem advD (o t v : α) :
    Reflection.D E (fun s => advances E (s o) (rowsOf E ν (s t)) (rowsOf E ν (s v))) := by
  refine (rowSubD E ν t v 1 1).and (Reflection.D.and ?_ ((rowSubD E ν t v 0 0).and ?_))
  · apply Reflection.D.all
    exact (hfDef E (some o) none).imp
      ((Reflection.D.all ((Reflection.D.mem E none (some none)).imp
        (rowD E ν (some (some t)) 1 none))).imp (rowD E ν (some v) 1 none))
  · apply Reflection.D.all
    exact (rowD E ν (some t) 1 none).imp
      ((rowD E ν (some v) 0 none).imp (rowD E ν (some t) 0 none))

private theorem evalD (o k x d f g a t : α) (n : ℕ) (l : ℕ → α) (p : Test) :
    Reflection.D E (fun s => eval E (s o)
      (Test.oracles E (s k) (s x) (s d) (s f) (s g) (s a) (s o))
      (rowsOf E ν (s t)) n (s ∘ l) p) := by
  induction p generalizing α n with
  | eq i j => exact eqD E (l i) (l j)
  | mem i j => exact Reflection.D.mem E (l i) (l j)
  | bit b i j =>
    simp only [eval]
    refine (Reflection.D.mem E (l i) o).and ((Reflection.D.mem E (l j) o).and ?_)
    fin_cases b
    · exact Reflection.D.mem E (l i) k
    · exact Reflection.D.mem E (l i) x
    · exact Reflection.graphD E d (l i) (l j)
    · exact Reflection.graphD E f (l i) (l j)
    · exact Reflection.graphD E g (l i) (l j)
    · exact Reflection.graphD E a (l i) (l j)
    · exact rowD E ν t 0 (l i)
  | neg p ih => exact (ih o k x d f g a t n l).neg
  | conj p q ih jh => exact (ih o k x d f g a t n l).and (jh o k x d f g a t n l)
  | ex p ih =>
    simp only [eval]
    apply Reflection.D.ex
    refine (rowD E ν (some t) (n+2) none).and ?_
    apply (ih (some o) (some k) (some x) (some d) (some f) (some g) (some a)
      (some t) (n+1) (fun i => Nat.casesOn i none (some ∘ l))).cong
    intro s
    have h : s ∘ (fun i => Nat.casesOn i none (some ∘ l)) =
        Test.push ((s ∘ some) ∘ l) (s none) := by
      funext i
      cases i <;> rfl
    rw [h]
    rfl

private theorem stableD (o k x d f g a t v : α) (n : ℕ) (l : ℕ → α) (p : Test) :
    Reflection.D E (fun s => stable E (s o)
      (Test.oracles E (s k) (s x) (s d) (s f) (s g) (s a) (s o))
      (rowsOf E ν (s t)) (rowsOf E ν (s v)) n (s ∘ l) p) := by
  induction p generalizing α n with
  | eq | mem | bit => exact (eqD E o o).cong (fun _ => iff_of_true rfl trivial)
  | neg p ih => exact ih o k x d f g a t v n l
  | conj p q ih jh => exact (ih o k x d f g a t v n l).and (jh o k x d f g a t v n l)
  | ex p ih =>
    have b := evalD E ν o k x d f g a t n l (.ex p)
    have c := evalD E ν o k x d f g a v n l (.ex p)
    simp only [stable]
    refine (((b.imp c).and (c.imp b)).cong (fun _ => iff_iff_implies_and_implies.symm)).and
      ((rowSubD E ν t v 1 (n+2)).and ?_)
    apply Reflection.D.all
    refine (rowD E ν (some t) (n+2) none).imp ((hfDef E (some o) none).and
      ((rowD E ν (some t) 1 none).and ((rowD E ν (some v) (n+2) none).and ?_)))
    apply (ih (some o) (some k) (some x) (some d) (some f) (some g) (some a)
      (some t) (some v) (n+1) (fun i => Nat.casesOn i none (some ∘ l))).cong
    intro s
    have h : s ∘ (fun i => Nat.casesOn i none (some ∘ l)) =
        Test.push ((s ∘ some) ∘ l) (s none) := by
      funext i
      cases i <;> rfl
    rw [h]
    rfl

private theorem linkD (o k x d f g a t v : α) (p : Test) :
    Reflection.D E (fun s => Link E (s o)
      (Test.oracles E (s k) (s x) (s d) (s f) (s g) (s a) (s o)) p
      (rowsOf E ν (s v)) (rowsOf E ν (s t))) :=
  (advD E ν o t v).and ((evalD E ν o k x d f g a t 0 (fun _ => o) p).neg.and
    (stableD E ν o k x d f g a t v 0 (fun _ => o) p))
end Definability

private theorem linkGraph (Z : modelsZF E) (ν : ℕ → M) (p : Test) (o k x d f g a A : M) :
    ∃ R, ∀ v t, graphValue E R v t ↔ E v A ∧ E t A ∧
      Link E o (Test.oracles E k x d f g a o) p (rowsOf E ν v) (rowsOf E ν t) := by
  let L := fun v t => Link E o (Test.oracles E k x d f g a o) p (rowsOf E ν v) (rowsOf E ν t)
  let Q := fun b => ∃ v t, kuratowski E v t b ∧ L v t
  have defQ : Reflection.D E (fun s : Unit → M => Q (s ())) := by
    unfold Q
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact (pairD E (some none) none (some (some ()))).and
      ((linkD E ν (0 : Fin 9) 1 2 3 4 5 6 7 8 p).sub
        ![.inr o,.inr k,.inr x,.inr d,.inr f,.inr g,.inr a,.inl none,.inl (some none)])
  obtain ⟨P,hP,_⟩ := existsProduct E Z A A
  obtain ⟨R,hR⟩ := separate Z P Q defQ
  refine ⟨R,?_⟩
  intro v t
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨u,i,j,h',l⟩ := (hR b).mp hb
    obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ h h').mp rfl
    obtain ⟨i,hi,j,hj,h''⟩ := (hP b).mp u
    obtain ⟨rfl,rfl⟩ := (pairEquality E Z _ _ _ _ _ _ h h'').mp rfl
    exact ⟨hi,hj,l⟩
  · rintro ⟨hv,ht,l⟩
    obtain ⟨b,h,_⟩ := pairExists E Z v t
    exact ⟨b,(hR b).mpr ⟨(hP b).mpr ⟨v,hv,t,ht,h⟩,v,t,h,l⟩,h⟩

private theorem internalY (Z : modelsZF E) (o z b : M) :
    ∃ y, ∀ x, E x y ↔ E x o ∧ ∃ i t, E i o ∧ graphValue E b i t ∧ graphValue E t z x := by
  let Q := fun x => ∃ i t, E i o ∧ graphValue E b i t ∧ graphValue E t z x
  apply separate Z o Q
  unfold Q
  apply Reflection.D.ex
  apply Reflection.D.ex
  exact ((Reflection.D.mem E true false).sub (fun j => if j then .inl (some none) else .inr o)).and
    (((Reflection.graphD E (0 : Fin 3) 1 2).sub ![.inr b,.inl (some none),.inl none]).and
      ((Reflection.graphD E (0 : Fin 3) 1 2).sub ![.inl none,.inr z,.inl (some (some ())) ]))

private theorem fromBranch (Z : modelsZF E) (wf : WellFounded E) (ho : leastInductive E o)
    (N : Numerals E o ν) {p : Test} {A R b : M}
    (rel : ∀ v t, graphValue E R v t ↔ E v A ∧ E t A ∧
      Link E o V p (rowsOf E ν v) (rowsOf E ν t))
    (br : AbsoluteTree.Branch E A R b) :
    ∃ y, setIncl E y o ∧ ¬ Test.holds E o (useY V {x | E x y}) (fun _ => o) p := by
  obtain ⟨o',ho',hb,h⟩ := br
  have eq : o' = o := (extensionalitySemantics E).mp (Z _ (by simp [memZF])) _ _
    fun i => ⟨ho'.2 o ho.1 i,ho.2 o' ho'.1 i⟩
  subst o'
  choose t ht using fun i => (hb.1.1 _).mp (N.2.2 i)
  let T : ℕ → Rows M := fun i => rowsOf E ν (t i)
  have run (i) : Link E o V p (T (i+1)) (T i) := by
    obtain ⟨m,hm,sm,x,_,y,_,vx,vy,r⟩ := h _ (N.2.2 i)
    have e := nextEq Z sm (N.2.1 i)
    subst m
    rw [(hb.1.2 _ (N.2.2 i)).unique vx (ht i),
        (hb.1.2 _ (N.2.2 (i+1))).unique vy (ht (i+1))] at r
    exact ((rel _ _).mp r).2.2
  obtain ⟨y,hy⟩ := internalY Z o (ν 0) b
  have lim (x) (hx : E x o) : E x y ↔ ∃ n, x ∈ T n 0 := by
    rw [hy,and_iff_right hx]
    constructor
    · rintro ⟨j,u,hj,v,w⟩
      obtain ⟨n,rfl⟩ := numOnto Z wf ho N j hj
      rw [(hb.1.2 _ hj).unique v (ht n)] at w
      exact ⟨n,w⟩
    · rintro ⟨n,w⟩
      exact ⟨ν n,t n,N.2.2 n,ht n,w⟩
  have adv := fun i => (run i).1
  exact ⟨y,fun x hx => ((hy x).mp hx).1,fun bad => (run 0).2.1
    ((limitEval adv (exhaustive Z wf ho adv) {x | E x y} lim p 0 (fun _ => o) 0
      (fun _ h => (wf.irrefl.irrefl o h).elim) (fun i _ => (run i).2.2)).mpr bad)⟩

/-- For a well-founded model, quantifying over its own reals suffices even
when the external real has no representative in the model. -/
theorem allReals (A : SetTheory.models E Core.ZFC) (wf : WellFounded E)
    (ho : leastInductive E o) (p : Test) (k x d f g a : M)
    (h : Matrix E o p k x d f g a) (Y : Set M) :
    Test.holds E o (useY (Test.oracles E k x d f g a o) Y) (fun _ => o) p := by
  have Z : modelsZF E := fun σ h => A σ (Set.mem_insert_of_mem _ h)
  obtain ⟨ν,N⟩ := nums ho
  let U := Test.oracles E k x d f g a o
  obtain ⟨B,space⟩ := rowSpace Z wf ho N
  obtain ⟨R,rel⟩ := linkGraph Z ν p o k x d f g a B
  have well : minimalProperty E B R := by
    apply (AbsoluteTree.criterion E A B R).mpr
    rintro ⟨b,br⟩
    obtain ⟨y,hy,bad⟩ := fromBranch Z wf ho N rel br
    have e : useY U {i | E i y} = Test.oracles E k x d f g a y := by
      funext j i l
      fin_cases j <;> rfl
    apply bad
    rw [show useY (Test.oracles E k x d f g a o) {i | E i y} = _ from e]
    exact h y hy
  obtain ⟨F,graph,rank⟩ := PC2D1.FND06.Recursion.treeRank E Z B R well
  by_contra bad
  have noGood : ∀ z b, E b B → graphValue E F b z → Good E o U Y p (rowsOf E ν b) → False := by
    intro z
    induction z using wf.induction with
    | h z ih =>
      intro b hb val g
      obtain ⟨v,gv,l⟩ := goodNext Z wf g bad
      obtain ⟨c,hc,e⟩ := space v p U Y gv
      obtain ⟨u,vu⟩ := (graph.1.1 c).mp hc
      have edge := (rel c b).mpr ⟨hc,hb,by rw [e]; exact l⟩
      exact ih u ((rank b hb z val).2.2 c hc edge u vu) c hc vu (e.symm ▸ gv)
  obtain ⟨t,gt,_⟩ := goodExists (E := E) (o := o) U Y p (B := ∅)
    ⟨Set.finite_empty,Set.empty_subset _⟩
  obtain ⟨b,hb,e⟩ := space t p U Y gt
  obtain ⟨z,v⟩ := (graph.1.1 _).mp hb
  exact noGood z b hb v (e.symm ▸ gt)
end Approx

theorem matrixUp {M : Type u} [Nonempty M] {E : M → M → Prop}
    (A : SetTheory.models E Core.ZFC) (wf : WellFounded E)
    {S : Set M} (s : SetTheory.transitiveModel E S Core.ZFC)
    {o : S} (ho : leastInductive (sub E S) o) (p : Test) (k x d f g a : S)
    (h : Matrix (sub E S) o p k x d f g a) :
    Matrix E o.val p k.val x.val d.val f.val g.val a.val := by
  let _ : Nonempty S := ⟨o⟩
  have Z : modelsZF E := fun σ h => A σ (Set.mem_insert_of_mem _ h)
  have I : SetTheory.models (sub E S) Core.ZFC := s.2.2
  have W : modelsZF (sub E S) := fun σ h => I σ (Set.mem_insert_of_mem _ h)
  have D : Down E S := s.2.1
  intro y _
  let Y : Set S := {i | E i.val y}
  let U := Approx.useY (Test.oracles (sub E S) k x d f g a o) Y
  have bits : ∀ b (i j : S), U b i j ↔
      Test.oracles E k.val x.val d.val f.val g.val a.val y b i.val j.val := by
    intro b i j
    fin_cases b
    · rfl
    · rfl
    · exact valueIff D d i j
    · exact valueIff D f i j
    · exact valueIff D g i j
    · exact valueIff D a i j
    · rfl
  exact (testAgreement Z W D ho wf bits (fun _ => o) p).mp
    (Approx.allReals I (InvImage.wf Subtype.val wf) ho p k x d f g a h Y)

theorem transferOfNormalForm (relative : D01_13.Expected.relativeTests.{u})
    (normal : Expected.normalForm.{u}) : Expected.transfer.{u} := by
  apply transferOfNormalForms relative normal
  intro M _ E A wf S s o ho p k _ x d f g a _ _ _ _ _
  exact matrixUp A wf s ho p k x d f g a


namespace Effective
open Approx Core.Recursion Codes Codes.Grid Lightface
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M} {ν : ℕ → M}

def Digits (E : M → M → Prop) (ν : ℕ → M) (X : M) (x : Baire) :=
  ∀ i, graphValue E X (ν i) (ν (x i))

theorem readReal (Z : modelsZF E) (wf : WellFounded E) (ho : leastInductive E o)
    (N : Numerals E o ν) {X : M} (h : Maps E X o o) : ∃ x, Digits E ν X x := by
  choose b hb using fun i => (h.1.1.1 _).mp (N.2.2 i)
  choose x hx using fun i => numOnto Z wf ho N _ (h.2 _ _ (hb i))
  exact ⟨x,fun i => by rw [hx i]; exact hb i⟩

omit [Nonempty M] in
theorem uniqueDigits (wf : WellFounded E) (N : Numerals E o ν) {X : M} (h : Maps E X o o)
    {x y} (a : Digits E ν X x) (b : Digits E ν X y) : x = y :=
  funext fun i => numInj wf N ((h.1.1.2 _ (N.2.2 i)).unique (a i) (b i))

private theorem reflectsWF (Z : modelsZF E) (wf : WellFounded E) (ho : leastInductive E o)
    (N : Numerals E o ν) {R : M} {L : ℕ → ℕ → Prop}
    (r : ∀ i j, graphValue E R (ν i) (ν j) ↔ L i j) :
    minimalProperty E o R ↔ WellFounded L := by
  constructor
  · intro h
    obtain ⟨F,g,lab⟩ := PC2D1.FND06.Recursion.treeRank E Z o R h
    choose l hl using fun i => (g.1.1 _).mp (N.2.2 i)
    exact (InvImage.wf l wf).mono fun i j hij =>
      (lab _ (N.2.2 j) _ (hl j)).2.2 _ (N.2.2 i) ((r i j).mpr hij) _ (hl i)
  · rintro h b inc ⟨x,hx⟩
    obtain ⟨i,rfl⟩ := numOnto Z wf ho N _ (inc _ hx)
    obtain ⟨m,hm,minimal⟩ := h.has_min {j | E (ν j) b} ⟨i,hx⟩
    refine ⟨ν m,hm,?_⟩
    intro y hy e
    obtain ⟨j,rfl⟩ := numOnto Z wf ho N _ (inc _ hy)
    exact minimal j hy ((r j m).mp e)

open private nextEq voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
private theorem machineNums (Z : modelsZF E) (N : Numerals E o ν)
    {D : Machine E o} (h : D.Laws) : ∀ n, (D.ops.num n).val = ν n := by
  intro n
  induction n with
  | zero => exact voidEq Z h.empty N.1
  | succ n ih =>
    have s := h.next (D.ops.num n)
    rw [ih] at s
    exact nextEq Z s (N.2.1 n)

private theorem sectionGraph (A : SetTheory.models E Core.ZFC) (wf : WellFounded E)
    (ho : leastInductive E o) (N : Numerals E o ν)
    {t X Y : M} {d : Set ℕ} (ht : ∀ i, E (ν i) t ↔ i ∈ d)
    (hX : Maps E X o o) (hY : Maps E Y o o)
    {x y} (dx : Digits E ν X x) (dy : Digits E ν Y y) :
    ∃ R, ∀ a b, graphValue E R a b ↔
      ∃ i j, ν i = a ∧ ν j = b ∧ RankSearch.Triggered d x y i j := by
  have Z : modelsZF E := fun σ h => A σ (Set.mem_insert_of_mem _ h)
  obtain ⟨D,h,rep,_⟩ := canonicalWorks Z ho
  have eq := machineNums Z N h
  have onto : Function.Surjective D.ops.num := by
    intro j
    obtain ⟨i,hi⟩ := numOnto Z wf ho N _ j.property
    exact ⟨i,Subtype.ext ((eq i).trans hi)⟩
  have ed := RankSearch.agreement E A o ho D h rep onto t X Y hX hY x y
    (fun i => by rw [eq,eq]; exact dx i) (fun i => by rw [eq,eq]; exact dy i)
  have td : {i | E (D.ops.num i).val t} = d := Set.ext fun i => by
    change E _ t ↔ _
    rw [eq]
    exact ht i
  rw [td] at ed
  simp only [eq] at ed
  obtain ⟨R,r,_⟩ := RankSearch.internalBound E A o ho t X Y hX hY
  refine ⟨R,?_⟩
  intro a b
  rw [r]
  constructor
  · rintro ⟨ha,hb,e⟩
    obtain ⟨i,rfl⟩ := numOnto Z wf ho N _ ha
    obtain ⟨j,rfl⟩ := numOnto Z wf ho N _ hb
    exact ⟨i,j,rfl,rfl,(ed i j).mp e⟩
  · rintro ⟨i,j,rfl,rfl,e⟩
    exact ⟨N.2.2 i,N.2.2 j,(ed i j).mpr e⟩

theorem testIff (A : SetTheory.models E Core.ZFC) (wf : WellFounded E)
    (ho : leastInductive E o) (N : Numerals E o ν)
    {t X : M} {d : Set ℕ} (ht : ∀ i, E (ν i) t ↔ i ∈ d)
    (hX : Maps E X o o) {x} (dx : Digits E ν X x) :
    TestHolds E o ν d X ↔ ∃ Y, Maps E Y o o ∧ ∃ y,
      Digits E ν Y y ∧ WellFounded (RankSearch.Triggered d x y) := by
  have Z : modelsZF E := fun σ h => A σ (Set.mem_insert_of_mem _ h)
  have compare (y : Baire) (R : M) (r : ∀ a b, graphValue E R a b ↔
      ∃ i j, ν i = a ∧ ν j = b ∧ RankSearch.Triggered d x y i j) :
      minimalProperty E o R ↔ WellFounded (RankSearch.Triggered d x y) := by
    apply reflectsWF Z wf ho N
    intro i j
    rw [r]
    constructor
    · rintro ⟨a,b,e,f,h⟩
      obtain rfl := numInj wf N e
      obtain rfl := numInj wf N f
      exact h
    · exact fun h => ⟨i,j,rfl,rfl,h⟩
  constructor
  · rintro ⟨Y,hY,x',y,dx',dy,R,r,m⟩
    obtain rfl := uniqueDigits wf N hX dx dx'
    exact ⟨Y,hY,y,dy,(compare _ _ r).mp m⟩
  · rintro ⟨Y,hY,y,dy,h⟩
    obtain ⟨R,r⟩ := sectionGraph A wf ho N ht hX hY dx dy
    exact ⟨Y,hY,x,y,dx,dy,R,r,(compare _ _ r).mpr h⟩


open private marks reduceMarks marksWF noPath_iff from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankSearch

/-- The witness digit sequence is retained pointwise in the conversion.
This is essential since arbitrary external real witnesses need not be in M. -/
theorem pointwiseTree (r : Set ℕ) (P : Lightface.Relation 0 2) (h : Pi11 (some r) P) :
    ∃ d, Oracle.turingLE d r ∧ ∀ x y : Baire,
      P Fin.elim0 ![y,x] ↔ WellFounded (RankSearch.Triggered d x y) := by
  obtain ⟨T,recT,e⟩ := (C05_01.trees (some r) _).mp h
  refine ⟨marks T,reduceMarks recT,?_⟩
  intro x y
  rw [← marksWF, noPath_iff,← e]
  exact not_not.symm

/-- Precisely the remaining uniform coding problem, prior to conversion
of the universal real tests into a comparison table. -/
def RealPredicate : Prop :=
  ∀ (p : Bernstein.Test) (r : Set ℕ),
    ∃ P : Lightface.Relation 0 2, Pi11 (some r) P ∧
    ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), SetTheory.models F Core.ZFC →
      WellFounded F → ∀ o, leastInductive F o → ∀ ν, Numerals F o ν →
      ∀ k, setIncl F k o → (∀ n, F (ν n) k ↔ n ∈ r) →
      ∀ G, Interprets F o p k G → ∀ x : Baire,
        (¬ ThinProduct F o G ↔
         ∃ Y, Maps F Y o o ∧ ∃ y, Digits F ν Y y ∧ P Fin.elim0 ![y,x])

theorem normalOfPredicate (compute : D01_13.Expected.computeTable.{u})
    (codes : RealPredicate.{u}) : Expected.normalForm.{u} := by
  intro p r
  obtain ⟨P,hP,code⟩ := codes p r
  obtain ⟨d,hd,test⟩ := pointwiseTree r P hP
  refine ⟨d,hd,?_⟩
  intro N _ F A wf w hw μ hμ k hk bits G hG X hX
  have Z : modelsZF F := fun σ h => A σ (Set.mem_insert_of_mem _ h)
  have e : {n | F (μ n) k} = r := Set.ext bits
  obtain ⟨t,_,ht⟩ := compute F A w hw μ hμ k d (e.symm ▸ hd)
  obtain ⟨x,dx⟩ := readReal Z wf hw hμ hX
  rw [testIff A wf hw hμ ht hX dx,code F A wf w hw μ hμ k hk bits G hG x]
  exact exists_congr fun Y => and_congr_right fun _ =>
    exists_congr fun y => and_congr_right fun _ => test x y

end Effective

namespace Ackermann
open Approx
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M} {ν : ℕ → M}

theorem bitLt {i n : ℕ} (h : n.testBit i = true) : i < n := by
  by_contra! hi
  have k : n < 2^i := hi.trans_lt Nat.lt_two_pow_self
  rw [Nat.testBit_lt_two_pow k] at h
  contradiction

private theorem encodeFinite (s : Set ℕ) (fin : s.Finite) :
    ∃ n : ℕ, ∀ i, n.testBit i = true ↔ i ∈ s := by
  induction s,fin using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨2^a ||| n,?_⟩
    intro i
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,h,Set.mem_insert_iff,eq_comm]

structure Enumeration (E : M → M → Prop) (o : M) (ν : ℕ → M) where
  val : ℕ → M
  mem : ∀ n x, E x (val n) ↔ ∃ i, n.testBit i = true ∧ val i = x
  inj : Function.Injective val
  hf : ∀ n, HF E o (val n)
  onto : ∀ x, HF E o x → ∃ n, val n = x

private theorem build (Z : modelsZF E) (ho : leastInductive E o) :
    ∃ v : ℕ → M, ∀ n x, E x (v n) ↔ ∃ i, n.testBit i = true ∧ v i = x := by
  let B (n : ℕ) (f : ∀ i, i < n → M) :=
    {x | ∃ i, ∃ h : i < n, n.testBit i = true ∧ f i h = x}
  have fin (n f) : (B n f).Finite := by
    apply (Set.finite_range (fun i : Fin n => f i.val i.isLt)).subset
    rintro x ⟨i,h,_,e⟩
    exact ⟨⟨i,h⟩,e⟩
  choose F hF using fun n f => finiteSet Z ho _ (fin n f)
  let v : ℕ → M := Nat.lt_wfRel.wf.fix F
  have eq (n) : v n = F n (fun i _ => v i) := WellFounded.fix_eq _ _ _
  refine ⟨v,?_⟩
  intro n x
  rw [eq n,hF]
  exact ⟨fun ⟨i,_,h,e⟩ => ⟨i,h,e⟩,fun ⟨i,h,e⟩ => ⟨i,bitLt h,h,e⟩⟩

omit [Nonempty M] in
private theorem unique {v : ℕ → M}
    (h : ∀ n x, E x (v n) ↔ ∃ i, n.testBit i = true ∧ v i = x) :
    Function.Injective v := by
  have imp (a b : ℕ) (e : v a = v b) (i : ℕ) (hi : a.testBit i = true) :
      ∃ j, b.testBit j = true ∧ v j = v i := by
    apply (h _ _).mp
    rw [← e]
    exact (h _ _).mpr ⟨i,hi,rfl⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m e
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hi
      obtain ⟨j,hj,e'⟩ := imp n m e i hi
      exact (ih i (bitLt hi) e'.symm).symm ▸ hj
    · intro hi
      obtain ⟨j,hj,e'⟩ := imp m n e.symm i hi
      exact ih j (bitLt hj) e' ▸ hj

private theorem hfValues (wf : WellFounded E) (Z : modelsZF E) (N : Numerals E o ν)
    {v : ℕ → M} (h : ∀ n x, E x (v n) ↔ ∃ i, n.testBit i = true ∧ v i = x)
    (ho : leastInductive E o) (n : ℕ) : HF E o (v n) := by
  let I := Set.Iic n
  have fin : I.Finite := Set.finite_Iic n
  obtain ⟨d,hd⟩ := finiteSet Z ho _ (fin.image v)
  choose P hP using fun i => (pairExists E Z (v i) (ν i)).exists
  obtain ⟨f,hf⟩ := finiteSet Z ho _ (fin.image P)
  have read (x y) : graphValue E f x y ↔ ∃ i ∈ I, v i = x ∧ ν i = y := by
    constructor
    · rintro ⟨z,hz,g⟩
      obtain ⟨i,hi,rfl⟩ := (hf z).mp hz
      exact ⟨i,hi,(pairEquality E Z _ _ _ _ _ _ (hP i) g).mp rfl⟩
    · rintro ⟨i,hi,rfl,rfl⟩
      exact ⟨P i,(hf _).mpr ⟨i,hi,rfl⟩,hP i⟩
  have contains (i) (hi : i ∈ I) : E (ν i) (ν (n+1)) := by
    have le : i ≤ n := hi
    clear hi read hf hd fin I
    induction n,le using Nat.le_induction with
    | base => exact (N.2.1 _ _).mpr (.inr rfl)
    | succ j _ ih => exact (N.2.1 _ _).mpr (.inl ih)
  refine ⟨d,ν (n+1),(hd _).mpr ⟨n,show n ≤ n from le_rfl,rfl⟩,?_,N.2.2 _,f,⟨⟨?_,?_⟩,?_⟩,?_,?_⟩
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := (hd _).mp hx
    obtain ⟨j,hj,rfl⟩ := (h _ _).mp hy
    exact (hd _).mpr ⟨j,(bitLt hj).le.trans hi,rfl⟩
  · intro x
    rw [hd]
    exact ⟨fun ⟨i,hi,e⟩ => ⟨_,(read _ _).mpr ⟨i,hi,e,rfl⟩⟩,fun ⟨y,hy⟩ => by
      obtain ⟨i,hi,e,_⟩ := (read _ _).mp hy
      exact ⟨i,hi,e⟩⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (hd _).mp hx
    refine ⟨ν i,(read _ _).mpr ⟨i,hi,rfl,rfl⟩,?_⟩
    intro y hy
    obtain ⟨j,_,e,rfl⟩ := (read _ _).mp hy
    exact congrArg ν (unique h e)
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := (hf _).mp hz
    exact ⟨v i,(hd _).mpr ⟨i,hi,rfl⟩,ν i,hP i⟩
  · intro x y hy
    obtain ⟨i,hi,_,rfl⟩ := (read _ _).mp hy
    exact contains i hi
  · intro x y z hx hy
    obtain ⟨i,_,rfl,rfl⟩ := (read _ _).mp hx
    obtain ⟨j,_,rfl,e⟩ := (read _ _).mp hy
    exact congrArg v ((numInj wf N e).symm)

theorem enumeration (Z : modelsZF E) (wf : WellFounded E) (ho : leastInductive E o)
    (N : Numerals E o ν) : Nonempty (Enumeration E o ν) := by
  classical
  obtain ⟨v,h⟩ := build Z ho
  refine ⟨v,h,unique h,hfValues wf Z N h ho,?_⟩
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro hx
    have fin := hfFinite Z wf ho hx
    obtain ⟨d,n,xd,tr,hn,inj⟩ := hx
    choose c hc using fun i hi => ih i hi ⟨d,n,tr x xd i hi,tr,hn,inj⟩
    let C := fun i => if hi : E i x then c i hi else 0
    have e (i) (hi : E i x) : v (C i) = i := by
      simpa only [C,dite_eq_left hi] using hc i hi
    obtain ⟨a,ha⟩ := encodeFinite _ (fin.image C)
    refine ⟨a,(extensionalitySemantics E).mp (Z _ (by simp [memZF])) _ _ ?_⟩
    intro i
    rw [h]
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨z,hz,rfl⟩ := (ha j).mp hj
      rw [e z hz]
      exact hz
    · intro hi
      exact ⟨C i,(ha _).mpr ⟨i,hi,rfl⟩,e i hi⟩


/-- Zero is reserved for the initial value omega, while positive codes
are shifted Ackermann numbers. -/
def number (n : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun _ a => a + 2^a) n + 1

def decodeNat (i : ℕ) := Nat.findGreatest (fun j => number j = i) i

theorem number_step (i) : number (i+1) = number i + 2^(number i - 1) := by
  simp only [number,Nat.add_sub_cancel]
  exact Nat.add_right_comm _ _ _

theorem numberMono : StrictMono number :=
  strictMono_nat_of_lt_succ fun n => by rw [number_step]; exact Nat.lt_add_of_pos_right (by positivity)

theorem decodeNumber (n) : decodeNat (number n) = n := by
  apply Nat.findGreatest_eq_iff.mpr
  exact ⟨numberMono.id_le n,fun _ => rfl,fun _ h _ => (numberMono h).ne'⟩

def isNum (i : ℕ) := number (decodeNat i) = i
def member (i j : ℕ) := (j = 0 ∧ isNum i) ∨
  (i ≠ 0 ∧ j ≠ 0 ∧ (j-1).testBit (i-1) = true)

def interpret (v : Enumeration E o ν) : ℕ → M
  | 0 => o
  | i+1 => v.val i

private theorem omegaNotHF (Z : modelsZF E) (wf : WellFounded E) (ho : leastInductive E o)
    (N : Numerals E o ν) : ¬ HF E o o := by
  intro h
  exact (Set.infinite_range_of_injective (numInj wf N))
    ((hfFinite Z wf ho h).subset (by rintro i ⟨n,rfl⟩; exact N.2.2 n))

variable (Z : modelsZF E) (wf : WellFounded E) (ho : leastInductive E o)
    (N : Numerals E o ν) (v : Enumeration E o ν)

include Z wf ho N in
theorem interpretInj : Function.Injective (interpret v) := by
  rintro (_|i) (_|j) h
  · rfl
  · exact (omegaNotHF Z wf ho N ((congrArg (HF E o) (show o = v.val j from h)).mpr (v.hf j))).elim
  · exact (omegaNotHF Z wf ho N ((congrArg (HF E o) (show v.val i = o from h)).mp (v.hf i))).elim
  · exact congrArg Nat.succ (v.inj h)

include Z N in
theorem numberCorrect (n : ℕ) : interpret v (number n) = ν n := by
  let c (i : ℕ) := number i - 1
  have eq (i) : number i = c i + 1 := by simp [c,number]
  rw [eq]
  change v.val (c n) = _
  induction n with
  | zero =>
    apply (extensionalitySemantics E).mp (Z _ (by simp [memZF]))
    intro x
    rw [v.mem]
    exact iff_of_false (by rintro ⟨i,h,_⟩; exact (Nat.not_lt_zero i) (bitLt h)) (N.1 x)
  | succ n ih =>
    have step : c (n+1) = c n ||| 2^(c n) := by
      rw [Nat.or_two_pow_eq_add_of_lt Nat.lt_two_pow_self]
      change number (n+1) - 1 = _
      rw [number_step,eq n]
      simp only [Nat.add_sub_cancel, Nat.add_right_comm (c n) 1]
    apply (extensionalitySemantics E).mp (Z _ (by simp [memZF]))
    intro x
    rw [step,v.mem,N.2.1,← ih,v.mem]
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨i,(h|rfl),e⟩
      · exact .inl ⟨i,h,e⟩
      · exact .inr e.symm
    · rintro (⟨i,h,e⟩|rfl)
      · exact ⟨i,.inl h,e⟩
      · exact ⟨_,.inr rfl,rfl⟩

include Z wf ho N in
theorem numCorrect (i) : E (interpret v i) o ↔ isNum i := by
  constructor
  · intro h
    obtain ⟨n,e⟩ := numOnto Z wf ho N _ h
    have eq := interpretInj Z wf ho N v ((numberCorrect Z N v n).trans e)
    rw [← eq,isNum,decodeNumber]
  · intro h
    rw [← (show number (decodeNat i) = i from h),numberCorrect Z N v]
    exact N.2.2 _

include Z wf ho N in
theorem memCorrect (i j) : E (interpret v i) (interpret v j) ↔ member i j := by
  cases j with
  | zero => simpa [member,interpret] using numCorrect Z wf ho N v i
  | succ j =>
    cases i with
    | zero =>
      simp only [member,Nat.succ_ne_zero,false_and,ne_eq,not_true_eq_false,false_or]
      apply iff_false_intro
      intro h
      obtain ⟨l,_,hl⟩ := (v.mem j o).mp h
      exact omegaNotHF Z wf ho N ((congrArg (HF E o) hl).mp (v.hf l))
    | succ i =>
      simp only [member,Nat.succ_ne_zero,false_and,ne_eq,not_false_eq_true,false_or,
        Nat.add_sub_cancel,true_and,interpret,v.mem,v.inj.eq_iff,exists_eq_right]

def holds (B : Bits ℕ) (s : ℕ → ℕ) : Bernstein.Test → Prop
  | .eq i j => s i = s j
  | .mem i j => member (s i) (s j)
  | .bit b i j => isNum (s i) ∧ isNum (s j) ∧ B b (decodeNat (s i)) (decodeNat (s j))
  | .neg p => ¬ holds B s p
  | .conj p q => holds B s p ∧ holds B s q
  | .ex p => ∃ n : ℕ, holds B (Test.push s (n+1)) p

include Z wf ho N in
theorem holdsCorrect {U : Bits M} {B : Bits ℕ}
    (bits : ∀ b i j, U b (ν i) (ν j) ↔ B b i j) (s : ℕ → ℕ) (p : Test) :
    Test.holds E o U (interpret v ∘ s) p ↔ holds B s p := by
  induction p generalizing s with
  | eq i j => exact (interpretInj Z wf ho N v).eq_iff
  | mem i j => exact memCorrect Z wf ho N v _ _
  | bit b i j =>
    simp only [Test.holds,holds,Function.comp_apply,numCorrect Z wf ho N v]
    apply and_congr_right
    intro hi
    apply and_congr_right
    intro hj
    have e (i) (h : isNum i) : interpret v i = ν (decodeNat i) :=
      (congrArg (interpret v) h).symm.trans (numberCorrect Z N v _)
    rw [e _ hi,e _ hj,bits]
  | neg p ih => exact not_congr (ih s)
  | conj p q ih jh => exact and_congr (ih s) (jh s)
  | ex p ih =>
    have e (n) : interpret v ∘ Test.push s (n+1) =
        Test.push (interpret v ∘ s) (v.val n) := by
      funext i
      cases i <;> rfl
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨n,rfl⟩ := v.onto x hx
      exact ⟨n,(ih _).mp (by rw [e]; exact h)⟩
    · rintro ⟨n,h⟩
      have a := (ih _).mpr h
      rw [e] at a
      exact ⟨_,v.hf n,a⟩

def predicates (r : Set ℕ) (b : Digit → Bool) (y : Set ℕ) : Bits ℕ :=
  ![fun i _ => i ∈ r, fun i _ => b (.inl i) = true,
    fun i j => b (.inr (0,i,j)) = true, fun i j => b (.inr (1,i,j)) = true,
    fun i j => b (.inr (2,i,j)) = true, fun i j => b (.inr (3,i,j)) = true,
    fun i _ => i ∈ y]

def sectionSet (p : Test) (r : Set ℕ) : Set (Digit → Bool) :=
  {b | ∀ y, holds (predicates r b y) (fun _ => 0) p}

def represents (E : M → M → Prop) (ν : ℕ → M) (x d f g a : M) (b : Digit → Bool) :=
  (∀ i, E (ν i) x ↔ b (.inl i) = true) ∧
  (∀ i j, graphValue E d (ν i) (ν j) ↔ b (.inr (0,i,j)) = true) ∧
  (∀ i j, graphValue E f (ν i) (ν j) ↔ b (.inr (1,i,j)) = true) ∧
  (∀ i j, graphValue E g (ν i) (ν j) ↔ b (.inr (2,i,j)) = true) ∧
  (∀ i j, graphValue E a (ν i) (ν j) ↔ b (.inr (3,i,j)) = true)

include wf ho N in
theorem matrixIff (A : SetTheory.models E Core.ZFC) (p : Test)
    {r : Set ℕ} {b : Digit → Bool} {k x d f g a : M} (hk : ∀ i, E (ν i) k ↔ i ∈ r)
    (hb : represents E ν x d f g a b) :
    Matrix E o p k x d f g a ↔ b ∈ sectionSet p r := by
  have w : modelsZF E := fun σ h => A σ (Set.mem_insert_of_mem _ h)
  obtain ⟨v⟩ := enumeration w wf ho N
  have conv (Y : Set M) (y : Set ℕ) (hy : ∀ i, ν i ∈ Y ↔ i ∈ y) :
      Test.holds E o (useY (Test.oracles E k x d f g a o) Y) (fun _ => o) p ↔
        holds (predicates r b y) (fun _ => 0) p := by
    refine holdsCorrect w wf ho N v ?_ (fun _ => 0) p
    intro l i j
    fin_cases l
    · exact hk i
    · exact hb.1 i
    · exact hb.2.1 i j
    · exact hb.2.2.1 i j
    · exact hb.2.2.2.1 i j
    · exact hb.2.2.2.2 i j
    · exact hy i
  constructor
  · intro h y
    exact (conv (ν '' y) y (fun _ => (numInj wf N).mem_set_image)).mp
      (allReals A wf ho p k x d f g a h _)
  · intro h y _
    have t := (conv {i | E i y} {n | E (ν n) y} (fun _ => Iff.rfl)).mpr (h _)
    have e : useY (Test.oracles E k x d f g a o) {i | E i y} = Test.oracles E k x d f g a y := by
      funext j i l
      fin_cases j <;> rfl
    rw [e] at t
    exact t

open Primrec in
theorem powPR : Primrec (fun n : ℕ => 2^n) := by
  have h : Primrec (Nat.rec (motive := fun _ => ℕ) 1 (fun _ a => a * 2)) :=
    nat_rec₁ 1 (nat_mul.comp snd (.const 2))
  apply h.of_eq
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ,← ih]

open Primrec in
theorem numberPR : Primrec number :=
  succ.comp (nat_rec₁ 0 (nat_add.comp snd (powPR.comp snd)))

open Primrec in
theorem decodePR : Primrec decodeNat :=
  nat_findGreatest .id (Primrec.eq.comp (numberPR.comp snd) fst)

open Primrec in
theorem isNumPR : PrimrecPred isNum :=
  Primrec.eq.comp (numberPR.comp decodePR) .id

open Primrec in
theorem memberPR : PrimrecRel member := by
  have i := nat_sub.comp (fst : Primrec (Prod.fst : ℕ × ℕ → ℕ)) (.const 1)
  have j := nat_sub.comp (snd : Primrec (Prod.snd : ℕ × ℕ → ℕ)) (.const 1)
  have h := Primrec.eq.comp (nat_mod.comp (nat_div.comp j (powPR.comp i)) (.const 2)) (.const 1)
  have z := Primrec.eq.comp (fst : Primrec (Prod.fst : ℕ × ℕ → ℕ)) (.const 0)
  have w := Primrec.eq.comp (snd : Primrec (Prod.snd : ℕ × ℕ → ℕ)) (.const 0)
  unfold PrimrecRel member
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  exact (w.and (isNumPR.comp fst)).or (z.not.and (w.not.and h))
end Ackermann

namespace Effective
open C05_01 Lightface Coding

/-- Read a binary input from a natural sequence. -/
def binary (x : Baire) : Cantor := fun i => decide (x i ≠ 0)

theorem binaryOnto : Function.Surjective binary := by
  intro b
  refine ⟨fun i => (b i).toNat,funext fun i => ?_⟩
  cases h : b i <;> simp [binary,h]

private def revCode (x : Baire) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => Nat.pair ((binary x (n - (i+1))).toNat) (revCode x n i)

private theorem revEq (x : Baire) (n i : ℕ) (h : i ≤ n) :
    revCode x n i = word i (fun j => binary x (n-i+j.val)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [revCode,word,ih (by omega)]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 2
    funext j
    congr 1
    omega

section Programs
variable {α : Type} {D : Env α} {x y : α → Baire} {i j : α → ℕ}

private theorem binaryC (h : C D i) :
    C D (fun a => (decide (i a ≠ 0)).toNat) := by
  apply (h.pick (.const _ 0) (.const _ 1)).eq
  intro a
  by_cases e : i a = 0 <;> simp [e]

private theorem wordC (hx : RC D x) (hn : C D i) :
    C D (fun a => word (i a) (fun j => binary (x a) j.val)) := by
  let v := fun a => revCode (x a) (i a)
  suffices h : C D (fun a => v a (i a)) by
    apply h.eq
    intro a
    simp only [v,revEq _ _ _ le_rfl,Nat.sub_self,Nat.zero_add]
  apply hn.iter (v := v) (C.const _ 0)
  have hd : C (D.loop v) (fun a => D.d a.1) := (C.input (D.loop v)).left.eq fun a => by simp [Env.loop]
  have n := hn.pull (D := D.loop v) Prod.fst (fun _ => rfl) hd
  have k : C (D.loop v) Prod.snd := (C.input (D.loop v)).right.left.eq fun a => by simp [Env.loop]
  have t : C (D.loop v) (fun a => v a.1 a.2) := (C.input (D.loop v)).right.right.eq fun a => by simp [Env.loop]
  have b := (hx.pull (D := D.loop v) Prod.fst (fun _ => rfl) hd).atIndex
    (n.bin (k.map Primrec.succ) Primrec.nat_sub)
  exact (binaryC b).bin t Primrec₂.natPair

def answer (y x : Baire) (i : ℕ) : Bool :=
  let n := y (Nat.pair i 0)
  decide (y (Nat.pair i (word n (fun j => binary x j.val) + 1)) ≠ 0)

private theorem answerC (hy : RC D y) (hx : RC D x) (hi : C D i) :
    C D (fun a => (answer (y a) (x a) (i a)).toNat) := by
  have n := hy.atIndex (hi.bin (C.const _ 0) Primrec₂.natPair)
  exact binaryC (hy.atIndex (hi.bin ((wordC hx n).map Primrec.succ) Primrec₂.natPair))

private theorem bitTest (hy : RC D y) (hx : RC D x) (hi : C D i) :
    C05_02.Test D (fun a => answer (y a) (x a) (i a) = true) := by
  apply (C05_02.eqTest (answerC hy hx hi) (.const _ 1)).eq
  intro a
  exact truthEq (by simp)

private theorem relTest (hy : RC D y) (hx : RC D x) (b : Fin 4) (hi : C D i) (hj : C D j) :
    C05_02.Test D (fun a => read (decode (y a)) (binary (x a)) (.inr (b,i a,j a)) = true) :=
  bitTest hy hx ((C.const D (b.val+1)).bin (hi.bin hj Primrec₂.natPair) Primrec₂.natPair)
end Programs

open private evenBit from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
private theorem oracleBit (r : Set ℕ) {m t : ℕ} {i : Numbers m × Reals t → ℕ}
    (h : C (ctx (some r) m t) i) : C05_02.Test (ctx (some r) m t) (fun a => i a ∈ r) := by
  apply (h.map Primrec.nat_double).query.eq
  intro a
  simp only [ctx,inputOracle,Oracle.characteristic,evenBit]
  simp [C05_01.truth,Oracle.characteristic,Oracle.bit,oracle]
  congr 1

private def inputBits (r : Set ℕ) (w : Reals 3) : Approx.Bits ℕ :=
  Ackermann.predicates r (read (decode (w 1)) (binary (column (w 0) 0)))
    {i | column (w 0) 1 i ≠ 0}

private theorem bitsC (r : Set ℕ) {m : ℕ} (b : Fin 7)
    {i j : Numbers m × Reals 3 → ℕ}
    (hi : C (ctx (some r) m 3) i) (hj : C (ctx (some r) m 3) j) :
    C05_02.Test (ctx (some r) m 3) (fun a => inputBits r a.2 b (i a) (j a)) := by
  have hy := parts (some r) m 3 1
  have hx := rcColumn (parts (some r) m 3 0) (C.const _ 0)
  fin_cases b
  · exact oracleBit r hi
  · exact bitTest hy hx ((C.const _ 0).bin hi Primrec₂.natPair)
  · exact relTest hy hx 0 hi hj
  · exact relTest hy hx 1 hi hj
  · exact relTest hy hx 2 hi hj
  · exact relTest hy hx 3 hi hj
  · exact C.not (C05_02.eqTest ((rcColumn (parts (some r) m 3 0) (C.const _ 1)).atIndex hi)
      (C.const _ 0))

private theorem arithmetic (r : Set ℕ) (p : Bernstein.Test) {m : ℕ}
    (s : Numbers m × Reals 3 → ℕ → ℕ) (hs : ∀ j, C (ctx (some r) m 3) (fun a => s a j)) :
    Arithmetic (m := m) (r := 3) (some r)
      (fun a x => Ackermann.holds (inputBits r x) (s (a,x)) p) := by
  induction p generalizing m with
  | eq i j => exact C05_02.testArith (C05_02.eqTest (hs i) (hs j))
  | mem i j =>
    apply C05_02.testArith
    exact (hs i).bin (hs j) (u := fun i j => C05_01.truth (Ackermann.member i j)) (truthPR Ackermann.memberPR)
  | bit b i j =>
    apply C05_02.testArith
    exact C.and ((hs i).map (truthPR Ackermann.isNumPR))
      (C.and ((hs j).map (truthPR Ackermann.isNumPR))
        (bitsC r b ((hs i).map Ackermann.decodePR) ((hs j).map Ackermann.decodePR)))
  | neg p ih => exact Arith.neg (ih s hs)
  | conj p q ih jh => exact Arith.conj (ih s hs) (jh s hs)
  | ex p ih =>
    let u := fun a : Numbers (m+1) × Reals 3 => (Fin.tail a.1,a.2)
    obtain ⟨j,k⟩ := headTail (some r) m 3
    have h := ih (m := m+1) (fun a => Bernstein.Test.push (s (u a)) (a.1 0 + 1)) (by
      rintro (_|i)
      · exact j.map Primrec.succ
      · exact (hs i).pull u (fun _ => rfl) k)
    simpa only [u,Fin.cons_zero,Fin.tail_cons,Arithmetic,Ackermann.holds] using Arith.ex h


def Valid (p : Bernstein.Test) (r : Set ℕ) (y : Baire) : Prop :=
  (∀ x, read (decode y) x ∈ Ackermann.sectionSet p r) ∧ Function.Injective (read (decode y))

private def membership (p : Bernstein.Test) (r : Set ℕ) (w : Reals 3) :=
  Ackermann.holds (inputBits r w) (fun _ => 0) p

private theorem membershipIff (p : Bernstein.Test) (r : Set ℕ) (w : Reals 2) :
    (∀ x, read (decode (w 0)) x ∈ Ackermann.sectionSet p r) ↔
      ∀ u : Baire, membership p r (Fin.cons u w) := by
  classical
  constructor
  · intro h u
    exact h (binary (column u 0)) {i | column u 1 i ≠ 0}
  · intro h x t
    obtain ⟨b,rfl⟩ := binaryOnto x
    let c : Baire := fun i => if i ∈ t then 1 else 0
    let u := bundle (fun j => if j = 0 then b else c)
    have ht : {i | c i ≠ 0} = t := by ext i; simp [c]
    have e := h u
    change Ackermann.holds
      (Ackermann.predicates r (read (decode (w 0)) (binary (column u 0)))
        {i | column u 1 i ≠ 0}) (fun _ => 0) p at e
    simpa only [u,unbundle,ite_true,one_ne_zero,ite_false,ht] using e

private def address (i : ℕ) := Nat.pair (i.unpair.1 % 5) i.unpair.2

private theorem addressPR : Primrec address :=
  Primrec₂.natPair.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair) (.const 5))
    (Primrec.snd.comp Primrec.unpair)

private theorem addressIndex (b : Digit) : address (index b) = index b := by
  rcases b with n|⟨a,i,j⟩
  · simp [address,index]
  · simp only [address,index,Nat.unpair_pair,Nat.mod_eq_of_lt (show a.val + 1 < 5 by omega)]

private theorem addressRange (i : ℕ) : ∃ b, index b = address i := by
  unfold address
  generalize h : i.unpair.1 % 5 = a
  cases a with
  | zero => exact ⟨.inl i.unpair.2,rfl⟩
  | succ a =>
    refine ⟨.inr (⟨a,by omega⟩,i.unpair.2.unpair),?_⟩
    simp only [index,Nat.pair_unpair]

private def sameOut (w : Reals 3) (i : ℕ) :=
  (answer (w 1) (column (w 0) 0) (address i)).toNat =
    (answer (w 1) (column (w 0) 1) (address i)).toNat

private def sameIn (w : Reals 3) (i : ℕ) :=
  (binary (column (w 0) 0) i).toNat = (binary (column (w 0) 1) i).toNat

private def injectiveTest (w : Reals 3) := (∀ i, sameOut w i) → ∀ i, sameIn w i

private theorem boolInj : Function.Injective Bool.toNat := by decide
private theorem injectiveIff (w : Reals 2) : Function.Injective (read (decode (w 0))) ↔
    ∀ u : Baire, injectiveTest (Fin.cons u w) := by
  have out (u : Baire) : (∀ i, sameOut (Fin.cons u w) i) ↔
      read (decode (w 0)) (binary (column u 0)) = read (decode (w 0)) (binary (column u 1)) := by
    constructor
    · intro h
      funext b
      have l := h (index b)
      unfold sameOut at l
      rw [addressIndex] at l
      exact boolInj l
    · intro h i
      obtain ⟨b,hb⟩ := addressRange i
      unfold sameOut
      rw [← hb]
      exact congrArg Bool.toNat (congrFun h b)
  have inp (u : Baire) : (∀ i, sameIn (Fin.cons u w) i) ↔
      binary (column u 0) = binary (column u 1) :=
    ⟨fun h => funext fun i => boolInj (h i),
      fun h i => congrArg Bool.toNat (congrFun h i)⟩
  constructor
  · exact fun h u e => (inp u).mpr (h ((out u).mp e))
  · intro h x z
    obtain ⟨a,rfl⟩ := binaryOnto x
    obtain ⟨b,rfl⟩ := binaryOnto z
    let u := bundle (fun j => if j = 0 then a else b)
    have k := fun e => (inp u).mp (h u ((out u).mpr e))
    simpa only [u,unbundle,ite_true,one_ne_zero,ite_false] using k

private theorem injArith (z : Base) :
    Arithmetic (m := 0) (r := 3) z (fun _ w => injectiveTest w) := by
  have n := (headTail z 0 3).1
  have y := parts z 1 3 1
  have x := rcColumn (parts z 1 3 0) (.const _ 0)
  have b := rcColumn (parts z 1 3 0) (.const _ 1)
  have hout : Arithmetic (m := 1) (r := 3) z (fun a w => sameOut w (a 0)) :=
    C05_02.testArith (C05_02.eqTest (answerC y x (n.map addressPR))
      (answerC y b (n.map addressPR)))
  have hin : Arithmetic (m := 1) (r := 3) z (fun a w => sameIn w (a 0)) :=
    C05_02.testArith (C05_02.eqTest (binaryC (x.atIndex n)) (binaryC (b.atIndex n)))
  simpa only [Arithmetic,Fin.cons_zero,not_and,not_not,injectiveTest] using
    Arith.neg (Arith.conj (allArith hout) (Arith.neg (allArith hin)))

theorem validPi (r : Set ℕ) (p : Bernstein.Test) :
    Pi11 (m := 0) (r := 2) (some r) (fun _ w => Valid p r (w 0)) := by
  have hm : Arithmetic (m := 0) (r := 3) (some r) (fun _ w => membership p r w) :=
    arithmetic r p (fun _ _ => 0) (fun _ => C.const _ 0)
  refine ⟨_,Arith.neg (Arith.conj hm (injArith (some r))),?_⟩
  intro a w
  change (¬ Valid p r (w 0)) ↔ ∃ u, ¬ (membership p r (Fin.cons u w) ∧ injectiveTest (Fin.cons u w))
  rw [Valid,membershipIff,injectiveIff,← forall_and,not_forall]

end Effective

namespace InternalMap
open Approx Effective Coding Bernstein.Trees Codes
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M} {ν : ℕ → M}

structure Context (E : M → M → Prop) [Nonempty M] (o : M) (ν : ℕ → M) : Prop where
  Z : modelsZF E
  wf : WellFounded E
  ho : leastInductive E o
  N : Numerals E o ν

noncomputable def bits (E : M → M → Prop) (ν : ℕ → M) (x : M) : Cantor := by
  classical
  exact fun i => decide (E (ν i) x)

omit [Nonempty M] in
@[simp] theorem bits_eq (x : M) (i) : bits E ν x i = true ↔ E (ν i) x := by
  classical
  exact decide_eq_true_iff

variable (C : Context E o ν)
include C
theorem pairNum (i j : ℕ) (z : M) :
    PairN E o (ν i) (ν j) z ↔ z = ν (Nat.pair i j) := by
  obtain ⟨D,h,rep,_⟩ := canonicalWorks C.Z C.ho
  have e := machineNums C.Z C.N h
  rw [← e,← e,← e,← h.standardPair]
  exact rep .pair (D.ops.num i) (D.ops.num j) (D.ops.num i) z

theorem ltNum (i j : ℕ) : E (ν i) (ν j) ↔ i < j := by
  induction j with
  | zero => exact iff_of_false (C.N.1 _) (Nat.not_lt_zero _)
  | succ j ih =>
    rw [C.N.2.1,ih,(numInj C.wf C.N).eq_iff]
    omega

theorem atNum (x) (h : E x o) : ∃ n, ν n = x := numOnto C.Z C.wf C.ho C.N x h

theorem nearby (x y : M) (n : ℕ) : Nearby E x y (ν n) ↔
    ∀ i < n, bits E ν x i = bits E ν y i := by
  constructor
  · intro h i hi
    exact Bool.eq_iff_iff.mpr ((bits_eq _ _).trans
      ((h _ ((ltNum C _ _).mpr hi)).trans (bits_eq _ _).symm))
  · intro h i hi
    obtain ⟨j,rfl⟩ := atNum C i ((omegaOrder E C.Z o C.ho).1 _ (C.N.2.2 n) _ hi)
    rw [← bits_eq (E := E) (ν := ν),← bits_eq (E := E) (ν := ν),h j ((ltNum C _ _).mp hi)]

theorem dense (x : Cantor) (n : ℕ) :
    ∃ X, setIncl E X o ∧ ∀ i < n, bits E ν X i = x i := by
  let B := {i | i < n ∧ x i = true}
  have fin : B.Finite := (Set.finite_Iio n).subset (fun _ h => h.1)
  obtain ⟨X,hX⟩ := finiteSet C.Z C.ho _ (fin.image ν)
  refine ⟨X,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := (hX i).mp hi
    exact C.N.2.2 j
  · intro i hi
    rw [Bool.eq_iff_iff,bits_eq,hX,(numInj C.wf C.N).mem_set_image]
    exact and_iff_right hi

omit C
local macro "deriveMap" : tactic => `(tactic|
  (repeat' first
    | with_reducible apply Reflection.D.and
    | with_reducible apply Reflection.D.ex
    | with_reducible apply Reflection.D.all
    | with_reducible apply Reflection.D.neg
    | with_reducible apply Reflection.D.imp
    | with_reducible apply Reflection.D.mem
    | with_reducible apply eqD
    | with_reducible apply nextD
    | with_reducible apply Reflection.graphD
    | with_reducible apply pairD

    | with_reducible apply inclD
    | dsimp only [Function.comp_apply]))

section Syntax
variable (E : M → M → Prop) (o : M)

def Trace (z u X n W : M) :=
  ∀ i a, graphValue E W i a →
    (i = n → a = z) ∧
    (E i n → ∃ j b, Next E i j ∧ graphValue E W j b ∧
      (E i X → PairN E o u b a) ∧ (¬ E i X → PairN E o z b a))

def PrefixCode (z u X n w : M) :=
  ∃ W, graphValue E W z w ∧ Trace E o z u X n W

def Output (z u Y X i : M) :=
  ∃ t n w w' q a, PairN E o i z t ∧ graphValue E Y t n ∧
    PrefixCode E o z u X n w ∧ Next E w w' ∧ PairN E o i w' q ∧
    graphValue E Y q a ∧ ¬ a = z

open private pairNReal pairNForm from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.RankSearch
variable {α : Type}
theorem pairNumD (o i j k : α) : Reflection.D E (fun s => PairN E (s o) (s i) (s j) (s k)) := by
  refine ⟨Fin 4,inferInstance,pairNForm 0 1 2 3,![.inl o,.inl i,.inl j,.inl k],fun s => ?_⟩
  exact pairNReal (Sum.elim s id ∘ ![.inl o,.inl i,.inl j,.inl k]) 0 1 2 3

set_option maxHeartbeats 1000000 in
theorem prefixCodeD (o z u X n w : α) : Reflection.D E
    (fun s => PrefixCode E (s o) (s z) (s u) (s X) (s n) (s w)) := by
  unfold PrefixCode Trace
  deriveMap
  all_goals apply pairNumD

set_option maxHeartbeats 1000000 in
theorem outputD (o z u Y X i : α) : Reflection.D E
    (fun s => Output E (s o) (s z) (s u) (s Y) (s X) (s i)) := by
  unfold Output
  deriveMap
  all_goals first | apply prefixCodeD | apply pairNumD
end Syntax

def suffixWord (x : Cantor) (n i : ℕ) :=
  word (n-i) (fun j => x (i+j.val))

private theorem suffixStep (x : Cantor) {n i : ℕ} (h : i < n) :
    suffixWord x n i = Nat.pair (x i).toNat (suffixWord x n (i+1)) := by
  unfold suffixWord
  generalize e : n-i = m
  cases m with
  | zero => omega
  | succ m =>
    rw [show n - (i+1) = m by omega,word]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 2
    funext j
    congr 1
    omega

open private nextEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega

include C
theorem prefixCorrect (X w : M) (n : ℕ) :
    PrefixCode E o (ν 0) (ν 1) X (ν n) w ↔
      w = ν (word n (fun j => bits E ν X j.val)) := by
  let x := bits E ν X
  let b := suffixWord x n
  have init : b 0 = word n (fun j => bits E ν X j.val) := by simp [b,suffixWord,x]
  have last : b n = 0 := by unfold b suffixWord; rw [Nat.sub_self]; rfl
  have step (i) (h : i < n) (a : M) :
      ((E (ν i) X → PairN E o (ν 1) (ν (b (i+1))) a) ∧
       (¬ E (ν i) X → PairN E o (ν 0) (ν (b (i+1))) a)) ↔ a = ν (b i) := by
    have e : b i = Nat.pair (x i).toNat (b (i+1)) := suffixStep x h
    rw [pairNum C,pairNum C,e,← bits_eq (E := E) (ν := ν)]
    change ((x i = true → _) ∧ (¬ x i = true → _)) ↔ _
    cases x i <;> simp
  rw [← init]
  constructor
  · rintro ⟨W,hW,tr⟩
    have aux (l i) (hi : i+l = n) (a) (ha : graphValue E W (ν i) a) : a = ν (b i) := by
      induction l generalizing i a with
      | zero =>
        rw [Nat.add_zero] at hi
        rw [(tr _ _ ha).1 (congrArg ν hi),hi,last]
      | succ l ih =>
        have lt : i < n := by omega
        obtain ⟨j,c,s,v,p⟩ := (tr _ _ ha).2 ((ltNum C _ _).mpr lt)
        have eq := nextEq C.Z s (C.N.2.1 i)
        subst j
        rw [ih (i+1) (by omega) c v] at p
        exact (step i lt a).mp p
    exact aux n 0 (by omega) w hW
  · rintro rfl
    choose P hP using fun i => (pairExists E C.Z (ν i) (ν (b i))).exists
    obtain ⟨W,hW⟩ := finiteSet C.Z C.ho _ ((Set.finite_Iic n).image P)
    have val (i) (hi : i ≤ n) : graphValue E W (ν i) (ν (b i)) :=
      ⟨P i,(hW _).mpr ⟨i,hi,rfl⟩,hP i⟩
    refine ⟨W,val 0 (Nat.zero_le _),?_⟩
    rintro i a ⟨z,hz,h⟩
    obtain ⟨m,hm,rfl⟩ := (hW z).mp hz
    obtain ⟨rfl,rfl⟩ := (pairEquality E C.Z _ _ _ _ _ _ h (hP m)).mp rfl
    constructor
    · intro e
      rw [numInj C.wf C.N e,last]
    · intro lt
      have l := (ltNum C _ _).mp lt
      exact ⟨_,_,C.N.2.1 m,val _ l,(step m l _).mpr rfl⟩

theorem outputCorrect {Y : M} {y : Baire} (hY : Maps E Y o o) (dy : Digits E ν Y y)
    (X : M) (i : ℕ) :
    Output E o (ν 0) (ν 1) Y X (ν i) ↔
      answer y (fun n => (bits E ν X n).toNat) i = true := by
  let n := y (Nat.pair i 0)
  let w := word n (fun j => bits E ν X j.val)
  let q := Nat.pair i (w+1)
  have e : binary (fun j => (bits E ν X j).toNat) = bits E ν X := by
    funext j
    simp [binary]
  unfold answer
  rw [e,decide_eq_true_eq]
  change _ ↔ y q ≠ 0
  constructor
  · rintro ⟨t,m,b,b',c,a,h,v,hb,s,g,l,ne⟩
    obtain rfl := (pairNum C _ _ _).mp h
    have mEq : m = ν n := (hY.1.1.2 _ (C.N.2.2 _)).unique v (dy _)
    subst m
    have beq : b = ν w := (prefixCorrect C _ _ _).mp hb
    subst b
    have beq := nextEq C.Z s (C.N.2.1 w)
    subst b'
    have ceq : c = ν q := (pairNum C _ _ _).mp g
    subst c
    have aeq := (hY.1.1.2 _ (C.N.2.2 q)).unique l (dy q)
    exact fun h => ne (aeq.trans (congrArg ν h))
  · intro h
    exact ⟨_,_,ν w,_,_,_,(pairNum C i 0 _).mpr rfl,dy _,
      (prefixCorrect C X _ n).mpr rfl,C.N.2.1 w,(pairNum C i (w+1) _).mpr rfl,dy q,
      fun e => h (numInj C.wf C.N e)⟩

omit C
open private power from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private graphOf relationOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
theorem graphBuild (Z : modelsZF E) (A : M) {P : M → M → Prop} (defP : Reflection.Def₂ E P)
    (tot : ∀ x, E x A → ∃! y, P x y) :
    ∃ f, graphOn E f A ∧ ∀ x y, graphValue E f x y ↔ E x A ∧ P x y := by
  obtain ⟨_,p,v,r⟩ := Reflection.D.binary (R := P) (defP true false)
  exact graphOf Z A P _ _ r tot

theorem pairUnique (Z : modelsZF E) {x y z z' : M} (a : kuratowski E x y z)
    (b : kuratowski E x y z') : z = z' := (pairExists E Z x y).unique a b

theorem packExists (Z : modelsZF E) (d f g a : M) : ∃! z, Pack E d f g a z := by
  obtain ⟨u,h,_⟩ := pairExists E Z d f
  obtain ⟨v,j,_⟩ := pairExists E Z g a
  obtain ⟨z,k,_⟩ := pairExists E Z u v
  refine ⟨z,⟨u,v,h,j,k⟩,?_⟩
  rintro z' ⟨i,l,p,q,t⟩
  rw [pairUnique Z p h,pairUnique Z q j] at t
  exact pairUnique Z t k

theorem packInj (Z : modelsZF E) {d f g a d' f' g' a' z : M} (h : Pack E d f g a z)
    (k : Pack E d' f' g' a' z) : d = d' ∧ f = f' ∧ g = g' ∧ a = a' := by
  obtain ⟨u,v,h1,h2,h3⟩ := h
  obtain ⟨i,j,k1,k2,k3⟩ := k
  obtain ⟨e,t⟩ := (pairEquality E Z _ _ _ _ _ _ h3 k3).mp rfl
  exact ⟨((pairEquality E Z _ _ _ _ _ _ h1 k1).mp e).1,
    ((pairEquality E Z _ _ _ _ _ _ h1 k1).mp e).2,(pairEquality E Z _ _ _ _ _ _ h2 k2).mp t⟩

theorem binaryExt (Z : modelsZF E) {a b : M} (ha : Binary E o a) (hb : Binary E o b)
    (e : ∀ i j, E i o → E j o → (graphValue E a i j ↔ graphValue E b i j)) : a = b := by
  apply (extensionalitySemantics E).mp (Z _ (by simp [memZF]))
  intro z
  constructor
  · intro hz
    obtain ⟨i,j,hi,hj,h⟩ := ha z hz
    obtain ⟨w,hw,k⟩ := (e i j hi hj).mp ⟨z,hz,h⟩
    exact pairUnique Z k h ▸ hw
  · intro hz
    obtain ⟨i,j,hi,hj,h⟩ := hb z hz
    obtain ⟨w,hw,k⟩ := (e i j hi hj).mpr ⟨z,hz,h⟩
    exact pairUnique Z k h ▸ hw

section Assembly
variable (E : M → M → Prop) (o : M) (ν : ℕ → M) (L : M → M → Prop)

def Unary (X x : M) :=
  ∀ i, E i x ↔ E i o ∧ ∃ t, PairN E o (ν 0) i t ∧ L X t

def Slot (l : Fin 4) (X i j : M) :=
  ∃ u t, PairN E o i j u ∧ PairN E o (ν (l.val+1)) u t ∧ L X t

def Component (l : Fin 4) (X d : M) :=
  Binary E o d ∧ ∀ i j, E i o → E j o → (graphValue E d i j ↔ Slot E o ν L l X i j)

def Packed (X z : M) :=
  ∃ d f g a, Component E o ν L 0 X d ∧ Component E o ν L 1 X f ∧
    Component E o ν L 2 X g ∧ Component E o ν L 3 X a ∧ Pack E d f g a z

variable (dl : Reflection.Def₂ E L)
include dl

theorem unaryD : Reflection.Def₂ E (Unary E o ν L) := by
  intro α X x
  unfold Unary
  apply Reflection.D.all
  have a := Reflection.D.mem E none (some x)
  have b : Reflection.D E (fun s : Option α → M => E (s none) o ∧
      ∃ t, PairN E o (ν 0) (s none) t ∧ L (s (some X)) t) :=
    ((Reflection.D.mem E true false).sub (fun i => if i then .inl none else .inr o)).and
      (Reflection.D.ex (((pairNumD E (0 : Fin 4) 1 2 3).sub
        ![.inr o,.inr (ν 0),.inl (some none),.inl none]).and (dl (some (some X)) none)))
  exact ((a.imp b).and (b.imp a)).cong fun _ => iff_iff_implies_and_implies.symm

theorem slotD {α : Type} (l : Fin 4) (X i j : α) :
    Reflection.D E (fun s => Slot E o ν L l (s X) (s i) (s j)) := by
  unfold Slot
  apply Reflection.D.ex
  apply Reflection.D.ex
  exact ((pairNumD E (0 : Fin 4) 1 2 3).sub ![.inr o,.inl (some (some i)),
    .inl (some (some j)),.inl (some none)]).and
    (((pairNumD E (0 : Fin 4) 1 2 3).sub ![.inr o,.inr (ν (l.val+1)),.inl (some none),
      .inl none]).and (dl (some (some X)) none))

theorem componentD (l : Fin 4) : Reflection.Def₂ E (Component E o ν L l) := by
  intro α X d
  unfold Component
  refine ((binDef E true false).sub (fun b => if b then .inr o else .inl d)).and ?_
  apply Reflection.D.all
  apply Reflection.D.all
  have a := Reflection.graphD E (some (some d)) (some none) none
  have b := slotD E o ν L dl l (some (some X)) (some none) none
  exact ((Reflection.D.mem E true false).sub
    (fun i => if i then .inl (some none) else .inr o)).imp
    (((Reflection.D.mem E true false).sub (fun i => if i then .inl none else .inr o)).imp
      (((a.imp b).and (b.imp a)).cong fun _ => iff_iff_implies_and_implies.symm))

theorem packedD : Reflection.Def₂ E (Packed E o ν L) := by
  intro α X z
  unfold Packed Pack
  deriveMap
  all_goals apply componentD E o ν L dl

theorem unaryTotal (Z : modelsZF E) (X : M) : ∃! x, Unary E o ν L X x := by
  let Q := fun i => ∃ t, PairN E o (ν 0) i t ∧ L X t
  have defQ : Reflection.D E (fun s : Unit → M => Q (s ())) := by
    unfold Q
    apply Reflection.D.ex
    exact ((pairNumD E (0 : Fin 4) 1 2 3).sub
      ![.inr o,.inr (ν 0),.inl (some ()),.inl none]).and
        ((dl true false).sub (fun i => if i then .inr X else .inl none))
  obtain ⟨x,h⟩ := separate Z o Q defQ
  exact ⟨x,h,fun y hy => (extensionalitySemantics E).mp (Z _ (by simp [memZF])) _ _
    fun i => (hy i).trans (h i).symm⟩

theorem componentTotal (Z : modelsZF E) (l : Fin 4) (X : M) : ∃! d, Component E o ν L l X d := by
  have D : Reflection.D E (fun s : Bool → M => Slot E o ν L l X (s true) (s false)) :=
    (slotD E o ν L dl l (0 : Fin 3) 1 2).sub ![.inr X,.inl true,.inl false]
  obtain ⟨_,p,v,r⟩ := Reflection.D.binary (R := Slot E o ν L l X) D
  obtain ⟨d,b,h⟩ := relationOf Z o o _ _ _ r
  have hd (i j) (hi : E i o) (hj : E j o) : graphValue E d i j ↔ Slot E o ν L l X i j :=
    (h i j).trans ((and_iff_right hi).trans (and_iff_right hj))
  have bd : Binary E o d := by
    intro z hz
    obtain ⟨i,hi,j,hj,t⟩ := b z hz
    exact ⟨i,j,hi,hj,t⟩
  exact ⟨d,⟨bd,hd⟩,fun a ha => binaryExt Z ha.1 bd fun i j hi hj =>
    (ha.2 i j hi hj).trans (hd i j hi hj).symm⟩

theorem packedTotal (Z : modelsZF E) (X : M) : ∃! z, Packed E o ν L X z := by
  have h := fun l => componentTotal E o ν L dl Z l X
  obtain ⟨d,hd,_⟩ := h 0
  obtain ⟨f,hf,_⟩ := h 1
  obtain ⟨g,hg,_⟩ := h 2
  obtain ⟨a,ha,_⟩ := h 3
  obtain ⟨z,hz,_⟩ := packExists Z d f g a
  refine ⟨z,⟨d,f,g,a,hd,hf,hg,ha,hz⟩,?_⟩
  rintro z' ⟨d',f',g',a',hd',hf',hg',ha',hz'⟩
  rw [(h 0).unique hd' hd,(h 1).unique hf' hf,(h 2).unique hg' hg,(h 3).unique ha' ha] at hz'
  exact (packExists Z _ _ _ _).unique hz' hz
end Assembly

include C
theorem bitsExt {X Y : M} (x : setIncl E X o) (y : setIncl E Y o)
    (h : bits E ν X = bits E ν Y) : X = Y := by
  apply (extensionalitySemantics E).mp (C.Z _ (by simp [memZF]))
  intro i
  by_cases hi : E i o
  · obtain ⟨j,rfl⟩ := atNum C _ hi
    rw [← bits_eq (E := E) (ν := ν),h,bits_eq]
  · exact iff_of_false (fun h => hi (x _ h)) (fun h => hi (y _ h))

private theorem unaryRead {L : M → M → Prop} {X x : M} {b : Digit → Bool}
    (u : Unary E o ν L X x)
    (h : ∀ i, L X (ν (index i)) ↔ b i = true) (i : ℕ) :
    E (ν i) x ↔ b (.inl i) = true := by
  rw [u,and_iff_right (C.N.2.2 i),← h]
  exact ⟨fun ⟨t,p,l⟩ => ((pairNum C _ _ _).mp p) ▸ l,
    fun l => ⟨_,(pairNum C _ _ _).mpr rfl,l⟩⟩

private theorem compRead {L : M → M → Prop} {X d : M} {b : Digit → Bool} {l : Fin 4}
    (u : Component E o ν L l X d)
    (h : ∀ i, L X (ν (index i)) ↔ b i = true) (i j : ℕ) :
    graphValue E d (ν i) (ν j) ↔ b (.inr (l,i,j)) = true := by
  rw [u.2 _ _ (C.N.2.2 i) (C.N.2.2 j),← h]
  constructor
  · rintro ⟨s,t,p,q,z⟩
    obtain rfl := (pairNum C _ _ _).mp p
    obtain rfl := (pairNum C _ _ _).mp q
    exact z
  · exact fun z => ⟨_,_,(pairNum C _ _ _).mpr rfl,(pairNum C _ _ _).mpr rfl,z⟩

private theorem nearComponent {L : M → M → Prop} {X X' d d' : M}
    {b b' : Digit → Bool} {l : Fin 4} {n : ℕ}
    (u : Component E o ν L l X d) (u' : Component E o ν L l X' d')
    (h : ∀ i, L X (ν (index i)) ↔ b i = true)
    (h' : ∀ i, L X' (ν (index i)) ↔ b' i = true)
    (e : ∀ i < n, ∀ j < n, b (.inr (l,i,j)) = b' (.inr (l,i,j))) : NearRel E d d' (ν n) := by
  intro i j hi hj
  have tr := (omegaOrder E C.Z o C.ho).1 _ (C.N.2.2 n)
  obtain ⟨s,rfl⟩ := atNum C _ (tr _ hi)
  obtain ⟨t,rfl⟩ := atNum C _ (tr _ hj)
  rw [compRead C u h,compRead C u' h',e s ((ltNum C _ _).mp hi) t ((ltNum C _ _).mp hj)]

omit C in
private theorem finiteDepth (t : Tables) (n : ℕ) :
    ∃ m, ∀ x y : Cantor, (∀ i < m, x i = y i) →
      (∀ i < n, read t x (.inl i) = read t y (.inl i)) ∧
      ∀ l : Fin 4, ∀ i < n, ∀ j < n, read t x (.inr (l,i,j)) = read t y (.inr (l,i,j)) := by
  let I := Fin n ⊕ (Fin 4 × Fin n × Fin n)
  let addr : I → Digit := Sum.map Fin.val (Prod.map id (Prod.map Fin.val Fin.val))
  let m := Finset.univ.sup (fun i : I => (t (addr i)).1)
  refine ⟨m,?_⟩
  intro x y h
  have all (i : I) : read t x (addr i) = read t y (addr i) := by
    have le : (t (addr i)).1 ≤ m := Finset.le_sup (f := fun i => (t (addr i)).1) (Finset.mem_univ i)
    exact congrArg (t (addr i)).2 (funext fun j => h _ (j.isLt.trans_le le))
  exact ⟨fun i hi => all (.inl ⟨i,hi⟩),fun l i hi j hj => all (.inr (l,⟨i,hi⟩,⟨j,hj⟩))⟩

private theorem assembled {G : M} {L : M → M → Prop} (dl : Reflection.Def₂ E L)
    (t : Tables) (l : ∀ X i, L X (ν (index i)) ↔ read t (bits E ν X) i = true)
    (mem : ∀ X x z, setIncl E X o → Unary E o ν L X x → Packed E o ν L X z → graphValue E G x z)
    (inj : Function.Injective (read t)) : ¬ ThinProduct E o G := by
  obtain ⟨A,hA⟩ := power C.Z o
  obtain ⟨F,fg,hF⟩ := graphBuild C.Z A (unaryD _ _ _ _ dl)
    (fun X _ => unaryTotal _ _ _ _ dl C.Z X)
  obtain ⟨H,hg,hH⟩ := graphBuild C.Z A (packedD _ _ _ _ dl)
    (fun X _ => packedTotal _ _ _ _ dl C.Z X)
  have out {X x} (e : graphValue E F X x) := ((hF X x).mp e).2
  have cert {X z} (e : graphValue E H X z) := ((hH X z).mp e).2
  apply not_not.mpr
  refine ⟨F,H,⟨⟨A,hA,fg⟩,fun _ _ h i hi => (((out h) i).mp hi).1,?_⟩,⟨A,hA,hg⟩,?_,
    fun X x z h k => mem X x z ((hA X).mp ((hF _ _).mp h).1) (out h) (cert k),?_⟩
  · intro X x h n hn
    obtain ⟨i,rfl⟩ := atNum C _ hn
    obtain ⟨m,hm⟩ := finiteDepth t i
    refine ⟨ν m,C.N.2.2 m,?_⟩
    intro X' x' h' near j hj
    obtain ⟨a,rfl⟩ := atNum C _ ((omegaOrder E C.Z o C.ho).1 _ hn _ hj)
    rw [unaryRead C (out h) (l X),unaryRead C (out h') (l X'),
      (hm _ _ ((nearby C X X' m).mp near)).1 a ((ltNum C a i).mp hj)]
  · intro X z h n hn
    obtain ⟨i,rfl⟩ := atNum C _ hn
    obtain ⟨m,hm⟩ := finiteDepth t i
    refine ⟨ν m,C.N.2.2 m,?_⟩
    intro X' z' h' near
    have e := (hm _ _ ((nearby C X X' m).mp near)).2
    obtain ⟨d,f,g,a,D,P,Q,B,w⟩ := cert h
    obtain ⟨d',f',g',a',D',P',Q',B',w'⟩ := cert h'
    exact ⟨d,f,g,a,d',f',g',a',w,w',nearComponent C D D' (l X) (l X') (e 0),
      nearComponent C P P' (l X) (l X') (e 1),nearComponent C Q Q' (l X) (l X') (e 2),
      nearComponent C B B' (l X) (l X') (e 3)⟩
  · intro X X' x z h h' k k'
    obtain ⟨d,f,g,a,D,P,Q,B,w⟩ := cert k
    obtain ⟨d',f',g',a',D',P',Q',B',w'⟩ := cert k'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := packInj C.Z w w'
    refine bitsExt C ((hA X).mp ((hF _ _).mp h).1) ((hA X').mp ((hF _ _).mp h').1)
      (inj (funext ?_))
    rintro (i|⟨c,i,j⟩)
    · exact Bool.eq_iff_iff.mpr ((unaryRead C (out h) (l X) i).symm.trans
        (unaryRead C (out h') (l X') i))
    · have eq {b : Fin 4} {u} (m : Component E o ν L b X u) (n : Component E o ν L b X' u) :=
        Bool.eq_iff_iff.mpr ((compRead C m (l X) i j).symm.trans (compRead C n (l X') i j))
      fin_cases c
      · exact eq D D'
      · exact eq P P'
      · exact eq Q Q'
      · exact eq B B'

theorem ofValid (A : SetTheory.models E Core.ZFC) {Y G k : M} {p : Bernstein.Test} {r : Set ℕ}
    (bitsK : ∀ i, E (ν i) k ↔ i ∈ r) (Gdef : Interprets E o p k G) {y : Baire}
    (hY : Maps E Y o o) (dy : Digits E ν Y y) (good : Valid p r y) : ¬ ThinProduct E o G := by
  let L := Output E o (ν 0) (ν 1) Y
  have dl : Reflection.Def₂ E L := by
    intro α X i
    exact (outputD E (0 : Fin 6) 1 2 3 4 5).sub
      ![.inr o,.inr (ν 0),.inr (ν 1),.inr Y,.inl X,.inl i]
  have l (X i) : L X (ν (index i)) ↔ read (decode y) (bits E ν X) i = true := by
    have e : binary (fun j => (bits E ν X j).toNat) = bits E ν X := by funext j; simp [binary]
    have h := outputCorrect C hY dy X (index i)
    unfold answer at h
    rw [e] at h
    exact h
  apply assembled C dl (decode y) l _ good.2
  rintro X x z _ u ⟨d,f,g,a,D,P,Q,B,w⟩
  have rep : Ackermann.represents E ν x d f g a (read (decode y) (bits E ν X)) :=
    ⟨unaryRead C u (l X),compRead C D (l X),compRead C P (l X),compRead C Q (l X),compRead C B (l X)⟩
  exact (Gdef.2 x z).mpr ⟨fun _ h => ((u _).mp h).1,d,f,g,a,D.1,P.1,Q.1,B.1,w,
    (Ackermann.matrixIff C.wf C.ho C.N A p bitsK rep).mpr (good.1 _)⟩

omit C
def DefFour (E : M → M → Prop) (P : M → M → M → M → Prop) :=
  ∀ {α : Type} (x y v t : α), Reflection.D E (fun s => P (s x) (s y) (s v) (s t))

private theorem nearD (E : M → M → Prop) {α : Type} (x y n : α) :
    Reflection.D E (fun s => Nearby E (s x) (s y) (s n)) := by
  unfold Nearby
  apply Reflection.D.all
  apply Reflection.D.imp
  · apply Reflection.D.mem
  have a := Reflection.D.mem E (α := Option α) none (some x)
  have b := Reflection.D.mem E (α := Option α) none (some y)
  exact ((a.imp b).and (b.imp a)).cong fun _ => iff_iff_implies_and_implies.symm

private def Step (E : M → M → Prop) (o A : M) (P : M → M → M → M → Prop) (b c : M) :=
  ∃ n x y t m u v w, Pack E n x y t c ∧ Pack E m u v w b ∧
    E n o ∧ E m o ∧ E n m ∧ E t A ∧ E w A ∧ Nearby E x u n ∧ Nearby E y v n ∧
    ∀ X Y, setIncl E X o → setIncl E Y o → Nearby E u X m → Nearby E v Y m → P X Y w t

set_option maxHeartbeats 1500000 in
private theorem stepD (E : M → M → Prop) {P : M → M → M → M → Prop} (dp : DefFour E P)
    {α : Type} (o A b c : α) : Reflection.D E
      (fun s => Step E (s o) (s A) P (s b) (s c)) := by
  unfold Step Pack
  deriveMap
  all_goals first | apply nearD | apply dp

include C
private theorem chain (A : SetTheory.models E Core.ZFC) (B : M) {P : M → M → Prop}
    (dp : Reflection.Def₂ E P) (u : ℕ → M) (hu : ∀ n, E (u n) B) (h : ∀ n, P (u (n+1)) (u n)) :
    ∃ b, graphOn E b o ∧ ∃ t : ℕ → M, (∀ i, graphValue E b (ν i) (t i)) ∧
      ∀ i, P (t (i+1)) (t i) := by
  obtain ⟨_,p,v,r⟩ := Reflection.D.binary (R := P) (dp true false)
  obtain ⟨R,_,rel⟩ := relationOf C.Z B B _ _ _ r
  have ill : ¬ Core.Recursion.minimalProperty E B R := by
    intro well
    obtain ⟨F,graph,rank⟩ := PC2D1.FND06.Recursion.treeRank E C.Z B R well
    choose z hz using fun i => (graph.1.1 _).mp (hu i)
    have bad : ∀ x, ∀ n, z n = x → False := by
      intro x
      induction x using C.wf.induction with
      | h x ih =>
        rintro n rfl
        exact ih _ ((rank _ (hu n) _ (hz n)).2.2 _ (hu (n+1))
          ((rel _ _).mpr ⟨hu _,hu _,h n⟩) _ (hz _)) (n+1) rfl
    exact bad _ 0 rfl
  obtain ⟨b,o',ho',hb,run⟩ := not_not.mp (mt (AbsoluteTree.criterion E A B R).mpr ill)
  have e : o' = o := (extensionalitySemantics E).mp (C.Z _ (by simp [memZF])) _ _
    fun i => ⟨ho'.2 o C.ho.1 i,C.ho.2 o' ho'.1 i⟩
  subst o'
  choose t ht using fun i => (hb.1.1 _).mp (C.N.2.2 i)
  refine ⟨b,hb,t,ht,fun i => ?_⟩
  obtain ⟨m,hm,sm,x,_,y,_,vx,vy,l⟩ := run _ (C.N.2.2 i)
  have e := nextEq C.Z sm (C.N.2.1 i)
  subst m
  rw [(hb.1.2 _ (C.N.2.2 i)).unique vx (ht i),
      (hb.1.2 _ (C.N.2.2 (i+1))).unique vy (ht (i+1))] at l
  exact ((rel _ _).mp l).2.2

private theorem projected {b : M} (hb : graphOn E b o) {t : ℕ → M}
    (ht : ∀ i, graphValue E b (ν i) (t i)) {n x y z : ℕ → M}
    (w : ∀ i, Pack E (n i) (x i) (y i) (z i) (t i)) :
    ∃ f, graphOn E f o ∧ ∀ i, graphValue E f (ν i) (z i) := by
  let P := fun i a => ∃ c j u v, graphValue E b i c ∧ Pack E j u v a c
  have dp : Reflection.Def₂ E P := by
    intro α i a
    have aux (b i a : Fin 3) : Reflection.D E (fun s =>
        ∃ c j u v, graphValue E (s b) (s i) c ∧ Pack E j u v (s a) c) := by
      unfold Pack
      deriveMap
    exact (aux 0 1 2).sub ![.inr b,.inl i,.inl a]
  have ex (i) : P (ν i) (z i) := ⟨_,_,_,_,ht i,w i⟩
  have tot : ∀ i, E i o → ∃! a, P i a := by
    intro i hi
    obtain ⟨j,rfl⟩ := atNum C _ hi
    refine ⟨_,ex j,?_⟩
    rintro a ⟨c,k,u,v,g,q⟩
    rw [(hb.1.2 _ hi).unique g (ht j)] at q
    exact (packInj C.Z q (w j)).2.2.2
  obtain ⟨f,hf,r⟩ := graphBuild C.Z o dp tot
  exact ⟨f,hf,fun i => (r _ _).mpr ⟨C.N.2.2 i,ex i⟩⟩

omit C in
private def Seen (E : M → M → Prop) (o b i : M) (l : Bool) :=
  ∃ j c n x y z, E j o ∧ graphValue E b j c ∧ Pack E n x y z c ∧ E i n ∧ E i (if l then x else y)

private theorem limitReal {b : M} (hb : graphOn E b o) {t : ℕ → M}
    (ht : ∀ i, graphValue E b (ν i) (t i)) {n : ℕ → ℕ} {x y z : ℕ → M}
    (w : ∀ i, Pack E (ν (n i)) (x i) (y i) (z i) (t i)) (inc : StrictMono n)
    (l : Bool) (near : ∀ i, Nearby E ((if l then x else y) i)
      ((if l then x else y) (i+1)) (ν (n i))) :
    ∃ X, setIncl E X o ∧ ∀ i, Nearby E ((if l then x else y) i) X (ν (n i)) := by
  have aux (o b i : Fin 3) : Reflection.D E (fun s => Seen E (s o) (s b) (s i) l) := by
    cases l <;> simp only [Seen,Pack,Bool.false_eq_true,↓reduceIte] <;> deriveMap
  obtain ⟨X,hX⟩ := separate C.Z o (fun i => Seen E o b i l)
    ((aux 0 1 2).sub ![.inr o,.inr b,.inl ()])
  refine ⟨X,fun i hi => ((hX i).mp hi).1,?_⟩
  intro i a ha
  have ao := (omegaOrder E C.Z o C.ho).1 _ (C.N.2.2 _) _ ha
  obtain ⟨k,rfl⟩ := atNum C _ ao
  let f := if l then x else y
  have agree (i j : ℕ) (e : i ≤ j) (h : E (ν k) (ν (n i))) : E (ν k) (f i) ↔ E (ν k) (f j) := by
    induction j, e using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      exact ih.trans (near j _ ((ltNum C _ _).mpr (((ltNum C _ _).mp h).trans_le (inc.monotone hj))))
  rw [hX,and_iff_right ao]
  constructor
  · intro a
    exact ⟨_,_,_,_,_,_,C.N.2.2 i,ht i,w i,ha,by simpa only [ite_apply] using a⟩
  · rintro ⟨u,c,m,r,s,d,hu,g,q,h,e⟩
    obtain ⟨j,rfl⟩ := atNum C _ hu
    rw [(hb.1.2 _ hu).unique g (ht j)] at q
    obtain ⟨rfl,rfl,rfl,rfl⟩ := packInj C.Z (w j) q
    have a : E (ν k) (f j) := by simpa only [f,ite_apply] using e
    rcases le_total i j with le|le
    · exact (agree i j le ha).mpr a
    · exact (agree j i le h).mp a

/-- Reflect a chain whose edges are locally certified by two external Cantor inputs.
The extra node coordinates record longer prefixes of both inputs. The internal
branch therefore determines two internal limit reals and an internal state sequence. -/
theorem reflectChain (A : SetTheory.models E Core.ZFC) (B : M) {P : M → M → M → M → Prop}
    (dp : DefFour E P) (x y : Cantor) (u : ℕ → M) (hu : ∀ i, E (u i) B)
    (h : ∀ i, ∃ m : ℕ, ∀ X Y, setIncl E X o → setIncl E Y o →
      (∀ j < m, bits E ν X j = x j) → (∀ j < m, bits E ν Y j = y j) →
      P X Y (u (i+1)) (u i)) :
    ∃ X Y, setIncl E X o ∧ setIncl E Y o ∧ ∃ f, graphOn E f o ∧
      ∃ t : ℕ → M, (∀ i, graphValue E f (ν i) (t i)) ∧ (∀ i, E (t i) B) ∧
        ∀ i, P X Y (t (i+1)) (t i) := by
  choose m hm using h
  let d : ℕ → ℕ := Nat.rec 0 (fun i j => max (j+1) (m i))
  have inc (i) : d i < d (i+1) := Nat.lt_of_succ_le (le_max_left _ _)
  have big (i) : m i ≤ d (i+1) := le_max_right _ _
  choose a ha ea using fun i => dense C x (d i)
  choose b hb eb using fun i => dense C y (d i)
  obtain ⟨R,hR⟩ := power C.Z o
  obtain ⟨U,hU,_⟩ := existsProduct E C.Z o R
  obtain ⟨V,hV,_⟩ := existsProduct E C.Z R B
  obtain ⟨W,hW,_⟩ := existsProduct E C.Z U V
  choose q hq using fun i => (packExists C.Z (ν (d i)) (a i) (b i) (u i)).exists
  have bound (i) : E (q i) W := by
    obtain ⟨r,s,g,j,k⟩ := hq i
    exact (hW _).mpr ⟨r,(hU _).mpr ⟨_,C.N.2.2 _,_,(hR _).mpr (ha i),g⟩,
      s,(hV _).mpr ⟨_,(hR _).mpr (hb i),_,hu i,j⟩,k⟩
  have ds : Reflection.Def₂ E (Step E o B P) := by
    intro α v t
    exact (stepD E dp (0 : Fin 4) 1 2 3).sub ![.inr o,.inr B,.inl v,.inl t]
  have run (i) : Step E o B P (q (i+1)) (q i) := by
    refine ⟨_,_,_,_,_,_,_,_,hq i,hq (i+1),C.N.2.2 _,C.N.2.2 _,(ltNum C _ _).mpr (inc i),
      hu _,hu _,(nearby C _ _ _).mpr (fun j hj => (ea i j hj).trans (ea _ j (hj.trans (inc i))).symm),
      (nearby C _ _ _).mpr (fun j hj => (eb i j hj).trans (eb _ j (hj.trans (inc i))).symm),?_⟩
    intro X Y hX hY h1 h2
    exact hm i X Y hX hY
      (fun j hj => (((nearby C _ _ _).mp h1 j (hj.trans_le (big i))).symm.trans
        (ea _ _ (hj.trans_le (big i)))))
      (fun j hj => (((nearby C _ _ _).mp h2 j (hj.trans_le (big i))).symm.trans
        (eb _ _ (hj.trans_le (big i)))))
  obtain ⟨g,hg,s,hs,r⟩ := chain C A W ds q bound run
  have nodes (i) : ∃ n : ℕ, ∃ X Y z, Pack E (ν n) X Y z (s i) ∧ E z B := by
    obtain ⟨n,X,Y,z,_,_,_,_,p,_,hn,_,_,hz,_⟩ := r i
    obtain ⟨j,rfl⟩ := atNum C _ hn
    exact ⟨j,X,Y,z,p,hz⟩
  choose n X Y z w hz using nodes
  have edges (i) : n i < n (i+1) ∧ Nearby E (X i) (X (i+1)) (ν (n i)) ∧
      Nearby E (Y i) (Y (i+1)) (ν (n i)) ∧
      ∀ a b, setIncl E a o → setIncl E b o → Nearby E (X (i+1)) a (ν (n (i+1))) →
        Nearby E (Y (i+1)) b (ν (n (i+1))) → P a b (z (i+1)) (z i) := by
    obtain ⟨j,k,l,t,j',k',l',t',p,p',_,_,e,_,_,rest⟩ := r i
    obtain ⟨rfl,rfl,rfl,rfl⟩ := packInj C.Z (w i) p
    obtain ⟨rfl,rfl,rfl,rfl⟩ := packInj C.Z (w (i+1)) p'
    exact ⟨(ltNum C _ _).mp e,rest⟩
  have mono := strictMono_nat_of_lt_succ (f := n) (fun i => (edges i).1)
  obtain ⟨a,a1,a2⟩ := limitReal C hg hs w mono true (fun i => (edges i).2.1)
  obtain ⟨b,b1,b2⟩ := limitReal C hg hs w mono false (fun i => (edges i).2.2.1)
  obtain ⟨f,hf,v⟩ := projected C hg hs w
  exact ⟨a,b,a1,b1,f,hf,z,v,hz,fun i => (edges i).2.2.2 a b a1 b1 (a2 _) (b2 _)⟩

private theorem grows {t : ℕ → M} (ht : ∀ i, E (t i) o) (h : ∀ i, E (t i) (t (i+1))) :
    ∀ j, ∃ m, t j = ν m ∧ j ≤ m := by
  choose a e using fun i => atNum C _ (ht i)
  have mono : StrictMono a := strictMono_nat_of_lt_succ fun i => (ltNum C _ _).mp (by rw [e,e]; exact h i)
  exact fun j => ⟨_,(e j).symm,mono.id_le j⟩

omit C
private theorem biD {α : Type} {P Q : (α → M) → Prop}
    (p : Reflection.D E P) (q : Reflection.D E Q) :
    Reflection.D E (fun s => P s ↔ Q s) :=
  ((p.imp q).and (q.imp p)).cong fun _ => iff_iff_implies_and_implies.symm

def Modulus (E : M → M → Prop) (o : M) (L : M → M → Prop) (i n : M) :=
  ∀ X Y, setIncl E X o → setIncl E Y o → Nearby E X Y n → (L X i ↔ L Y i)

private theorem modD {L : M → M → Prop} (dl : Reflection.Def₂ E L) {α : Type} (o i n : α) :
    Reflection.D E (fun s => Modulus E (s o) L (s i) (s n)) := by
  unfold Modulus
  deriveMap
  all_goals first | apply nearD | apply biD <;> apply dl

include C
/-- Internal local constancy gives a uniform standard depth. An external point
with no constant cylinder would reflect to an internal point of discontinuity. -/
theorem uniform (A : SetTheory.models E Core.ZFC) {L : M → M → Prop}
    (dl : Reflection.Def₂ E L) (i : M)
    (loc : ∀ X, setIncl E X o → ∃ n : ℕ, ∀ Y, setIncl E Y o →
      Nearby E X Y (ν n) → (L X i ↔ L Y i)) :
    ∃ n : ℕ, Modulus E o L i (ν n) := by
  have ext (x : Cantor) : ∃ n, ∀ X Y, setIncl E X o → setIncl E Y o →
      bits E ν X ∈ PiNat.cylinder x n → bits E ν Y ∈ PiNat.cylinder x n → (L X i ↔ L Y i) := by
    by_contra bad
    let P := fun (X _ v t : M) => E t v ∧ ¬ ∀ Y, setIncl E Y o → Nearby E X Y t → (L X i ↔ L Y i)
    have dp : DefFour E P := by
      intro α X _ v t
      have aux (o i X v t : Fin 5) : Reflection.D E (fun s => E (s t) (s v) ∧
          ¬ ∀ Y, setIncl E Y (s o) → Nearby E (s X) Y (s t) → (L (s X) (s i) ↔ L Y (s i))) := by
        deriveMap
        all_goals first | apply nearD | apply biD <;> apply dl
      exact (aux 0 1 2 3 4).sub ![.inr o,.inr i,.inl X,.inl v,.inl t]
    have h (j : ℕ) : ∃ m : ℕ, ∀ X Y, setIncl E X o → setIncl E Y o →
        (∀ k < m, bits E ν X k = x k) → (∀ k < m, bits E ν Y k = x k) → P X Y (ν (j+1)) (ν j) := by
      refine ⟨j,fun X _ _ _ e _ => ⟨(ltNum C _ _).mpr (Nat.lt_succ_self j),fun all => bad ⟨j,?_⟩⟩⟩
      have a (U) (hu : setIncl E U o) (f : bits E ν U ∈ PiNat.cylinder x j) :=
        all U hu ((nearby C _ _ _).mpr fun k hk => (e k hk).trans (PiNat.mem_cylinder_iff.mp f k hk).symm)
      exact fun U V hu hv f g => (a U hu f).symm.trans (a V hv g)
    obtain ⟨X,_,hx,_,_,_,t,_,ht,r⟩ := reflectChain C A o dp x x ν C.N.2.2 h
    obtain ⟨n,e⟩ := loc X hx
    obtain ⟨m,f,le⟩ := grows C ht (fun j => (r j).1) n
    apply (r n).2
    rw [f]
    exact fun Y hy a => e Y hy ((nearby C _ _ _).mpr fun k hk =>
      (nearby C _ _ _).mp a k (hk.trans_le le))
  choose n hn using ext
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => PiNat.cylinder x (n x))
    (fun x => PiNat.isOpen_cylinder _ _ _) (fun x _ => Set.mem_iUnion.mpr
      ⟨x,PiNat.self_mem_cylinder _ _⟩)
  refine ⟨s.sup n,?_⟩
  intro X Y hx hy e
  obtain ⟨z,hz,h⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ (bits E ν X)))
  exact hn z X Y hx hy h (PiNat.mem_cylinder_iff.mpr fun k hk =>
    ((nearby C _ _ _).mp e k (hk.trans_le (Finset.le_sup hz))).symm.trans (PiNat.mem_cylinder_iff.mp h k hk))

omit C
section Encode
variable (E : M → M → Prop) (o z u : M) (L : M → M → Prop)
def Hit (i n w : M) :=
  ∃ X, setIncl E X o ∧ PrefixCode E o z u X n w ∧ L X i

def Row (i j a : M) :=
  ∃ n, E n o ∧ Modulus E o L i n ∧ (∀ k, E k n → ¬ Modulus E o L i k) ∧
    (j = z → a = n) ∧ ∀ w, E w o → Next E w j →
      (Hit E o z u L i n w → a = u) ∧ (¬ Hit E o z u L i n w → a = z)

def Cell (q a : M) :=
  ∃ i j, E i o ∧ E j o ∧ PairN E o i j q ∧ Row E o z u L i j a

variable (dl : Reflection.Def₂ E L)
include dl
private theorem hitD {α : Type} (o z u i n w : α) :
    Reflection.D E (fun s => Hit E (s o) (s z) (s u) L (s i) (s n) (s w)) := by
  unfold Hit
  deriveMap
  all_goals first | apply prefixCodeD | apply dl

private theorem cellD : Reflection.Def₂ E (Cell E o z u L) := by
  intro α q a
  have aux (o z u q a : Fin 5) : Reflection.D E
      (fun s => Cell E (s o) (s z) (s u) L (s q) (s a)) := by
    unfold Cell Row
    deriveMap
    all_goals first | apply pairNumD | apply modD dl | apply hitD E L dl
  exact (aux 0 1 2 3 4).sub ![.inr o,.inr z,.inr u,.inl q,.inl a]
end Encode
include C
/-- Separate the table graph in the model using least moduli and coded prefixes. -/
theorem encode {L : M → M → Prop} (dl : Reflection.Def₂ E L)
    (unif : ∀ i : ℕ, ∃ n : ℕ, Modulus E o L (ν i) (ν n)) :
    ∃ Y, Maps E Y o o ∧ ∃ y, Digits E ν Y y ∧
      ∀ X, setIncl E X o → ∀ b, read (decode y) (bits E ν X) b = true ↔ L X (ν (index b)) := by
  classical
  let d := fun i => Nat.find (unif i)
  let H := Hit E o (ν 0) (ν 1) L
  let row (i : ℕ) : ℕ → ℕ
    | 0 => d i
    | k+1 => if H (ν i) (ν (d i)) (ν k) then 1 else 0
  have rs (i k) : row i (k+1) = if H (ν i) (ν (d i)) (ν k) then 1 else 0 := rfl
  have rz (i) : row i 0 = d i := rfl
  have modl (i) : Modulus E o L (ν i) (ν (d i)) := Nat.find_spec (unif i)
  have rowEq (i j : ℕ) (a : M) : Row E o (ν 0) (ν 1) L (ν i) (ν j) a ↔ a = ν (row i j) := by
    constructor
    · rintro ⟨n,hn,h,least,e,r⟩
      obtain ⟨m,rfl⟩ := atNum C _ hn
      have eq : d i = m := le_antisymm (Nat.find_min' (unif i) h)
        (le_of_not_gt fun lt => least _ ((ltNum C _ _).mpr lt) (modl i))
      subst m
      cases j with
      | zero => exact e rfl
      | succ j =>
        obtain ⟨h1,h0⟩ := r _ (C.N.2.2 j) (C.N.2.1 j)
        rw [rs]
        split
        · exact h1 ‹_›
        · exact h0 ‹_›
    · rintro rfl
      refine ⟨_,C.N.2.2 _,modl i,?_,?_,?_⟩
      · intro k hk
        obtain ⟨l,rfl⟩ := atNum C _ ((omegaOrder E C.Z o C.ho).1 _ (C.N.2.2 _) _ hk)
        exact Nat.find_min (unif i) ((ltNum C _ _).mp hk)
      · intro e
        rw [numInj C.wf C.N e]
      · intro w hw s
        obtain ⟨k,rfl⟩ := atNum C _ hw
        rw [numInj C.wf C.N (nextEq C.Z s (C.N.2.1 k)),rs]
        split
        · exact ⟨fun _ => rfl,fun f => (f ‹_›).elim⟩
        · exact ⟨fun f => (‹¬ _› f).elim,fun _ => rfl⟩
  let P := Cell E o (ν 0) (ν 1) L
  have cell (i j : ℕ) (a : M) : P (ν (Nat.pair i j)) a ↔ a = ν (row i j) := by
    rw [← rowEq]
    constructor
    · rintro ⟨x,y,hx,hy,e,r⟩
      obtain ⟨k,rfl⟩ := atNum C _ hx
      obtain ⟨l,rfl⟩ := atNum C _ hy
      obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (numInj C.wf C.N ((pairNum C _ _ _).mp e))
      exact r
    · exact fun r => ⟨_,_,C.N.2.2 i,C.N.2.2 j,(pairNum C _ _ _).mpr rfl,r⟩
  let y : Baire := fun q => row q.unpair.1 q.unpair.2
  have eq (q : ℕ) (a) : P (ν q) a ↔ a = ν (y q) := by
    simpa only [Nat.pair_unpair,y] using cell q.unpair.1 q.unpair.2 a
  have tot : ∀ q, E q o → ∃! a, P q a := by
    intro q h
    obtain ⟨i,rfl⟩ := atNum C _ h
    exact ⟨_,(eq i _).mpr rfl,fun _ => (eq i _).mp⟩
  obtain ⟨Y,g,v⟩ := graphBuild C.Z o (cellD E o (ν 0) (ν 1) L dl) tot
  refine ⟨Y,⟨g,?_⟩,y,fun i => (v _ _).mpr ⟨C.N.2.2 _,(eq i _).mpr rfl⟩,?_⟩
  · intro q a h
    obtain ⟨h,e⟩ := (v _ _).mp h
    obtain ⟨i,rfl⟩ := atNum C _ h
    rw [(eq i _).mp e]
    exact C.N.2.2 _
  intro X hx b
  let i := index b
  let w := word (d i) (fun j => bits E ν X j.val)
  have get (k) : y (Nat.pair i k) = row i k := by simp [y]
  have hit : H (ν i) (ν (d i)) (ν w) ↔ L X (ν i) := by
    constructor
    · rintro ⟨U,hu,p,l⟩
      have e := wordInj (d i) (numInj C.wf C.N ((prefixCorrect C _ _ _).mp p))
      exact (modl i X U hx hu ((nearby C _ _ _).mpr fun j hj => congrFun e ⟨j,hj⟩)).mpr l
    · exact fun l => ⟨X,hx,(prefixCorrect C _ _ _).mpr rfl,l⟩
  change decide (y (Nat.pair i (word (y (Nat.pair i 0)) (fun j => bits E ν X j.val) + 1)) ≠ 0) = true ↔ _
  rw [decide_eq_true_iff,get 0,rz,get,rs]
  change (if H (ν i) (ν (d i)) (ν w) then 1 else 0) ≠ (0 : ℕ) ↔ L X (ν i)
  simp [hit]

omit C
structure Family (E : M → M → Prop) (o G F H : M) : Prop where
  fm : ThinGraph.Map E o F
  hm : ∃ A, (∀ x, E x A ↔ setIncl E x o) ∧ graphOn E H A
  hc : ∀ x z, graphValue E H x z → ∀ n, E n o → ∃ m, E m o ∧
      ∀ x' z', graphValue E H x' z' → Nearby E x x' m → NearCert E z z' n
  mem : ∀ x y z, graphValue E F x y → graphValue E H x z → graphValue E G y z
  inj : ∀ x x' y z, graphValue E F x y → graphValue E F x' y →
      graphValue E H x z → graphValue E H x' z → x = x'

def Out (E : M → M → Prop) (F H X x d f g a : M) :=
  graphValue E F X x ∧ ∃ z, graphValue E H X z ∧ Pack E d f g a z

def View (E : M → M → Prop) (ν : ℕ → M) (x d f g a : M) : Digit → Prop
  | .inl i => E (ν i) x
  | .inr (l,i,j) => graphValue E (![d,f,g,a] l) (ν i) (ν j)

def CheckTag (E : M → M → Prop) (o t v q : M) :=
  ∀ i j w, E i o → E j o → PairN E o i j w → PairN E o t w q → graphValue E v i j

def CheckAll (E : M → M → Prop) (o : M) (ν : ℕ → M) (x d f g a q : M) :=
  (∀ i, E i o → PairN E o (ν 0) i q → E i x) ∧
  CheckTag E o (ν 1) d q ∧ CheckTag E o (ν 2) f q ∧
  CheckTag E o (ν 3) g q ∧ CheckTag E o (ν 4) a q

def Lit (E : M → M → Prop) (o : M) (ν : ℕ → M) (F H X q : M) :=
  ∀ x d f g a, Out E F H X x d f g a → CheckAll E o ν x d f g a q

private theorem outD {α : Type} (F H X x d f g a : α) :
    Reflection.D E (fun s => Out E (s F) (s H) (s X) (s x) (s d) (s f) (s g) (s a)) := by
  unfold Out Pack
  deriveMap

private theorem tagD {α : Type} (o t v q : α) :
    Reflection.D E (fun s => CheckTag E (s o) (s t) (s v) (s q)) := by
  unfold CheckTag
  deriveMap
  all_goals apply pairNumD

private theorem litD (o : M) (ν : ℕ → M) (F H : M) : Reflection.Def₂ E (Lit E o ν F H) := by
  intro α X q
  have aux (o F H X q z u v w t : Fin 10) : Reflection.D E (fun s =>
      ∀ x d f g a, Out E (s F) (s H) (s X) x d f g a →
      (∀ i, E i (s o) → PairN E (s o) (s z) i (s q) → E i x) ∧
      CheckTag E (s o) (s u) d (s q) ∧ CheckTag E (s o) (s v) f (s q) ∧
      CheckTag E (s o) (s w) g (s q) ∧ CheckTag E (s o) (s t) a (s q)) := by
    deriveMap
    all_goals first | apply outD | apply pairNumD | apply tagD
  exact (aux 0 1 2 3 4 5 6 7 8 9).sub ![.inr o,.inr F,.inr H,.inl X,.inl q,
    .inr (ν 0),.inr (ν 1),.inr (ν 2),.inr (ν 3),.inr (ν 4)]

variable {F H G X x d f g a k : M} {p : Bernstein.Test}
include C
private theorem checkIff (q : M) : CheckAll E o ν x d f g a q ↔
    ∀ b, q = ν (index b) → View E ν x d f g a b := by
  constructor
  · rintro ⟨h,h0,h1,h2,h3⟩ (i|⟨l,i,j⟩) rfl
    · exact h _ (C.N.2.2 i) ((pairNum C _ _ _).mpr rfl)
    · have t : CheckTag E o (ν (l.val+1)) (![d,f,g,a] l) (ν (index (.inr (l,i,j)))) := by
        fin_cases l
        · exact h0
        · exact h1
        · exact h2
        · exact h3
      exact t _ _ _ (C.N.2.2 i) (C.N.2.2 j) ((pairNum C _ _ _).mpr rfl) ((pairNum C _ _ _).mpr rfl)
  · intro h
    have t (l : Fin 4) : CheckTag E o (ν (l.val+1)) (![d,f,g,a] l) q := by
      intro i j w hi hj e r
      obtain ⟨m,rfl⟩ := atNum C _ hi
      obtain ⟨n,rfl⟩ := atNum C _ hj
      obtain rfl := (pairNum C _ _ _).mp e
      exact h (.inr (l,m,n)) ((pairNum C _ _ _).mp r)
    refine ⟨?_,t 0,t 1,t 2,t 3⟩
    intro i hi e
    obtain ⟨m,rfl⟩ := atNum C _ hi
    exact h (.inl m) ((pairNum C _ _ _).mp e)

variable (D : Family E o G F H)
include D
private theorem litIff (h : Out E F H X x d f g a) (q) :
    Lit E o ν F H X q ↔ ∀ b, q = ν (index b) → View E ν x d f g a b := by
  rw [← checkIff C]
  refine ⟨fun r => r _ _ _ _ _ h,?_⟩
  rintro r y d' f' g' a' ⟨fy,z',hz',w'⟩
  obtain ⟨fx,z,hz,w⟩ := h
  obtain ⟨_,_,m⟩ := D.fm.1
  obtain ⟨_,_,n⟩ := D.hm
  obtain rfl := (m.1.2 _ ((m.1.1 X).mpr ⟨_,fx⟩)).unique fx fy
  obtain rfl := (n.1.2 _ ((n.1.1 X).mpr ⟨_,hz⟩)).unique hz hz'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := packInj C.Z w w'
  exact r

variable (I : Interprets E o p k G)
include I
omit C [Nonempty M] in
theorem outputs (hx : setIncl E X o) : ∃ x d f g a, Out E F H X x d f g a := by
  obtain ⟨_,e,m⟩ := D.fm.1
  obtain ⟨_,r,n⟩ := D.hm
  obtain ⟨x,h⟩ := (m.1.1 _).mp ((e X).mpr hx)
  obtain ⟨z,j⟩ := (n.1.1 _).mp ((r X).mpr hx)
  obtain ⟨_,d,f,g,a,_,_,_,_,w,_⟩ := (I.2 x z).mp (D.mem _ _ _ h j)
  exact ⟨_,_,_,_,_,h,z,j,w⟩

theorem properties (h : Out E F H X x d f g a) :
    setIncl E x o ∧ Binary E o d ∧ Binary E o f ∧ Binary E o g ∧ Binary E o a ∧
    Matrix E o p k x d f g a := by
  obtain ⟨hx,z,hz,w⟩ := h
  obtain ⟨u,_,_,_,_,h1,h2,h3,h4,v,m⟩ := (I.2 x z).mp (D.mem _ _ _ hx hz)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := packInj C.Z w v
  exact ⟨u,h1,h2,h3,h4,m⟩

omit I in
private theorem litAt (h : Out E F H X x d f g a) (b) :
    Lit E o ν F H X (ν (index b)) ↔ View E ν x d f g a b := by
  rw [litIff C D h]
  exact ⟨fun t => t _ rfl,fun t b' e => indexInj (numInj C.wf C.N e) ▸ t⟩

private theorem localLit (i : M) (hx : setIncl E X o) : ∃ n : ℕ, ∀ Y, setIncl E Y o →
    Nearby E X Y (ν n) → (Lit E o ν F H X i ↔ Lit E o ν F H Y i) := by
  by_cases e : ∃ b, i = ν (index b)
  · obtain ⟨b,rfl⟩ := e
    obtain ⟨x,d,f,g,a,h⟩ := outputs D I hx
    rcases b with j|⟨l,j,k⟩
    · obtain ⟨m,hm,v⟩ := D.fm.2.2 _ _ h.1 _ (C.N.2.2 (j+1))
      obtain ⟨n,rfl⟩ := atNum C _ hm
      refine ⟨n,?_⟩
      intro Y hy r
      obtain ⟨y,_,_,_,_,w⟩ := outputs D I hy
      rw [litAt C D h,litAt C D w]
      exact v _ _ w.1 r _ ((ltNum C _ _).mpr (Nat.lt_succ_self j))
    · obtain ⟨z,hz,pz⟩ := h.2
      obtain ⟨m,hm,v⟩ := D.hc _ _ hz _ (C.N.2.2 (max j k+1))
      obtain ⟨n,rfl⟩ := atNum C _ hm
      refine ⟨n,?_⟩
      intro Y hy r
      obtain ⟨y,d',f',g',a',w⟩ := outputs D I hy
      rw [litAt C D h,litAt C D w]
      obtain ⟨z',hz',pz'⟩ := w.2
      obtain ⟨_,_,_,_,_,_,_,_,p,q,h0,h1,h2,h3⟩ := v _ _ hz' r
      obtain ⟨rfl,rfl,rfl,rfl⟩ := packInj C.Z pz p
      obtain ⟨rfl,rfl,rfl,rfl⟩ := packInj C.Z pz' q
      have t : NearRel E (![d,f,g,a] l) (![d',f',g',a'] l) (ν (max j k+1)) := by
        fin_cases l
        · exact h0
        · exact h1
        · exact h2
        · exact h3
      exact t _ _ ((ltNum C _ _).mpr (Nat.lt_succ_of_le (le_max_left _ _)))
        ((ltNum C _ _).mpr (Nat.lt_succ_of_le (le_max_right _ _)))
  · have all (Y) (hy : setIncl E Y o) : Lit E o ν F H Y i := by
      obtain ⟨_,_,_,_,_,h⟩ := outputs D I hy
      exact (litIff C D h i).mpr fun b t => (e ⟨b,t⟩).elim
    exact ⟨0,fun Y hy _ => iff_of_true (all X hx) (all Y hy)⟩

theorem coded (A : SetTheory.models E Core.ZFC) :
    ∃ Y, Maps E Y o o ∧ ∃ y, Digits E ν Y y ∧
      ∀ X, setIncl E X o → ∀ b, read (decode y) (bits E ν X) b = true ↔ Lit E o ν F H X (ν (index b)) := by
  have dl : Reflection.Def₂ E (Lit E o ν F H) := litD o ν F H
  exact encode C dl (fun i => uniform C A dl (ν i) (fun _ => localLit C D I _))

private theorem distinguish {Y : M} (hx : setIncl E X o) (hy : setIncl E Y o)
    (e : ∀ i, Lit E o ν F H X (ν i) ↔ Lit E o ν F H Y (ν i)) : X = Y := by
  obtain ⟨x,d,f,g,a,h⟩ := outputs D I hx
  obtain ⟨y,d',f',g',a',h'⟩ := outputs D I hy
  obtain ⟨u,b,c,r,s,_⟩ := properties C D I h
  obtain ⟨u',b',c',r',s',_⟩ := properties C D I h'
  have eq (l) := (litAt C D h l).symm.trans ((e _).trans (litAt C D h' l))
  have xy := bitsExt C u u' (funext fun i => Bool.eq_iff_iff.mpr
    ((bits_eq _ _).trans ((eq (.inl i)).trans (bits_eq _ _).symm)))
  have comp (l : Fin 4) (v : Binary E o (![d,f,g,a] l)) (w : Binary E o (![d',f',g',a'] l)) :
      ![d,f,g,a] l = ![d',f',g',a'] l := by
    apply binaryExt C.Z v w
    intro i j hi hj
    obtain ⟨m,rfl⟩ := atNum C _ hi
    obtain ⟨n,rfl⟩ := atNum C _ hj
    exact eq (.inr (l,m,n))
  have ed : d = d' := comp 0 b b'
  have ef : f = f' := comp 1 c c'
  have eg : g = g' := comp 2 r r'
  have ea : a = a' := comp 3 s s'
  subst y d' f' g' a'
  obtain ⟨z,hz,w⟩ := h.2
  obtain ⟨z',hz',w'⟩ := h'.2
  obtain rfl := (packExists C.Z _ _ _ _).unique w w'
  exact D.inj _ _ _ _ h.1 h'.1 hz hz'

variable {T : Tables}
variable (code : ∀ X, setIncl E X o → ∀ b, read T (bits E ν X) b = true ↔ Lit E o ν F H X (ν (index b)))
include code
theorem injTable (A : SetTheory.models E Core.ZFC) : Function.Injective (read T) := by
  classical
  intro x y e
  funext k
  by_contra ne
  let L := Lit E o ν F H
  have dl : Reflection.Def₂ E L := litD o ν F H
  let P := fun X Y v t => E t v ∧ ¬ (E (ν k) X ↔ E (ν k) Y) ∧
    ∀ i, E i t → (L X i ↔ L Y i)
  have dp : DefFour E P := by
    intro α X Y v t
    have aux (k X Y v t : Fin 5) : Reflection.D E (fun s => E (s t) (s v) ∧
        ¬ (E (s k) (s X) ↔ E (s k) (s Y)) ∧ ∀ i, E i (s t) → (L (s X) i ↔ L (s Y) i)) := by
      deriveMap
      all_goals apply biD <;> first | apply Reflection.D.mem | apply dl
    exact (aux 0 1 2 3 4).sub ![.inr (ν k),.inl X,.inl Y,.inl v,.inl t]
  have loc (j : ℕ) : ∃ m : ℕ, ∀ X Y, setIncl E X o → setIncl E Y o →
      (∀ i < m, bits E ν X i = x i) → (∀ i < m, bits E ν Y i = y i) → (L X (ν j) ↔ L Y (ν j)) := by
    by_cases ex : ∃ b, j = index b
    · obtain ⟨b,rfl⟩ := ex
      have a (U) (z : Cantor) (h : ∀ i < (T b).1, bits E ν U i = z i) :
          read T (bits E ν U) b = read T z b := congrArg (T b).2 (funext fun i => h _ i.isLt)
      refine ⟨(T b).1,fun X Y hx hy f g => ?_⟩
      unfold L
      rw [← code X hx b,← code Y hy b,a _ _ f,a _ _ g,e]
    · have all (U) (hu : setIncl E U o) : L U (ν j) := by
        obtain ⟨_,_,_,_,_,w⟩ := outputs D I hu
        exact (litIff C D w _).mpr fun b t => (ex ⟨b,numInj C.wf C.N t⟩).elim
      exact ⟨0,fun X Y hx hy _ _ => iff_of_true (all _ hx) (all _ hy)⟩
  choose m hm using loc
  have h (n : ℕ) : ∃ l : ℕ, ∀ X Y, setIncl E X o → setIncl E Y o →
      (∀ i < l, bits E ν X i = x i) → (∀ i < l, bits E ν Y i = y i) → P X Y (ν (n+1)) (ν n) := by
    let l := max (k+1) ((Finset.range n).sup m)
    have kl : k < l := Nat.lt_of_succ_le (le_max_left _ _)
    refine ⟨l,fun X Y hx hy f g => ⟨(ltNum C _ _).mpr (Nat.lt_succ_self _),?_,?_⟩⟩
    · intro r
      exact ne ((f _ kl).symm.trans ((Bool.eq_iff_iff.mpr
        ((bits_eq _ _).trans (r.trans (bits_eq _ _).symm))).trans (g _ kl)))
    · intro i hi
      obtain ⟨j,rfl⟩ := atNum C _ ((omegaOrder E C.Z o C.ho).1 _ (C.N.2.2 _) _ hi)
      have le : m j ≤ l := le_trans (Finset.le_sup (f := m) (Finset.mem_range.mpr
        ((ltNum C _ _).mp hi))) (le_max_right _ _)
      exact hm j X Y hx hy (fun i a => f i (a.trans_le le)) (fun i a => g i (a.trans_le le))
  obtain ⟨X,Y,hx,hy,_,_,t,_,ht,r⟩ := reflectChain C A o dp x y ν C.N.2.2 h
  have eq := distinguish C D I hx hy (fun j => by
    obtain ⟨n,f,le⟩ := grows C ht (fun i => (r i).1) (j+1)
    exact (r (j+1)).2.2 _ (by rw [f]; exact (ltNum C _ _).mpr le))
  exact (r 0).2.1 (by rw [eq])

omit D I code C
omit [Nonempty M] in
private theorem changeLink {V W : Bits M} {Y : Set M} {t v : Rows M}
    (a : Good E o V Y p t) (b : Good E o V Y p v)
    (l : Link E o V p v t) (irr : ¬ E o o)
    (agree : ∀ j, j ≠ 6 → ∀ i ∈ v 1, ∀ k ∈ v 1, E i o → E k o → (V j i k ↔ W j i k)) :
    Link E o W p v t := by
  have eq (r : Rows M) (sub : ∀ i, r (i+2) ⊆ v 1)
      (q : Bernstein.Test) (n) (s : ℕ → M) (known : ∀ i, E (s i) o → s i ∈ v 1) :
      eval E o V r n s q ↔ eval E o W r n s q := by
    induction q generalizing n s with
    | eq | mem => rfl
    | bit j i k =>
      simp only [Approx.eval,useY]
      apply and_congr_right
      intro hi
      apply and_congr_right
      intro hk
      split
      · rfl
      · exact agree j ‹_› _ (known i hi) _ (known k hk) hi hk
    | neg q ih => exact not_congr (ih n s known)
    | conj q r ih jh => exact and_congr (ih n s known) (jh n s known)
    | ex q ih =>
      simp only [Approx.eval]
      apply exists_congr
      intro x
      apply and_congr_right
      intro hx
      apply ih
      rintro (_|i) hi
      · exact sub n hx
      · exact known i hi
  have sub (i) := (a.2.2.1 i).trans l.1.1
  have init : ∀ _ : ℕ, E o o → o ∈ v 1 := fun _ h => (irr h).elim
  have transfer (q : Bernstein.Test) (n) (s : ℕ → M) (known : ∀ i, E (s i) o → s i ∈ v 1) :
      stable E o V t v n s q → stable E o W t v n s q := by
    induction q generalizing n s with
    | eq | mem | bit => exact id
    | neg q ih => exact ih n s known
    | conj q r ih jh => exact fun h => ⟨ih n s known h.1,jh n s known h.2⟩
    | ex q ih =>
      rintro ⟨e,u,w⟩
      refine ⟨(eq t sub _ n s known).symm.trans (e.trans (eq v b.2.2.1 _ n s known)),u,?_⟩
      intro x hx
      obtain ⟨hf,h1,h2,h⟩ := w x hx
      refine ⟨hf,h1,h2,ih _ _ ?_ h⟩
      rintro (_|i) hi
      · exact sub n hx
      · exact known i hi
  exact ⟨l.1,mt (eq t sub p 0 _ init).mpr l.2.1,transfer p 0 _ init l.2.2⟩

private theorem badSequence (Z : modelsZF E) (wf : WellFounded E) (ho : leastInductive E o)
    (N : Numerals E o ν) {V : Bits M} {Y : Set M}
    (bad : ¬ Test.holds E o (useY V Y) (fun _ => o) p) :
    ∃ B, ∃ u : ℕ → M, (∀ i, E (u i) B) ∧
      (∀ i, Good E o V Y p (rowsOf E ν (u i))) ∧
      ∀ i, Link E o V p (rowsOf E ν (u (i+1))) (rowsOf E ν (u i)) := by
  obtain ⟨t,h,_⟩ := goodExists (E := E) (o := o) V Y p (B := ∅)
    ⟨Set.finite_empty,Set.empty_subset _⟩
  let S := {t : Rows M // Good E o V Y p t}
  have next (v : S) : ∃ w : S, Link E o V p w.val v.val := by
    obtain ⟨w,g,l⟩ := goodNext Z wf v.property bad
    exact ⟨⟨w,g⟩,l⟩
  choose f hf using next
  let r : ℕ → S := Nat.rec ⟨t,h⟩ (fun _ v => f v)
  obtain ⟨B,s⟩ := rowSpace Z wf ho N
  choose u hu e using fun i => s _ p V Y (r i).property
  refine ⟨B,u,hu,fun i => ?_,fun i => ?_⟩
  · rw [e]
    exact (r i).property
  · rw [e,e]
    exact hf (r i)

private theorem badD (o k F H : M) (ν : ℕ → M) (p : Bernstein.Test) :
    DefFour E (fun X _ v t => ∀ x d f g a, Out E F H X x d f g a →
      Link E o (Test.oracles E k x d f g a o) p (rowsOf E ν v) (rowsOf E ν t)) := by
  intro α X _ v t
  have aux (o k F H X v t : Fin 7) : Reflection.D E (fun s => ∀ x d f g a,
      Out E (s F) (s H) (s X) x d f g a →
      Link E (s o) (Test.oracles E (s k) x d f g a (s o)) p
        (rowsOf E ν (s v)) (rowsOf E ν (s t))) := by
    deriveMap
    all_goals first | apply outD | apply linkD
  exact (aux 0 1 2 3 4 5 6).sub ![.inr o,.inr k,.inr F,.inr H,.inl X,.inl v,.inl t]

include C D I code
/-- A failed universal test gives a chain of finite approximations. Each edge
reads finitely many digits, so reflection contradicts the internal matrix. -/
private theorem membership (A : SetTheory.models E Core.ZFC) {r : Set ℕ}
    (hk : ∀ i, E (ν i) k ↔ i ∈ r) (z : Cantor) : read T z ∈ Ackermann.sectionSet p r := by
  intro y
  by_contra bad
  let b := read T z
  let inv := Function.invFun ν
  have invN (i) : inv (ν i) = i := Function.leftInverse_invFun (numInj C.wf C.N) i
  let V : Bits M := fun j i l => Ackermann.predicates r b y j (inv i) (inv l)
  obtain ⟨v⟩ := Ackermann.enumeration C.Z C.wf C.ho C.N
  have fail : ¬ Test.holds E o (useY V (ν '' y)) (fun _ => o) p := by
    apply mt _ bad
    refine (Ackermann.holdsCorrect C.Z C.wf C.ho C.N v ?_ (fun _ => 0) p).mp
    intro j i l
    simp only [useY,V,invN]
    split
    · subst j
      exact (numInj C.wf C.N).mem_set_image
    · rfl
  obtain ⟨B,u,hu,good,run⟩ := badSequence C.Z C.wf C.ho C.N fail
  let P := fun X (_ : M) v t => ∀ x d f g a, Out E F H X x d f g a →
    Link E o (Test.oracles E k x d f g a o) p (rowsOf E ν v) (rowsOf E ν t)
  have step (n) : ∃ m : ℕ, ∀ X Y, setIncl E X o → setIncl E Y o →
      (∀ j < m, bits E ν X j = z j) → (∀ j < m, bits E ν Y j = z j) →
      P X Y (u (n+1)) (u n) := by
    obtain ⟨l,hl⟩ := ((good (n+1)).1.1.image inv).bddAbove
    obtain ⟨m,hm⟩ := finiteDepth T (l+1)
    refine ⟨m,?_⟩
    intro X _ hx _ near _ x d f g a out
    apply changeLink (good n) (good (n+1)) (run n) (C.wf.irrefl.irrefl o)
    intro j hj i hi t ht io tmem
    obtain ⟨s,rfl⟩ := atNum C _ io
    obtain ⟨q,rfl⟩ := atNum C _ tmem
    have hs : s < l+1 := Nat.lt_succ_of_le (by simpa only [invN] using hl (Set.mem_image_of_mem inv hi))
    have hq : q < l+1 := Nat.lt_succ_of_le (by simpa only [invN] using hl (Set.mem_image_of_mem inv ht))
    have digit (w) (e : read T (bits E ν X) w = b w) :
        b w = true ↔ View E ν x d f g a w := by
      rw [← e,code _ hx,litAt C D out]
    have eq := hm _ _ near
    simp only [V,invN]
    fin_cases j
    · exact (hk s).symm
    · exact digit (.inl s) (eq.1 s hs)
    · exact digit (.inr (0,s,q)) (eq.2 0 s hs q hq)
    · exact digit (.inr (1,s,q)) (eq.2 1 s hs q hq)
    · exact digit (.inr (2,s,q)) (eq.2 2 s hs q hq)
    · exact digit (.inr (3,s,q)) (eq.2 3 s hs q hq)
    · exact (hj rfl).elim
  obtain ⟨X,_,hx,_,t,gt,w,hw,bd,edges⟩ :=
    reflectChain C A B (badD o k F H ν p) z z u hu step
  obtain ⟨x,d,f,g,a,h⟩ := outputs D I hx
  obtain ⟨_,_,_,_,_,mat⟩ := properties C D I h
  obtain ⟨R,rel⟩ := linkGraph C.Z ν p o k x d f g a B
  have br : AbsoluteTree.Branch E B R t := by
    refine ⟨o,C.ho,gt,?_⟩
    intro i hi
    obtain ⟨j,rfl⟩ := atNum C _ hi
    exact ⟨_,C.N.2.2 _,C.N.2.1 j,_,bd j,_,bd (j+1),hw _,hw _,
      (rel _ _).mpr ⟨bd _,bd _,edges j x d f g a h⟩⟩
  obtain ⟨Y,hY,e⟩ := fromBranch C.Z C.wf C.ho C.N rel br
  have eq : useY (Test.oracles E k x d f g a o) {i | E i Y} = Test.oracles E k x d f g a Y := by
    funext j i l
    fin_cases j <;> rfl
  rw [eq] at e
  exact e (mat _ hY)

omit D I code
include C
theorem toValid (A : SetTheory.models E Core.ZFC) {r : Set ℕ}
    (hk : ∀ i, E (ν i) k ↔ i ∈ r) (defG : Interprets E o p k G)
    (h : ¬ ThinProduct E o G) :
    ∃ Y, Maps E Y o o ∧ ∃ y, Digits E ν Y y ∧ Valid p r y := by
  obtain ⟨F,H,f,g,c,m,j⟩ := not_not.mp h
  have fam : Family E o G F H := ⟨f,g,c,m,j⟩
  obtain ⟨Y,hY,y,dy,l⟩ := coded C fam defG A
  exact ⟨Y,hY,y,dy,membership C fam defG l A hk,injTable C fam defG l A⟩
end InternalMap

theorem predicate : Effective.RealPredicate.{u} := by
  intro p r
  refine ⟨_,Effective.validPi r p,?_⟩
  intro M _ E A wf o ho ν N k _ hk G defG x
  have C : InternalMap.Context E o ν :=
    ⟨fun σ h => A σ (Set.mem_insert_of_mem _ h),wf,ho,N⟩
  constructor
  · exact InternalMap.toValid C A hk defG
  · rintro ⟨Y,hY,y,dy,good⟩
    exact InternalMap.ofValid C A hk defG hY dy good

theorem normalForm_conditional (compute : D01_13.Expected.computeTable.{u}) :
    Expected.normalForm.{u} :=
  Effective.normalOfPredicate compute predicate

theorem transfer_conditional (compute : D01_13.Expected.computeTable.{u})
    (relative : D01_13.Expected.relativeTests.{u}) : Expected.transfer.{u} :=
  transferOfNormalForm relative (normalForm_conditional compute)

end PC2D1.FND06.ThinAbsoluteness

universe v8_closure_311403bd8ed035c9_u0
theorem _root_.«PC2D1».«FND06».«ThinAbsoluteness».«normalForm» : _root_.«PC2D1».«FND06».«ThinAbsoluteness».«Expected».«normalForm».{v8_closure_311403bd8ed035c9_u0} :=
  @_root_.«PC2D1».«FND06».«ThinAbsoluteness».«normalForm_conditional».{v8_closure_311403bd8ed035c9_u0} (@_root_.«PC2D1».«FND06».«D01_13».«computeTable».{v8_closure_311403bd8ed035c9_u0})
theorem _root_.«PC2D1».«FND06».«ThinAbsoluteness».«preserveSize» : _root_.«PC2D1».«FND06».«ThinAbsoluteness».«Expected».«preserveSize».{v8_closure_311403bd8ed035c9_u0} :=
  @_root_.«PC2D1».«FND06».«ThinAbsoluteness».«preserveSize_conditional».{v8_closure_311403bd8ed035c9_u0}
theorem _root_.«PC2D1».«FND06».«ThinAbsoluteness».«tables» : _root_.«PC2D1».«FND06».«ThinAbsoluteness».«Expected».«tables» :=
  @_root_.«PC2D1».«FND06».«ThinAbsoluteness».«tables_conditional»
theorem _root_.«PC2D1».«FND06».«ThinAbsoluteness».«transfer» : _root_.«PC2D1».«FND06».«ThinAbsoluteness».«Expected».«transfer».{v8_closure_311403bd8ed035c9_u0} :=
  @_root_.«PC2D1».«FND06».«ThinAbsoluteness».«transfer_conditional».{v8_closure_311403bd8ed035c9_u0} (@_root_.«PC2D1».«FND06».«D01_13».«computeTable».{v8_closure_311403bd8ed035c9_u0}) (@_root_.«PC2D1».«FND06».«D01_13».«relativeTests».{v8_closure_311403bd8ed035c9_u0})
