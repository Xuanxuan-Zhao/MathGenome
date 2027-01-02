import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.AbsoluteTree
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Recursion
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02
import Batteries.Tactic.OpenPrivate

universe u
namespace PC2D1.FND06.AbsoluteTree
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute
open Core.Recursion
open private dcReal relationOf from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_02

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {A R f : M}

private theorem forgetChoice (H : SetTheory.models E Core.ZFC) : modelsZF E :=
  fun σ h => H σ (Set.mem_insert_of_mem _ h)

private theorem noBranch (H : modelsZF E) (wf : minimalProperty E A R)
    (b : Branch E A R f) : False := by
  obtain ⟨o,ho,hf,step⟩ := b
  obtain ⟨B,hB,_⟩ := existsRange E H f
  have inc : incl E B A := by
    intro x hx
    obtain ⟨n,v⟩ := (hB x).mp hx
    have hn := (hf.1.1 n).mpr ⟨x,v⟩
    obtain ⟨_,_,_,a,ha,_,_,va,_⟩ := step n hn
    exact (hf.1.2 n hn).unique va v ▸ ha
  have ne : ∃ x, E x B := by
    obtain ⟨n,hn,_⟩ := ho.1.1
    obtain ⟨x,v⟩ := (hf.1.1 n).mp hn
    exact ⟨x,(hB x).mpr ⟨n,v⟩⟩
  obtain ⟨x,hx,minimal⟩ := wf B inc ne
  obtain ⟨n,v⟩ := (hB x).mp hx
  have hn := (hf.1.1 n).mpr ⟨x,v⟩
  obtain ⟨m,_,_,a,_,y,_,va,vy,r⟩ := step n hn
  rw [(hf.1.2 n hn).unique va v] at r
  exact minimal y ((hB y).mpr ⟨m,vy⟩) r

theorem criterion : Expected.criterion.{u} := by
  intro N _ F H A R
  have Z := forgetChoice H
  refine ⟨fun wf ⟨_,b⟩ => noBranch Z wf b,?_⟩
  intro h B inc ne
  by_contra bad
  obtain ⟨a,ha⟩ := ne
  let p : Form (Option (Option (Fin 1))) := Core.eval (some (some 0)) none (some none)
  have real (x y : N) : instanceRel F p (fun _ => R) x y ↔ graphValue F R y x :=
    (graphFormulas F (fun i : Option (Option (Fin 1)) =>
      i.elim y (fun j => j.elim x (fun _ => R))) (some (some 0)) none (some none)).2.1
  obtain ⟨T,rel,ht⟩ := relationOf Z B B _ _ _ real
  have serial (x) (hx : F x B) : ∃ y, F y B ∧ graphValue F T x y := by
    by_contra fail
    exact bad ⟨x,hx,fun y hy r => fail ⟨y,hy,(ht x y).mpr ⟨hx,hy,r⟩⟩⟩
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists F Z
  have dc := acImpliesDC F Z (H _ (Set.mem_insert _ _))
  obtain ⟨f,hf,_,step⟩ := dcReal.mp dc o ho B T ⟨⟨a,ha⟩,rel,serial⟩ a ha
  apply h
  refine ⟨f,o,ho,hf,?_⟩
  intro n hn
  obtain ⟨m,hm,s,x,hx,y,hy,v,w,t⟩ := step n hn
  exact ⟨m,hm,s,x,inc x hx,y,inc y hy,v,w,((ht x y).mp t).2.2⟩

private theorem minimalOfRanking (H : modelsZF E) (r : Ranking E A R f) :
    minimalProperty E A R := by
  intro B inc ne
  let p : Form (Option (Option (Fin 1))) := Core.eval (some (some 0)) (some none) none
  have real (x y : M) : instanceRel E p (fun _ => f) x y ↔ graphValue E f x y :=
    (graphFormulas E (fun i : Option (Option (Fin 1)) =>
      i.elim y (fun j => j.elim x (fun _ => f))) (some (some 0)) (some none) none).2.1
  obtain ⟨C,hC,_⟩ := exactImage E H p (fun _ => f) B (by
    intro x hx
    simp only [real]
    exact r.1.1.2 x (inc x hx))
  simp only [real] at hC
  obtain ⟨a,ha⟩ := ne
  obtain ⟨b,hb⟩ := (r.1.1.1 a).mp (inc a ha)
  obtain ⟨y,hy,minimal⟩ := (foundationSemantics E).mp (H _ (by simp [Core.ZF]))
    C ⟨b,(hC b).mpr ⟨a,ha,hb⟩⟩
  obtain ⟨x,hx,v⟩ := (hC y).mp hy
  refine ⟨x,hx,?_⟩
  intro i hi e
  obtain ⟨z,w⟩ := (r.1.1.1 i).mp (inc i hi)
  exact minimal z ((r.2 x (inc x hx) y v).2 i (inc i hi) e z w) ((hC z).mpr ⟨i,hi,w⟩)

theorem absolute : Expected.absolute.{u} := by
  intro N _ F H S hS A R
  let _ : Nonempty S := ⟨A⟩
  have I : SetTheory.models (sub F S) Core.ZFC := hS.2.2
  have d : Down F S := hS.2.1
  have Z := forgetChoice H
  have W := forgetChoice I
  have branchUp (f : S) (b : Branch (sub F S) A R f) :
      Branch F A.val R.val f.val := by
    obtain ⟨o,ho,hf,step⟩ := b
    have common := omegaUp Z d ho (fun n hn => ((omegaOrder _ W o ho).2 n hn).2.2.1)
    refine ⟨o.val,common,(graphIff d f o).mp hf,?_⟩
    intro n hn
    let i : S := ⟨n,d _ _ hn o.property⟩
    obtain ⟨m,hm,s,x,hx,y,hy,v,w,t⟩ := step i hn
    exact ⟨m.val,hm,nextUp d s,x.val,hx,y.val,hy,(valueIff d f i x).mp v,
      (valueIff d f m y).mp w,(valueIff d R y x).mp t⟩
  have rankUp (f : S) (r : Ranking (sub F S) A R f) :
      Ranking F A.val R.val f.val := by
    refine ⟨(graphIff d f A).mp r.1,?_⟩
    intro x hx y v
    let a : S := ⟨x,d _ _ hx A.property⟩
    let b : S := ⟨y,(valueMem d (f := f) v).2⟩
    obtain ⟨ord,dec⟩ := r.2 a hx b ((valueIff d f a b).mpr v)
    refine ⟨(ordIff Z d b).mp ord,?_⟩
    intro i hi e z w
    let j : S := ⟨i,d _ _ hi A.property⟩
    let c : S := ⟨z,(valueMem d (f := f) w).2⟩
    exact dec j hi ((valueIff d R j a).mpr e) c ((valueIff d f j c).mpr w)
  have wf : minimalProperty (sub F S) A R ↔ minimalProperty F A.val R.val := by
    constructor
    · intro h
      obtain ⟨f,hf,lab⟩ := PC2D1.FND06.Recursion.treeRank _ W A R h
      exact minimalOfRanking Z (rankUp f ⟨hf,fun x hx y v =>
        ⟨(lab x hx y v).1,(lab x hx y v).2.2⟩⟩)
    · intro h
      apply (criterion _ I A R).mpr
      rintro ⟨f,b⟩
      exact noBranch Z h (branchUp f b)
  refine ⟨wf,?_,branchUp,rankUp⟩
  exact not_iff_not.mp (((criterion _ I A R).symm.trans wf).trans
    (criterion _ H A.val R.val))

end PC2D1.FND06.AbsoluteTree
