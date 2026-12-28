import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.StoneConverse
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.StoneData
import Batteries.Tactic.OpenPrivate

universe w
open JointFoundations.FND02.Core JointFoundations.FND07.Core
open JointFoundations.FND07.Topology JointFoundations.FND07.Stone
namespace JointFoundations.FND07
open private FND02.extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private BooleanProof.satEx BooleanProof.satAnd BooleanProof.satEval BooleanProof.satMem
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C04_01

private theorem zeroFiber {M : Type w} [Nonempty M] {E : M → M → Prop}
    (H : modelsZF E) (B f x : M) :
    ∃ I, ∀ a, E a I ↔ E a B ∧ ∃ U, graphValue E f a U ∧ ¬ E x U := by
  have neg (s : Option (Option (Fin 2)) → M) (p : FND02.Form (Option (Option (Fin 2)))) :
      satisfies E p.not s ↔ ¬ satisfies E p s :=
    by
      let := interpret E
      exact FirstOrder.Language.Formula.realize_not
  obtain ⟨I,hI,_⟩ := FND02.exactSubset E H (n := 2)
    (exist (eval (some (some 0)) (some none) none ⊓ (mem (some (some 1)) none).not)) ![f,x] B
  refine ⟨I, fun a => ?_⟩
  rw [hI]
  simp only [BooleanProof.satEx, BooleanProof.satAnd, BooleanProof.satEval, neg,
    BooleanProof.satMem, Option.elim]
  rfl

theorem stoneConverse : Specs.JointFoundations.FND07.stoneConverse_type.{w} := by
  intro M _ E H repr B z o m j n alg hn
  obtain ⟨X,T,C,e,i,s,c,f,_,cl,map,inj,_⟩ := repr B z o m j n alg
  obtain ⟨_,empty,_,inter,unionLaw,_⟩ := cl
  obtain ⟨graph,into,hz,ho,meet,joinLaw⟩ := map.1
  have lat := alg.1.1
  have inhabited : ∃ x, E x X := by
    by_contra h
    have eq : e = X := FND02.extSet H fun x =>
      ⟨fun a => (empty x a).elim, fun a => (h ⟨x,a⟩).elim⟩
    exact hn (inj z o X lat.1 lat.2.1 (eq ▸ hz) ho)
  obtain ⟨x,hx⟩ := inhabited
  obtain ⟨I,hI⟩ := zeroFiber H B f x
  have test {a U} (ha : E a B) (hu : graphValue E f a U) : E a I ↔ ¬ E x U := by
    rw [hI a]
    constructor
    · rintro ⟨_,V,hv,miss⟩
      exact (graph.1.2 a ha).unique hv hu ▸ miss
    · exact fun h => ⟨ha,U,hu,h⟩
  have sub : boolSubset E I B := fun a h => ((hI a).mp h).1
  refine ⟨I, ⟨⟨sub, (test lat.1 hz).mpr (empty x), ?_, ?_⟩,
    fun h => (test lat.2.1 ho).mp h hx⟩, ?_⟩
  · intro a b ha hb le
    obtain ⟨U,hu⟩ := (graph.1.1 a).mp ha
    obtain ⟨V,hv⟩ := (graph.1.1 b).mp (sub b hb)
    have eq := (inter U V U (into a U ha hu) (into b V (sub b hb) hv)).mp
      (meet a b a U V U ha (sub b hb) le hu hv hu)
    exact (test ha hu).mpr fun h => (test (sub b hb) hv).mp hb ((eq x).mp h).2
  · intro a b d ha hb hd
    obtain ⟨D,prod,_,closed⟩ := lat.2.2.2.1
    obtain ⟨p,hp,val⟩ := hd
    have hdB := closed p d ((prod p).mpr ⟨a,sub a ha,b,sub b hb,hp⟩) val
    obtain ⟨U,hu⟩ := (graph.1.1 a).mp (sub a ha)
    obtain ⟨V,hv⟩ := (graph.1.1 b).mp (sub b hb)
    obtain ⟨W,hw⟩ := (graph.1.1 d).mp hdB
    have eq := (unionLaw U V W (into a U (sub a ha) hu) (into b V (sub b hb) hv)).mp
      (joinLaw a b d U V W (sub a ha) (sub b hb) ⟨p,hp,val⟩ hu hv hw)
    exact (test hdB hw).mpr fun h =>
      ((eq x).mp h).elim ((test (sub a ha) hu).mp ha) ((test (sub b hb) hv).mp hb)
  · intro a b d ha hb hd h
    obtain ⟨U,hu⟩ := (graph.1.1 a).mp ha
    obtain ⟨V,hv⟩ := (graph.1.1 b).mp hb
    obtain ⟨W,hw⟩ := (graph.1.1 d).mp (sub d h)
    have eq := (inter U V W (into a U ha hu) (into b V hb hv)).mp
      (meet a b d U V W ha hb hd hu hv hw)
    by_cases u : E x U
    · exact Or.inr ((test hb hv).mpr fun v =>
        (test (sub d h) hw).mp h ((eq x).mpr ⟨u,v⟩))
    · exact Or.inl ((test ha hu).mpr u)

end JointFoundations.FND07
