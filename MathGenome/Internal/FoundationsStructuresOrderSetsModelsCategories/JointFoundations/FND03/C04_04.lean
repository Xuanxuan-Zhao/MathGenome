import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C04_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealQE
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealRing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.QE

open FirstOrder FirstOrder.Language FirstOrder.Ring
open JointFoundations.FND03.RingTranslation
open Specs.JointFoundations.FND03.RealQE
universe u
namespace JointFoundations.FND03

variable {T : expanded.Theory}

private theorem orderedComplete (hc : characterizes.{0} T)
    (he : EliminatesQuantifiers T) : Complete T := by
  apply Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
  constructor
  · let := model (K := ℝ) orderRel
    have : ℝ ⊨ T := (hc ℝ).mpr ⟨inferInstance, inferInstance, inferInstance,
      RealRing.realClosedReal, rfl⟩
    exact Theory.Model.isSatisfiable ℝ
  intro M N
  apply elementarilyEquivalent_iff.mpr
  intro p
  obtain ⟨q,hq,e⟩ := he 0 (Formula.relabel (Empty.elim : Empty → Fin 0) p)
  let := model (K := ℤ) orderRel
  have agree (K : Type) [Nonempty K] [s : expanded.Structure K] [h : K ⊨ T] :
      K ⊨ p ↔ q.Realize (default : Fin 0 → ℤ) := by
    obtain ⟨f,o,sr,rc,rfl⟩ := (hc K).mp h
    let := model (K := K) orderRel
    let i : ℤ ↪[expanded] K :=
      { toFun := fun z => (z : K)
        inj' := Int.cast_injective
        map_fun' := by
          intro n a x
          cases a
          · exact Int.cast_add _ _
          · exact Int.cast_mul _ _
          · exact Int.cast_neg _
          · exact Int.cast_zero
          · exact Int.cast_one
        map_rel' := by
          intro n a x
          cases a
          exact Int.cast_lt }
    have eq := hq.realize_embedding i (v := default) (xs := default)
    rw [Subsingleton.elim (i ∘ (default : Fin 0 → ℤ)) default] at eq
    refine Iff.trans ?_ ((e.realize_iff (v := (default : Fin 0 → K))).trans ?_)
    · rw [Formula.realize_relabel, Subsingleton.elim ((default : Fin 0 → K) ∘ (Empty.elim : Empty → Fin 0)) default]
      rfl
    · unfold Formula.Realize
      convert eq using 2
  exact (agree M).trans (agree N).symm

open RealRing

private theorem reductComplete (hc : characterizes.{u} T) (ht : Complete T) :
    Complete common.{u} := by
  apply Theory.IsMaximal.isComplete
  constructor
  · have aux (K : Type u) [Nonempty K] [s : expanded.Structure K] (h : K ⊨ T) :
        common.{u}.IsSatisfiable := by
      obtain ⟨f,o,sr,rc,rfl⟩ := (hc K).mp h
      let := compatibleRingOfRing K
      have : K ⊨ common.{u} := ⟨fun _ hp => hp K⟩
      exact Theory.Model.isSatisfiable K
    let M := Theory.ModelType.ulift.{0,0,0,u} ht.1.some
    exact aux M M.is_model
  intro p
  have transfer (q : Language.ring.Sentence)
      (h : T ⊨ᵇ (inclusion Binary).onSentence q) : q ∈ common.{u} := by
    intro K f o sr rc
    let := compatibleRingOfRing K
    let := model (K := K) orderRel
    have : (inclusion Binary).IsExpansionOn K := ⟨fun _ _ => rfl, fun a => Empty.elim a⟩
    have : K ⊨ T := (hc K).mpr ⟨f,o,sr,rc,rfl⟩
    exact ((inclusion Binary).realize_onSentence K q).mp (h.realize_sentence K)
  rcases ht.2 ((inclusion Binary).onSentence p) with h|h
  · exact Or.inl (transfer p h)
  · exact Or.inr (transfer p.not h)

private theorem canonical (K : Type u) [s : Language.ring.Structure K] [Nonempty K]
    [common.{u}.Model K] :
    ∃ (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K) (_ : IsRealClosed K),
      s = (compatibleRingOfRing K).toStructure := by
  obtain ⟨f,⟨c,rfl⟩,rc,o,sr,_⟩ := expansion.{u,u} K
  refine ⟨f,o,sr,rc,?_⟩
  apply Structure.ext
  · funext n a x
    cases a
    · exact c.funMap_add x
    · exact c.funMap_mul x
    · exact c.funMap_neg x
    · exact c.funMap_zero x
    · exact c.funMap_one x
  · funext n a
    exact Empty.elim a

private theorem reductElementary (hc : characterizes.{u} T) (hm : ModelComplete.{0,0,u} T)
    (K L : Type u) [s : Language.ring.Structure K] [t : Language.ring.Structure L]
    [Nonempty K] [Nonempty L] [common.{u}.Model K] [common.{u}.Model L]
    (i : K ↪[Language.ring] L) (n : ℕ) (p : TupleFormula Language.ring n) (x : Fin n → K) :
    p.Realize (i ∘ x) ↔ p.Realize x := by
  obtain ⟨f,o,sr,rc,rfl⟩ := canonical K
  obtain ⟨g,b,tr,rd,rfl⟩ := canonical L
  let := compatibleRingOfRing K
  let := compatibleRingOfRing L
  let := model (K := K) orderRel
  let := model (K := L) orderRel
  have : (inclusion Binary).IsExpansionOn K := ⟨fun _ _ => rfl, fun a => Empty.elim a⟩
  have : (inclusion Binary).IsExpansionOn L := ⟨fun _ _ => rfl, fun a => Empty.elim a⟩
  have : K ⊨ T := (hc K).mpr ⟨f,o,sr,rc,rfl⟩
  have : L ⊨ T := (hc L).mpr ⟨g,b,tr,rd,rfl⟩
  let j : K ↪[expanded] L :=
    { toFun := i
      inj' := i.injective
      map_fun' := fun a y => i.map_fun a y
      map_rel' := by
        intro m a y
        cases a
        exact embeddingOrder i (y 0) (y 1) }
  have left := (inclusion Binary).realize_onFormula p (v := i ∘ x)
  have right := (inclusion Binary).realize_onFormula p (v := x)
  rw [← left, ← right]
  exact hm (Theory.ModelType.of T K) (Theory.ModelType.of T L) j n
    ((inclusion Binary).onFormula p) x

theorem realClosedFields : Specs.JointFoundations.FND03.realClosedFields_type.{u} := by
  obtain ⟨T,h₀,h,qe⟩ := RealQE.realQE.{u}
  have ht := orderedComplete h₀ qe
  have hm : ModelComplete.{0,0,u} T := modelCompleteOfQE qe
  exact ⟨⟨T,h₀,h,qe,ht,hm⟩, reductComplete h ht,
    fun M N => reductElementary h hm M N, nonElimination⟩

end JointFoundations.FND03
