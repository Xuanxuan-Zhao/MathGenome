import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_06
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C05_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Metatheory

open FirstOrder FirstOrder.Language
namespace JointFoundations.FND02
open Core Core.Truth Core.Constructible Core.Absolute Core.Omega Codes Codes.Grid

private theorem asRelation {M : Type} [S : L.Structure M] :
    ∃ E : M → M → Prop, Core.interpret E = S := by
  refine ⟨fun x y => S.RelMap symbol ![x,y], ?_⟩
  apply Structure.ext
  · funext n f
    exact nomatch f
  · funext n r v
    obtain ⟨rfl⟩ := r
    change S.RelMap symbol ![v 0,v 1] = S.RelMap symbol v
    congr 1
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem relationModel (T : L.Theory) (hc : Core.Con T) :
    ∃ (M : Type) (h : Nonempty M) (E : M → M → Prop), letI := h
      ∀ σ ∈ T, Core.satisfies E σ default := by
  obtain ⟨M⟩ := (con_iff_model.{0} T).mp hc
  obtain ⟨E,he⟩ := asRelation (M := M)
  refine ⟨M,inferInstance,E,fun σ hs => ?_⟩
  unfold Core.satisfies
  rw [he]
  exact Theory.realize_sentence_of_mem T hs

private theorem makeConModel {M : Type} [Nonempty M] (E : M → M → Prop) (T : L.Theory)
    (h : ∀ σ ∈ T, Core.satisfies E σ default) : T.IsSatisfiable := by
  let _ := Core.interpret E
  have : M ⊨ T := ⟨h⟩
  exact Theory.Model.isSatisfiable M

open private memReal eqReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

private theorem chOfGCH {M : Type} [Nonempty M] {E : M → M → Prop}
    {o : M} (ho : leastInductive E o) (io : isInitial E o)
    (hg : Core.satisfies E Core.GCH default) :
    Core.satisfies E Core.CH default := by
  rw [Core.GCH,sat_all] at hg
  have h := hg o
  rw [sat_imp] at h
  have g := h ((sizeRealize E _ none none).2.2.2.mpr ⟨io,o,ho,fun _ hx => hx⟩)
  rw [sat_ex] at g
  obtain ⟨l,hl⟩ := g
  obtain ⟨hs,hp⟩ := (sat_inf ..).mp hl
  rw [Core.CH,sat_ex]
  refine ⟨o,(sat_inf ..).mpr ⟨?_,(sat_ex ..).mpr ⟨l,(sat_inf ..).mpr ⟨?_,hp⟩⟩⟩⟩
  · let _ := Core.interpret E
    simp only [Core.satisfies,Core.omegaSet,Core.inductiveSet,Core.ball,Core.bex,Core.empty,
      Core.successor,Core.subset,univClause,existClause,Formula.realize_inf,Formula.realize_not,
      Formula.realize_sup,Formula.realize_imp,Formula.realize_iff,memReal,eqReal,Option.elim]
    exact ho
  · exact (successorRealize E _ none none).2.1.mpr
      ⟨o,ho,(successorRealize E _ (some none) none).1.mp hs⟩

open Core.Canonical

/-- Use agreement at ordinal indices to interpret the very same formula
inside the class it defines. No external induction over model ordinals. -/
private theorem selfConstructible {M : Type} [Nonempty M] {E : M → M → Prop}
    {P : Programs} {o : M} {D : Machine E o} (C : Context D P)
    {K : Set M} [Nonempty K] (model : Core.innerModel E Core.ZF K)
    (memK : ∀ x : K, Core.satisfies E (Core.Constructible.inL P ()) (fun _ => x.val))
    (st : Stages E K P) {w : K} {I : Machine (sub E K) w} (J : Context I P) :
    Core.satisfies (sub E K) (Core.Constructible.vEqualsL P) default := by
  rw [Core.Constructible.vEqualsL,sat_all]
  intro x
  apply (inL_iff_level J _ _ w).mpr
  obtain ⟨i,m,stage,hx⟩ := (inL_iff_level C _ _ w.val).mp (memK x)
  have laws := hierarchyLaws C false false w.val
  have ord := (laws.2.1 i m stage).1
  let j : K := ⟨i,model.2.1 i ((Reflection.ordIff E i).mpr ord)⟩
  obtain ⟨_,existsLevel,absoluteLevel⟩ := st.2.2.2 false false w j
  obtain ⟨n,hn,_⟩ := existsLevel ord
  have eq := (laws.1 i ord).unique stage ((absoluteLevel n).mp hn)
  rw [eq] at hx
  exact ⟨j,n,hn,hx⟩

theorem conConstructible : Specs.JointFoundations.FND02.conConstructible_type := by
  obtain ⟨P,F,hF,base⟩ := condensation.{0}
  refine ⟨P,fun E H => (base E H).1,?_⟩
  intro hc
  obtain ⟨M,neM,E,H⟩ := relationModel Core.ZF hc
  change modelsZF E at H
  obtain ⟨_,agree,_,model,ne,selected⟩ := base E H
  let K := {x : M | Core.satisfies E (Core.Constructible.inL P ()) (fun _ => x)}
  let _ : Nonempty K := ne
  let R := sub E K
  have z : modelsZF R := model.2.2
  obtain ⟨o,ho,hw,_,⟨D,l,r,_,I,A,_⟩,st⟩ := agree K model.1 (fun σ h => z σ (hF h))
  have J : Context I P := ⟨z,ho,A.1,A.2.1⟩
  have vl := selfConstructible (D := D) ⟨H,hw,l,r⟩ model (fun x => x.property) st J
  have cover (a x : K) : ∃ i m, level R P false false a i m ∧ R x m := by
    have allL := vl
    rw [Core.Constructible.vEqualsL,sat_all] at allL
    exact (inL_iff_level J _ _ a).mp (allL x)
  obtain ⟨q,hq⟩ := ordersExist.{0} P false
  have ac := choiceOfLevelCover z (hierarchyLaws J false false o)
    (orderLaws J (hq J o)) (cover o)
  have g := GCHProof.gch J ac selected cover
  apply (con_iff_satisfiable _).mpr
  apply makeConModel R
  intro σ h
  simp only [Core.ZFC,Set.mem_insert_iff] at h
  rcases h with rfl | rfl | rfl | h
  · exact vl
  · exact g
  · exact ac
  · exact z σ h

theorem conCH : Specs.JointFoundations.FND02.conCH_type := by
  intro h
  obtain ⟨P,_,liftCon⟩ := conConstructible
  obtain ⟨M,neM,E,sat⟩ := relationModel _ (liftCon h)
  simp only [Core.ZFC,Set.mem_insert_iff] at sat
  have z : modelsZF E := fun σ hs => sat σ (.inr (.inr (.inr hs)))
  have ac := sat _ (.inr (.inr (.inl rfl)))
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E z
  have ch := chOfGCH ho (omegaInitial z ac ho) (sat _ (.inr (.inl rfl)))
  apply (con_iff_satisfiable _).mpr
  apply makeConModel E
  intro σ hs
  simp only [Core.ZFC,Set.mem_insert_iff] at hs
  rcases hs with rfl | hs
  · exact ch
  · exact sat σ (.inr (.inr hs))

end JointFoundations.FND02
