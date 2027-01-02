import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CountableLevels
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Constructible
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PredicateCondensation
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PredicateOrderType

universe u
namespace PC2D1.FND06.CountableLevels
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible

/-- Each ambient witness to membership in L[r] has an ordinal index in the
inner model. Agreement and uniqueness identify its level there. -/
private theorem innerCoverage {M : Type u} [Nonempty M] {E : M → M → Prop}
    {P : Programs} {r : M} (L : HierarchyLaws E P false true r)
    (K : Core.innerModel E Core.ZFC (relativeL E P r))
    [Nonempty (relativeL E P r)] (st : Stages E (relativeL E P r) P)
    (hr : r ∈ relativeL E P r) :
    ∀ x, x ∈ relativeL (sub E (relativeL E P r)) P ⟨r,hr⟩ := by
  intro x
  obtain ⟨i,m,hm,hx⟩ := x.property
  have oi := (L.2.1 i m hm).1
  let j : relativeL E P r := ⟨i,K.2.1 i ((JointFoundations.FND02.Reflection.ordIff E i).mpr oi)⟩
  have s := st.2.2.2 false true ⟨r,hr⟩ j
  obtain ⟨n,hn,_⟩ := s.2.1 oi
  have eq : m = n.val := (L.1 i oi).unique hm ((s.2.2 n).mp hn)
  exact ⟨j,n,hn,show E x.val n.val from eq ▸ hx⟩

theorem countableLevels : Expected.countableLevels.{u} := by
  obtain ⟨P,T,q,c,hT,H⟩ := PC2D1.FND06.Constructible.construction.{u}
  refine ⟨P,T,q,c,hT,?_⟩
  intro M _ E Z
  obtain ⟨agree,_,build⟩ := H E Z
  refine ⟨agree,?_⟩
  intro o ho r hr
  obtain ⟨⟨D,l,rep,_⟩,hier⟩ := build o ho
  have C : Context D P := ⟨Z,ho,l,rep⟩
  obtain ⟨L,K,mem,_,W,_⟩ := hier r hr
  refine ⟨K,W,fun ac => stageBounds C ac hr,?_⟩

  -- The internal application uses choice from L[r] itself.
  let S := relativeL E P r
  let a : S := ⟨r,mem⟩
  let : Nonempty S := ⟨a⟩
  let I := sub E S
  have ZI : modelsZF I := fun σ h => K.2.2 σ ((memZFC σ).mpr (.inr h))
  have acI : Core.satisfies I Core.choiceAx default :=
    K.2.2 _ ((memZFC _).mpr (.inl rfl))
  obtain ⟨w,hw,hw',_,_,st⟩ := agree S K.1 (fun σ h => ZI σ (hT h))
  have wo : w.val = o :=
    (extensionalitySemantics E).mp (Z _ (by simp [memZF])) _ _ fun x =>
      ⟨hw'.2 o ho.1 x,ho.2 w.val hw'.1 x⟩
  have ha : setIncl I a w := fun x h => show E x.val w.val from wo.symm ▸ hr x.val h
  have cov : ∀ x, x ∈ relativeL I P a := innerCoverage L K st mem

  -- Specialize the same syntax programs and canonical order formulas in I.
  obtain ⟨agreeI,_,buildI⟩ := H I ZI
  obtain ⟨⟨B,lI,repI,_⟩,hierI⟩ := buildI w hw
  have CI : Context B P := ⟨ZI,hw,lI,repI⟩
  have WI := (hierI a ha).2.2.2.2.1
  have bounds := stageBounds CI acI ha
  have stages := realStages I w a B P T CI acI ha hT agreeI cov
  exact ⟨inferInstance,w,a,wo,rfl,hw,ha,cov,WI,bounds,stages,
    realOrder CI acI ha q c WI bounds stages⟩

end PC2D1.FND06.CountableLevels
