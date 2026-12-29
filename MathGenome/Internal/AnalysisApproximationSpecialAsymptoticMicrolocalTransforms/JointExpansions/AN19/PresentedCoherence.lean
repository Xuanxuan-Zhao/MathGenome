import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PresentedCoherence
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.UniformColumns
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OPERATIONS

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19.Columns
open OperatorSpec AnalyticSpec
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {X : TopCat.{u}} {A : ComplexAtlas X} {O : HolomorphicRingSheaf A}
  {U V : Opens X} {r m p s : ℕ}

lemma restrictSingle (l : V ≤ U) (i : Fin m) :
    res O l (Pi.single i 1) = Pi.single i 1 := by
  funext j
  by_cases h : j = i <;> simp [res, h]

lemma identityComb (b : Vec O U m) :
    comb O (fun i => Pi.single i 1) b = b := by
  funext j
  simp [comb, Pi.single_apply, mul_ite]

/-- Choose expressions for the enlarged columns that split the inclusion. -/
lemma substitution (a : Fin m → Vec O U r) (c : Fin p → Vec O U r)
    (ι : Fin m ↪ Fin p) (hi : ∀ j, c (ι j) = a j)
    (hc : ∀ j, ∃ f, c j = comb O a f) :
    ∃ f : Fin p → Vec O U m, comb O a ∘ f = c ∧ ∀ j, f (ι j) = Pi.single j 1 := by
  choose g hg using hc
  let f := Function.extend ι (fun j => (Pi.single j 1 : Vec O U m)) g
  have H (j) : f (ι j) = Pi.single j 1 := ι.injective.extend_apply _ _ _
  refine ⟨f,?_,H⟩
  funext i
  by_cases h : ∃ j, ι j = i
  · obtain ⟨j,rfl⟩ := h
    rw [Function.comp_apply,H,oneComb,hi]
  · rw [Function.comp_apply,show f i = g i from Function.extend_apply' _ _ _ h,hg]

lemma substituteKernel (a : Fin m → Vec O U r) (c : Fin p → Vec O U r)
    (ι : Fin m ↪ Fin p) (hi : ∀ j, c (ι j) = a j)
    (hc : ∀ j, ∃ f, c j = comb O a f)
    (v : Fin s → Vec O U p) (hv : ∀ j, comb O c (v j) = 0)
    (K : spansKernel O c v) :
    ∃ w : Fin s → Vec O U m, (∀ j, comb O a (w j) = 0) ∧ spansKernel O a w := by
  obtain ⟨f,hf,hι⟩ := substitution a c ι hi hc
  refine ⟨comb O f ∘ v,fun j => ?_,?_⟩
  · rw [Function.comp_apply,combComp,hf,hv]
  intro V l b hb y hy
  let B : Vec O V p := comb O (fun j => Pi.single (ι j) 1) b
  have zero : comb O (res O l ∘ c) B = 0 := by
    unfold B
    rw [combComp]
    simpa only [Function.comp_def,oneComb,hi] using hb
  have split : comb O (res O l ∘ f) B = b := by
    unfold B
    rw [combComp]
    simp only [Function.comp_def,oneComb,hι,restrictSingle,identityComb]
  obtain ⟨W,w,hw,g,hg⟩ := K V l B zero y hy
  refine ⟨W,w,hw,g,?_⟩
  have E := congrArg (res O w) split
  rw [resComb,← hg,combComp] at E
  rw [← E]
  apply congrArg (fun a => comb O a g)
  funext j
  simp only [Function.comp_apply,resComb]
  rfl

theorem matrixKernel : matrixKernelType.{u} := by
  intro X A O U r m a x hx
  obtain ⟨n,e,he,hx'⟩ := A.cover x
  let E : coordinateChart A n := ⟨e,he⟩
  let T := U ⊓ chartDomain E
  have i : T ≤ U := inf_le_left
  have j : T ≤ chartDomain E := inf_le_right
  obtain ⟨B,l,hB,b,hb⟩ := bounds O 0 (res O i ∘ a) x ⟨hx,hx'⟩
  obtain ⟨V,w,hV,p,q,c,ι,I,C,_,s,t,v,H,K⟩ :=
    uniformColumns O E (l.trans j) 0 (res O l ∘ (res O i ∘ a)) b hb x hB
  refine ⟨V,w.trans (l.trans i),hV,s,?_⟩
  exact substituteKernel (res O w ∘ (res O l ∘ (res O i ∘ a))) c ι
    (fun j => (I j).2) (fun j => (C j).2) v (fun j => (H.1 j).2) K

theorem operatorCoherent (O : HolomorphicRingSheaf A) :
    coherent (SheafOfModules.unit (operatorSheaf O)) := by
  refine ⟨Operations.unitGen _,?_⟩
  intro U m a x hx
  let c : Fin m → Vec O U 1 := fun j _ => a j
  obtain ⟨V,l,hV,p,v,hv,K⟩ := matrixKernel O c x hx
  refine ⟨V,l,hV,p,fun j => ⟨v j,?_⟩,?_⟩
  · exact congrFun (hv j) 0
  intro W k b y hy
  have h : comb O (res O k ∘ (res O l ∘ c)) b.val = 0 := by
    funext i
    exact b.property
  obtain ⟨T,w,hT,f,hf⟩ := K W k b.val h y hy
  refine ⟨T,w,hT,f,?_⟩
  funext i
  rw [Finset.sum_apply]
  exact congrFun hf i

theorem presentedCoherence : presentedCoherenceType.{u} := by
  intro X A O M
  exact coherentPresentation M (operatorCoherent O)

end JointExpansions.AN19.Columns
