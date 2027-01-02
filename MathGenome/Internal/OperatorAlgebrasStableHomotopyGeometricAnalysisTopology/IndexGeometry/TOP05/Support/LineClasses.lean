import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LineClasses
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_12

noncomputable section
open JointTopology JointTopology.Bundles LineClass LineSpaces P202.Cellular
namespace IndexGeometry.TOP05.LineClasses
set_option backward.isDefEq.respectTransparency false

variable {a : H ℤ 2 (Infinite ℂ)} {c : Classifier ℂ ℤ 2}

private lemma tautPull (hc : Classifies a c)
    {T : JointTopology.VBundle ℂ (Infinite ℂ)} (ht : Taut T) (h : T.rank = 1)
    {X : Type} [TopologicalSpace X] [CWStructure X] (f : C(X,Infinite ℂ)) :
    c (T.pullback f) h = pull f a :=
  (hc.2.2 (T.pullback f) h).2.2 T ht f
    ⟨⟨fun _ => LinearEquiv.refl ℂ _,continuous_id,continuous_id⟩⟩

private lemma representsChern (hc : Classifies a c) : Represents a := by
  obtain ⟨T,ht,h,u⟩ := universalLine ℂ
  intro X _ _
  refine ⟨fun b => allPulls hc b, ?_⟩
  intro f g
  rw [← tautPull hc ht h f, ← tautPull hc ht h g,
    (hc.2.2 (T.pullback f) h).1 (T.pullback g) h, (u (X := X)).2]

private lemma universalOfClass (hc : Classifies a c)
    {b : H ℤ 2 (Infinite ℂ)} (rep : Represents b)
    (L : JointTopology.VBundle ℂ (Infinite ℂ)) (d : L.rank = 1)
    (val : ∀ {X : Type} [TopologicalSpace X] [CWStructure X] (f : C(X,Infinite ℂ)),
      c (L.pullback f) d = pull f b) : LineSpec.Universal L := by
  intro X _ _
  constructor
  · intro V v
    obtain ⟨f,hf⟩ := (rep X).1 (c V v)
    refine ⟨f, ((hc.2.2 V v).1 (L.pullback f) d).mp ?_⟩
    exact hf.symm.trans (val f).symm
  · intro f g
    refine ((hc.2.2 (L.pullback f) d).1 (L.pullback g) d).symm.trans ?_
    exact (iff_of_eq (congrArg₂ Eq (val f) (val g))).trans ((rep X).2 f g)

theorem classification : LineSpec.classification := by
  obtain ⟨S,_⟩ := LineSpaces.complexEM
  obtain ⟨_,_,_,_,s,_⟩ := S.stages 2
  obtain ⟨a,c,hc,laws,g,hg,ev,evDual⟩ := complexLines
  have positive : eval (res ℂ ℤ 2 (-a)) g = 1 := by
    rw [map_neg,map_neg,LinearMap.neg_apply,ev,neg_neg]
  refine ⟨⟨S.cw⟩,⟨s⟩,a,c,hc,laws,g,hg,ev,positive,?_⟩
  intro T ht h
  have rep := representsChern hc
  let := S.cw
  obtain ⟨d,_⟩ := (laws T h).2
  have values : ∀ [CWStructure (Infinite ℂ)], c T h = a ∧ c T.dual d = -a := by
    intro _
    have e : c T h = a := by
      let i := ContinuousMap.id (Infinite ℂ)
      exact (pullId _).symm.trans (((hc.2.2 T h).2.1 i).symm.trans
        ((tautPull hc ht h i).trans (pullId a)))
    obtain ⟨_,hd⟩ := (laws T h).2
    exact ⟨e,hd.trans (congrArg Neg.neg e)⟩
  have dualPull {X : Type} [TopologicalSpace X] [CWStructure X] (f : C(X,Infinite ℂ)) :
      c (T.dual.pullback f) d = pull f (-a) := by
    exact ((hc.2.2 T.dual d).2.1 f).trans (congrArg (fun z => pull f z) values.2)
  refine ⟨universalOfClass hc rep T h (tautPull hc ht h),
    universalOfClass hc rep.neg T.dual d dualPull,d,@values,@dualPull,?_⟩
  intro _
  refine ⟨?_,evDual T ht h⟩
  exact (congrArg (fun z => eval z g) (dualPull (incl ℂ))).trans positive

end IndexGeometry.TOP05.LineClasses
