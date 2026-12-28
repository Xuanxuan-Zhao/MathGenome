import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_A5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SOverContinuityStep
import Batteries.Tactic.OpenPrivate

namespace JointTopology.OverFlow
open Whitney Control AmbientTubes ControlOver TargetFlow SmoothManifolds ModelData
  MaximalFlowData Set
open private TargetFlow.represent from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_11
universe u v w z a b c d

private lemma dimBound {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} (A : Stratum S) : A.dim ≤ n := by
  let p : A.carrier := ⟨_,A.nonempty.choose_spec⟩
  obtain ⟨F,H,L,_,inj⟩ := (A.embedded.2.2.1 p).2
  let := F.group
  let := F.module
  let := H.group
  let := H.module
  obtain ⟨e,he,hx⟩ := A.smooth.smoothStructure.property.1.1 p
  obtain ⟨d,hd,hy⟩ := S.smoothStructure.property.1.1 p.val
  let src := (F.coordinates e he hx).symm
  let tgt := H.coordinates d hd hy
  let B := tgt.toLinearMap.comp (L.comp src.toLinearMap)
  have hi : Function.Injective B := tgt.injective.comp (inj.comp src.injective)
  simpa only [ModelData.Euclidean, Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hi

private lemma descend {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type w} (D : Stratification S X ι)
    (C : ι → Prop) (step : ∀ i, (∀ j, (D.piece i).dim < (D.piece j).dim → C j) → C i) :
    ∀ i, C i := by
  have aux (r : ℕ) : ∀ i, n - (D.piece i).dim ≤ r → C i := by
    induction r with
    | zero =>
      intro i hi
      apply step
      intro j hj
      have := dimBound (D.piece j)
      omega
    | succ r ih =>
      intro i hi
      apply step
      intro j hj
      apply ih
      omega
  exact fun i => aux n i (Nat.sub_le _ _)

private lemma assembleCurves {n : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold n k M} {X : Set M} {ι : Type w} (D : Stratification S X ι)
    (F : ∀ i, CurveFamily (D.piece i).carrier) :
    ∃ Ψ : ℝ × X → X, ∀ i x s, Ψ (s,inclusion D i x) = inclusion D i ((F i).curve x s) := by
  classical
  choose idx pt hp using TargetFlow.represent D
  refine ⟨fun q => inclusion D (idx q.2) ((F (idx q.2)).curve (pt q.2) q.1),?_⟩
  intro i x s
  suffices ∀ j y, inclusion D i x = inclusion D j y →
      inclusion D j ((F j).curve y s) = inclusion D i ((F i).curve x s) from
    this _ _ (hp (inclusion D i x))
  intro j y h
  have eq : x.val = y.val := congrArg Subtype.val h
  have ij : i = j := by
    by_contra ne
    exact disjoint_left.mp (D.disjoint ne) x.property (eq.symm ▸ y.property)
  subst j
  rw [Subtype.ext eq]

set_option maxHeartbeats 800000 in
theorem overAssembly : overAssemblyType.{u,v,w,z,a,b,c,d} := by
  classical
  intro n m r k l M N _ _ S R X Y ι κ D E U T g G ξ' ξ P f b₀
    closed op cv cf pf cg pg compat ctrl df
  let H := fun j => Classical.choice (presentation (E.piece j))
  let Q := fun i => Classical.choice (presentation (D.piece i))
  obtain ⟨W,lift,rep⟩ := realizeLift E (toControl E T) ξ P f b₀ ctrl.1 df H
  obtain ⟨Φ,cΦ,flows,target⟩ := localAssembly E (toControl E T) H W P f b₀ compat cv pf lift
  have assembled : Assembled E ξ P f b₀ Φ := by
    refine ⟨cΦ,?_,target⟩
    intro j
    obtain ⟨L,hL,oL,sL,eqL,_⟩ := flows j
    exact ⟨H j,W j,rep j,L,hL,oL,sL,eqL⟩
  obtain ⟨Z,src,fam⟩ := OverFlow.existence D E U T g G ξ' ξ P f b₀ H W Φ cg pg ctrl rep
    (fun j => by
      obtain ⟨L,hL,_,_,eqL,_⟩ := flows j
      exact ⟨L,hL,eqL⟩) (fun y s hs => ((target y).2 s hs).1) Q
  choose F hf fo fs laws using fam
  obtain ⟨Ψ,agree⟩ := assembleCurves D F
  have dom := fun i x s => ((laws i x).2 s).1
  let h := f ∘ g
  have basic : ∀ x s, (h x).val + s • b₀ ∈ P →
      (h (Ψ (s,x))).val = (h x).val + s • b₀ ∧ Ψ (-s,Ψ (s,x)) = x := by
    intro x s hs
    obtain ⟨i,p,rfl⟩ := TargetFlow.represent D x
    obtain ⟨_,base,_,back,_⟩ := ((laws i p).2 s).2 ((dom i p s).mpr hs)
    rw [agree]
    exact ⟨base,by rw [agree,back]⟩
  refine ⟨Φ,Ψ,assembled,⟨?_,?_,?_⟩,?_⟩
  · let C := fun i => ∀ y t, (h (inclusion D i y)).val + t • b₀ ∈ P →
      ContinuousWithinAt Ψ {q | (h q.2).val + q.1 • b₀ ∈ P} (t,inclusion D i y)
    have all : ∀ i, C i := by
      apply descend D C
      intro i ih p t ht
      have step := continuityStep D E U T g G ξ' ξ P h b₀ Q Z F Ψ closed op (cf.comp cg)
        ctrl src hf dom (fun j y s _ => agree j y s) basic i ih p
      exact (step.1 t ht).continuousWithinAt
    rintro ⟨t,x⟩ ht
    obtain ⟨i,p,rfl⟩ := TargetFlow.represent D x
    exact all i p t ht
  · intro i
    exact ⟨Q i,Z i,src i,F i,hf i,fo i,fs i,fun x s => ⟨dom i x s,fun _ => agree i x s⟩⟩
  · intro x
    obtain ⟨i,p,rfl⟩ := TargetFlow.represent D x
    refine ⟨by rw [agree,(laws i p).1],?_⟩
    intro s hs
    obtain ⟨_,base,inv,back,add⟩ := ((laws i p).2 s).2 ((dom i p s).mpr hs)
    simp only [Function.comp_apply, agree]
    refine ⟨base,(dom i _ _).mp inv,congrArg _ back,?_⟩
    intro t
    exact ⟨(dom i _ t).symm.trans (((add t).1).trans (dom i p _)),
      fun ht => congrArg _ ((add t).2 ((dom i p _).mpr ht))⟩
  · intro x s hs
    obtain ⟨i,p,rfl⟩ := TargetFlow.represent D x
    rw [agree]
    exact (((laws i p).2 s).2 ((dom i p s).mpr hs)).1

end JointTopology.OverFlow
