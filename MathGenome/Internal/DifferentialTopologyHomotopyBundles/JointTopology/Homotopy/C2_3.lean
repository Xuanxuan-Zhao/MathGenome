import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLift

open P202.Cellular Set
universe u
namespace JointTopology.Homotopy.C2_3

variable {U : Type u} {V : Type u} [TopologicalSpace U] [TopologicalSpace V]
  [CWStructure U] [CWStructure V]

/-- Lift the identity relative to B. Precomposing the resulting homotopy
with f and reflecting along f gives the other inverse law relative to A. -/
private theorem relativeInverse (f : C(U,V)) (hf : HPi.Spec.weakEquivalence f)
    (A : Subcomplex U) (B : Subcomplex V) (a : C(B,U))
    (right : ∀ z : B, f (a z) = z.val)
    (maps : MapsTo f A.carrier B.carrier)
    (left : ∀ z : A, a ⟨f z.val, maps z.property⟩ = z.val) :
    ∃ g : C(V,U), (∀ z : B, g z.val = a z) ∧
      (g.comp f).HomotopicRel (ContinuousMap.id U) A.carrier ∧
      (f.comp g).HomotopicRel (ContinuousMap.id V) B.carrier := by
  obtain ⟨g,hg,H⟩ := HWeakLift.lift f hf V B (ContinuousMap.id V) a right
  refine ⟨g,hg,?_,H.symm⟩
  apply HWeakLift.reflectRel f hf A
  · intro z hz
    exact (hg ⟨f z,maps hz⟩).trans (left ⟨z,hz⟩)
  obtain ⟨D⟩ := H.symm
  exact ⟨{ toHomotopy := D.toHomotopy.compContinuousMap f
           prop' := fun t _ hz => D.eq_fst t (maps hz) }⟩

private theorem emptyPair (X : Type u) [TopologicalSpace X] [CWStructure X] :
    CWSpec.pair X ∅ := by
  refine ⟨⟨fun _ => ∅,fun _ _ h => False.elim h⟩,?_⟩
  ext
  simp [Subcomplex.carrier]

theorem whitehead : Spec.whitehead.{u} := by
  intro U V _ _ _ _ f hf
  obtain ⟨A,hA⟩ := emptyPair U
  obtain ⟨B,hB⟩ := emptyPair V
  let : IsEmpty B := ⟨fun z => hB.le z.property⟩
  let a : C(B,U) := ⟨isEmptyElim,continuous_of_const fun z => isEmptyElim z⟩
  obtain ⟨g,_,L,R⟩ := relativeInverse f hf A B a (fun z => isEmptyElim z)
    (fun _ hz => False.elim (hA.le hz)) (fun z => False.elim (hA.le z.property))
  rw [hA,ContinuousMap.homotopicRel_empty] at L
  rw [hB,ContinuousMap.homotopicRel_empty] at R
  exact ⟨g,L,R⟩

/-- Select precisely the cells contained in the singleton. -/
theorem vertexPair (x : U) (hx : x ∈ skeleton U 0) : CWSpec.pair U {x} := by
  let cells : ∀ n, Set (Cell U n) := fun n => {c | openCell U n c ⊆ {x}}
  have cover : (⋃ (n : ℕ) (c : cells n), openCell U n c.val) = {x} := by
    apply Subset.antisymm
    · exact iUnion_subset fun _ => iUnion_subset fun c => c.property
    refine singleton_subset_iff.mpr ?_
    simp only [skeleton,mem_iUnion] at hx
    obtain ⟨n,hn,c,hc⟩ := hx
    have : n = 0 := by omega
    subst n
    have sub : openCell U 0 c ⊆ {x} := by
      obtain ⟨p,hp⟩ := hc
      rintro _ ⟨q,rfl⟩
      exact (congrArg (interiorMap U 0 c) (Subsingleton.elim q p)).trans hp
    exact mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨⟨c,sub⟩,hc⟩⟩
  refine ⟨⟨cells,?_⟩,cover⟩
  intro n c hc
  rw [cover]
  exact closure_minimal hc isClosed_singleton

theorem whiteheadBased : Spec.whiteheadBased.{u} := by
  intro U V _ _ _ _ f hf x y hx hy hxy
  obtain ⟨A,hA⟩ := vertexPair x hx
  obtain ⟨B,hB⟩ := vertexPair y hy
  have maps : MapsTo f A.carrier B.carrier := by
    rw [hA,hB]
    rintro _ rfl
    exact hxy
  obtain ⟨g,hg,L,R⟩ := relativeInverse f hf A B (ContinuousMap.const B x)
    (fun z => hxy.trans (mem_singleton_iff.mp (hB.le z.property)).symm)
    maps (fun z => (mem_singleton_iff.mp (hA.le z.property)).symm)
  rw [hA] at L
  rw [hB] at R
  exact ⟨g,hg ⟨y,hB.ge (mem_singleton y)⟩,L,R⟩

end JointTopology.Homotopy.C2_3
