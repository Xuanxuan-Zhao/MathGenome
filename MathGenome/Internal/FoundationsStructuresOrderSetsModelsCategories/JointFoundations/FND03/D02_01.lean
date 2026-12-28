import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.UniformStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CylStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ContStep
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D02_01

open FirstOrder Set
universe u v w
namespace JointFoundations.FND03
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M]
section
variable [TopologicalSpace M] [OrderTopology M]

theorem unaryMonotonicity (o : OMinimal L M) {A D : Set M} {f : M → M}
    (h : A.Definable₂ L (UnaryGraph D f)) :
    ∃ P : Set (Set M), P.Finite ∧ ⋃₀ P = D ∧ P.PairwiseDisjoint id ∧
      ∀ S ∈ P, A.Definable₁ L S ∧ LinePiece S ∧ ContinuousOn f S ∧
        ((∀ x ∈ S, ∀ y ∈ S, f x = f y) ∨ StrictMonoOn f S ∨ StrictAntiOn f S) := by
  obtain ⟨P,hp,he,hd,hw⟩ := unaryPartition o h
  refine ⟨P,hp,he,hd,?_⟩
  intro S hs
  obtain ⟨d,l,hc,c,k⟩ := hw S hs
  refine ⟨d,l,hc,?_⟩
  cases c with
  | lt => exact .inr (.inl fun x hx y hy xy => compare_lt_iff_lt.mp (k x hx y hy xy))
  | gt => exact .inr (.inr fun x hx y hy xy => compare_gt_iff_gt.mp (k x hx y hy xy))
  | eq =>
    left
    intro x hx y hy
    rcases lt_trichotomy x y with e | rfl | e
    · exact compare_eq_iff_eq.mp (k x hx y hy e)
    · rfl
    · exact (compare_eq_iff_eq.mp (k y hy x hx e)).symm

private lemma zeroDecomp (L : Language.{u,v}) [L.Structure M] (A : Set M) :
    decompositionAt L A 0 := by
  let P : Set (Set (Power M 0)) := {univ}
  have comp (D : Set (Power M 0)) : Compatible P D := by
    rcases D.eq_empty_or_nonempty with e | ⟨x,hx⟩
    · exact ⟨∅,empty_subset _,by simp [e]⟩
    have e : D = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    exact ⟨P,Subset.rfl,by simp [P,e]⟩
  intro S G _ _ _ _
  refine ⟨P,?_,fun D _ => comp D,fun g _ => ⟨comp _,?_⟩⟩
  · change PartitionByCells L A P
    refine ⟨finite_singleton _,sUnion_singleton _,?_,?_⟩
    · intro C hc D hd ne
      exact (ne ((mem_singleton_iff.mp hc).trans (mem_singleton_iff.mp hd).symm)).elim
    · rintro C (rfl : C = univ)
      exact ⟨_,Cell.zero⟩
  · intro C _ _
    exact Set.Subsingleton.continuousOn (fun x _ y _ => Subsingleton.elim x y) _

private lemma oneCover (o : OMinimal L M) {A : Set M} {D : Set (Power M 1)}
    {f : Power M 1 → M} (hf : DefScalar L A D f) : Cont.Cover L A D f := by
  let t : M → Power M 1 := fun x _ => x
  have et (x : Power M 1) : t (x 0) = x := by
    funext i
    rw [Subsingleton.elim i 0]
  have h : A.Definable₂ L (UnaryGraph (t ⁻¹' D) (f ∘ t)) := by
    unfold Definable₂
    unfold DefScalar at hf
    convert hf using 1
    ext x
    have e : t (x 0) = baseTuple x := et (baseTuple x)
    change (t (x 0) ∈ D ∧ x 1 = f (t (x 0))) ↔ (baseTuple x ∈ D ∧ x 1 = f (baseTuple x))
    rw [e]
  obtain ⟨P,hp,he,_,k⟩ := unaryPartition o h
  let lift := fun S : Set M => {x : Power M 1 | x 0 ∈ S}
  refine ⟨lift '' P,hp.image _,?_,?_⟩
  · rintro _ ⟨S,hs,rfl⟩
    refine ⟨(k S hs).1,?_⟩
    have hc := (k S hs).2.2.1.comp (continuous_apply (0 : Fin 1) (A := fun _ => M)).continuousOn
      (show MapsTo (fun x : Power M 1 => x 0) (lift S) S from fun _ hx => hx)
    exact hc.congr fun x _ => congrArg f (et x).symm
  · intro x hx
    have hx' : x 0 ∈ ⋃₀ P := by rw [he]; exact show t (x 0) ∈ D by rwa [et]
    obtain ⟨S,hs,hxS⟩ := mem_sUnion.mp hx'
    exact mem_sUnion.mpr ⟨_,mem_image_of_mem lift hs,hxS⟩

private lemma oneDecomp (o : OMinimal L M) (A : Set M)
    (ds : SetsDecompose L A 1) : decompositionAt L A 1 := by
  intro S G hs hg hS hG
  have : Finite G := hg
  have covers (g : G) := oneCover o (hG _ g.property)
  unfold Cont.Cover at covers
  choose R fin good cov using covers
  let T := S ∪ (Prod.fst '' G) ∪ ⋃ g : G, R g
  have ft : T.Finite := (hs.union (hg.image _)).union (finite_iUnion fin)
  have dt : ∀ U ∈ T, A.Definable L U := by
    rintro U ((h | ⟨g,hg,rfl⟩) | h)
    · exact hS _ h
    · exact Cont.dom (hG _ hg)
    · obtain ⟨g,hg⟩ := mem_iUnion.mp h
      exact (good g U hg).1
  obtain ⟨P,hp,k⟩ := ds T ft dt
  refine ⟨P,hp,fun U hu => k U (.inl (.inl hu)),?_⟩
  intro g h
  refine ⟨k _ (.inl (.inr (mem_image_of_mem Prod.fst h))),?_⟩
  intro C hc sub
  obtain ⟨F,hF⟩ := (Cont.part hp).2.2.2 C hc
  obtain ⟨x,hx⟩ := (cellTopology o hF).2.1
  let i : G := ⟨g,h⟩
  obtain ⟨U,hu,hxu⟩ := mem_sUnion.mp (cov i (sub hx))
  have compat := k U (.inr (mem_iUnion.mpr ⟨i,hu⟩))
  exact (good i U hu).2.mono (Cont.inside hp hc compat hx hxu)

/-- The bound at n needs decomposition at n but only lower-dimensional bounds. -/
private theorem simultaneous (o : OMinimal L M) (n : ℕ) :
    ∀ A : Set M, decompositionAt L A n ∧ uniformFinitenessAt L A n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A
    have d : decompositionAt L A n := by
      cases n with
      | zero => exact zeroDecomp L A
      | succ m =>
        obtain ⟨dm,um⟩ := ih m (Nat.lt_succ_self _) A
        have ds : SetsDecompose L A (m+1) := cylindricalStep o dm um
        cases m with
        | zero => exact oneDecomp o A ds
        | succ k =>
          exact continuityStep o (Nat.succ_pos _) (fun j hj _ B =>
            (ih j (Nat.lt_succ_of_le hj) B).1) ds
    exact ⟨d,uniformStep o fun _ => ⟨d,fun j hj => (ih j hj univ).2⟩⟩

theorem cellDecomposition (o : OMinimal L M) (A : Set M) (n : ℕ) :
    decompositionAt L A n := (simultaneous o n A).1
end

theorem uniformFiniteness (o : OMinimal L M) (A : Set M) (m : ℕ) :
    uniformFinitenessAt L A m := by
  let topology := Preorder.topology M
  let orderTop : OrderTopology M := ⟨rfl⟩
  exact (simultaneous o m A).2

end JointFoundations.FND03
