import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ReductionOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
namespace IndexGeometry.TOP08.ReductionOrientation
open Ordered Extension IndexGeometry.TOP08.Orientation FamilyExtension
open private toPullback pullbackFibration from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FamilyExtension
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

variable {r : Rank} {E B A X Y : Base} {π : E ⟶ BG r} {f g : B ⟶ BG r}
  {e d : Comp π f}

private lemma homEq {u v : X ⟶ Y} (K : X ⊗ Δ[1] ⟶ Y)
    (l : ι₀ ≫ K = u) (m : ι₁ ≫ K = v) :
    (H r).map u = (H r).map v := by
  have h : SSet.Homotopy u v := by
    refine ⟨K,l,m,?_⟩
    apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro z
    exact False.elim z.1.property
  exact h.congr_homologyMap Z _

private lemma homId {p : X ⟶ B} {u : X ⟶ Y} {v : Y ⟶ X}
    (h : OverHomotopy p p (u ≫ v) (𝟙 X)) :
    (H r).map u ≫ (H r).map v = 𝟙 _ := by
  obtain ⟨K,l,m,_⟩ := h
  rw [← Functor.map_comp, homEq K l m, (H r).map_id]

theorem inducedIso (hπ : Universal π) (h : IsComparison e g) (a : A ⟶ B) :
    IsIso ((H r).map (induced h a)) := by
  have ha : Fibrewise (𝟙 A ≫ (a ≫ g)) (pullback.fst (a ≫ f) π) π
      (restrictComp e a) := by
    rw [Category.id_comp]
    exact comparisonRestrict h a
  obtain ⟨m,hm,me⟩ := toPullback ha
  have eq : induced h a = m := by
    apply pullback.hom_ext
    · rw [hm.choose,Category.comp_id]
      exact pullback.lift_fst _ _ _
    · rw [me]
      exact pullback.lift_snd _ _ _
  rw [eq]
  obtain ⟨v,_,l,k⟩ := FamilyExtension.inverse _ _ _ _ _ m
    (pullbackFibration hπ.1 _) (pullbackFibration hπ.1 _) hm
  exact ⟨(H r).map v, homId l, homId k⟩

private lemma natural (h : IsComparison e g) (b : Δ[1] ⟶ B) (v : Δ[0] ⟶ Δ[1]) :
    face π f b v ≫ induced h b = induced h (v ≫ b) ≫ face π g b v := by
  apply pullback.hom_ext
  · simp [face, induced, incl]
  · simp [face, induced, incl]
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext <;> simp

theorem comparison : Comparison := by
  intro r E B π hπ f g e h
  refine ⟨fun a => inducedIso hπ h a, ?_⟩
  intro y
  let iso (a : Δ[0] ⟶ B) := inducedIso hπ h a
  let x : Generator π f := fun a => y.val a ≪≫ (asIso ((H r).map (induced h a))).symm
  have hx (a : Δ[0] ⟶ B) :
      (x a).hom ≫ (H r).map (induced h a) = (y.val a).hom := by simp [x]
  have coh : Coherent x := by
    intro b v w
    let := inducedIso hπ h b
    apply (cancel_mono ((H r).map (induced h b))).mp
    simp only [Category.assoc, ← Functor.map_comp, natural h]
    rw [Functor.map_comp,Functor.map_comp,← Category.assoc, hx,← Category.assoc,hx]
    exact y.property b v w
  refine ⟨⟨x,coh⟩,hx,?_⟩
  intro z hz
  apply Subtype.ext
  funext a
  apply Iso.ext
  apply (cancel_mono ((H r).map (induced h a))).mp
  exact (hz a).trans (hx a).symm

theorem invariance : Invariance := by
  intro r E B π f g e d h k Ht a
  obtain ⟨K,l,m,s⟩ := Ht
  let j : pullback (a ≫ f) π ⟶ pullback f π := incl π a rfl
  let L : pullback (a ≫ f) π ⊗ Δ[1] ⟶ pullback (a ≫ g) π :=
    pullback.lift (fst _ _ ≫ pullback.fst _ _) (j ▷ Δ[1] ≫ K)
      (by simp [s,j,incl])
  apply homEq L
  · apply pullback.hom_ext
    · exact stdSimplex.ext₀
    · simp only [L,induced,Category.assoc,pullback.lift_snd]
      rw [← Category.assoc,ι₀_comp,Category.assoc,l]
  · apply pullback.hom_ext
    · exact stdSimplex.ext₀
    · simp only [L,induced,Category.assoc,pullback.lift_snd]
      rw [← Category.assoc,ι₁_comp,Category.assoc,m]

private lemma bottomHomotopy (hπ : Universal π) (P : Track f g)
    {t u : Comp π P.map} (ht : Transport P t) (hu : Transport P u) :
    OverHomotopy (pullback.fst f π ≫ g) π (bottom P t) (bottom P u) := by
  obtain ⟨K,l,m,s,_⟩ := (FamilyExtension.transports r E π hπ B f g P).2.2.1 t u ht hu
  refine ⟨(incl π ι₀ P.start) ▷ Δ[1] ≫ K, ?_, ?_, ?_⟩
  · rw [← Category.assoc,ι₀_comp,Category.assoc,l]
    rfl
  · rw [← Category.assoc,ι₁_comp,Category.assoc,m]
    rfl
  · simp [s,incl]

theorem transport : TransportOrientation := by
  intro r E B π hπ f g P y
  obtain ⟨⟨t,ht⟩,cmp,_⟩ := FamilyExtension.transports r E π hπ B f g P
  obtain ⟨x,hx,unique⟩ := (comparison hπ (cmp t ht)).2 y
  refine ⟨x,⟨⟨t,ht⟩,?_⟩,?_⟩
  · intro u hu
    refine ⟨cmp u hu,?_⟩
    intro a
    rw [← invariance (cmp t ht) (cmp u hu) (bottomHomotopy hπ P ht hu) a]
    exact hx a
  · intro z hz
    obtain ⟨_,h⟩ := hz.2 t ht
    exact unique z h

theorem lift : LiftOrientation := by
  intro n E B π hπ j s l y
  exact transport hπ (f := l.vector ≫ j) ⟨l.path,l.start,l.finish⟩ y

end IndexGeometry.TOP08.ReductionOrientation
