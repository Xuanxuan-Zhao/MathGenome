import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversionLift
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotRelationsCells

open CategoryTheory MonoidalCategory Limits SSet SSet.HomotopyCategory
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotInversionLift
open Mot Mot.Extension MotYonedaFree MotYonedaFree.Transport
open MotRelationsCells.Classes MotMappingCore.Pointwise

/-- Test surjectivity after mapping into a Kan complex. This lets us use
the ambient mapping space without a fibrancy condition on the selection. -/
private lemma hitComponent {A B Z : SSet.{u}} [Z.KanComplex]
    (p : A ⟶ B) (w : Mot.WeakEquivalence p) (q : B ⟶ Z) (b : Vertex B) :
    ∃ a : Vertex A, π₀.mk (q.app _ (p.app _ a)) = π₀.mk (q.app _ b) := by
  obtain ⟨X,Y,i,j,g,hi,hj,e,hg,_⟩ := w
  have : HasLiftingProperty j (terminal.from Z) :=
    hj _ ((HomotopicalAlgebra.fibration_iff _).mp (inferInstanceAs Z.KanComplex))
  let s : CommSq q j (terminal.from Z) (terminal.from Y.val) := ⟨by simp⟩
  obtain ⟨x,hx⟩ := hg.2 (mapπ₀ j (π₀.mk b))
  obtain ⟨c,rfl⟩ := MotRelationsCells.anodyne_surjective i hi x
  obtain ⟨a,rfl⟩ := π₀.mk_surjective c
  rw [← mapπ₀_comp_apply,e,mapπ₀_comp_apply] at hx
  have k := congrArg (mapπ₀ s.lift) hx
  rw [← mapπ₀_comp_apply,← mapπ₀_comp_apply j,s.fac_left] at k
  exact ⟨a,k⟩

private lemma selectVertex {A : SSet.{u}} {P : Vertex A → Prop} (a : Vertex A)
    (h : P a) : a ∈ (fullPart A P).obj (Opposite.op ⦋0⦌) := by
  intro i
  rw [Subsingleton.elim i (𝟙 _),A.map_id]
  exact h

private lemma chosen {A : SSet.{u}} {P : Vertex A → Prop}
    (x : Vertex (fullPart A P).toSSet) : P x.val := by
  have h := x.property (𝟙 _)
  rw [A.map_id] at h
  exact h

/-- Replace the long edge using the homotopy category of the diagram quasicategory. -/
private lemma realize {Q : SSet.{u}} [Q.Quasicategory] {x y z : Vertex Q}
    (a : Vertex (mappingSpace x y)) (b : Vertex (mappingSpace y z))
    (c d : Vertex (mappingSpace x z)) (e : π₀.mk c = π₀.mk d)
    (t : pt ⟶ Mapping Δ[2] Q)
    (l : t ≫ edgeRestriction Q 2 = SSet.const a.val.2)
    (r : t ≫ edgeRestriction Q 0 = underlyingArrow b)
    (m : t ≫ edgeRestriction Q 1 = underlyingArrow c) :
    Nonempty ((asEdge a).CompStruct (asEdge b) (asEdge d)) := by
  apply MotMappingCore.Pointwise.triangle
  have h : (asEdge a).CompStruct (asEdge b) (asEdge c) := by
    refine Edge.CompStruct.mk (readSimplex t) ?_ ?_ ?_
    · rw [readFace,l]; rfl
    · rw [readFace,r]; rfl
    · rw [readFace,m]; rfl
  exact (homMk_comp_homMk h).trans (congrArg toHom e)

theorem lift_conditional : Mot.InversionLift.Expected.lift.{u} := by
  intro K C D b v res hv
  let X := selected C D (Relations.Preserves.{u+1,u})
  let Y := selected K D FinitePreserving
  let y : Vertex Y.toSSet := ⟨v, selectVertex v hv⟩
  have : Categories.{u+1}.Quasicategory := MotCategoriesQuasi.quasi
  have : diagrams.{u}.Quasicategory := MotMappingCore.exponentials.2 _ _
  have : (strong K D).KanComplex := mappingKan _ _
  obtain ⟨p,t,w,l,r,m⟩ := res
  obtain ⟨a,e⟩ := hitComponent p w Y.ι y
  obtain ⟨F,hF,kF⟩ := chosen a
  refine ⟨a.val,F,hF,kF,?_⟩
  obtain ⟨⟨s,h,i,j⟩⟩ := realize b a.val (p.app _ a).val v e (SSet.const a ≫ t)
    (by rw [Category.assoc,l,comp_const])
    (by rw [Category.assoc,r]; rfl)
    (by rw [Category.assoc,m,← Category.assoc,const_comp]; rfl)
  exact ⟨s,h,i,j⟩
end GeoVolumeTwo.MotInversionLift

theorem _root_.«GeoVolumeTwo».«MotInversionLift».«lift» : _root_.«GeoVolumeTwo».«Mot».«InversionLift».«Expected».«lift» :=
  @_root_.«GeoVolumeTwo».«MotInversionLift».«lift_conditional»
