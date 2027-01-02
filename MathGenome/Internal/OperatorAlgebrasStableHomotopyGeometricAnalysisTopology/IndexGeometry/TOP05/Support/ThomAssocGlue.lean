import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomAssocGlue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorDescent

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Glue
open OrthogonalComparison ConvolutionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Exports
abbrev Move := @Glue.Move
abbrev Related := @Glue.Related
abbrev Compatible := @Glue.Compatible
end Exports

section
variable [ModelCategory Sp.{0}] {Y X A : Sp.{0}} (J : PathObject Y)

theorem restrict (i : A ⟶ X) {h k : X ⟶ J.P} (r : Related J h k) :
    Related J (i ≫ h) (i ≫ k) := by
  induction r with
  | refl => exact .refl
  | tail _ m ih =>
    obtain ⟨E,a,p,q,hp,wp,hq,wq,e₀,e₁,u,v⟩ := m
    exact .tail ih ⟨E,i ≫ a,p,q,hp,wp,hq,wq,e₀,e₁,
      by rw [Category.assoc,u],by rw [Category.assoc,v]⟩

theorem endpoints {h k : X ⟶ J.P} (r : Related J h k) :
    h ≫ J.p₀ = k ≫ J.p₀ ∧ h ≫ J.p₁ = k ≫ J.p₁ := by
  induction r with
  | refl => exact ⟨rfl,rfl⟩
  | tail _ m ih =>
    obtain ⟨E,a,p,q,_,_,_,_,e₀,e₁,u,v⟩ := m
    exact ⟨ih.1.trans (by rw [← u,← v,Category.assoc,Category.assoc,e₀]),
      ih.2.trans (by rw [← u,← v,Category.assoc,Category.assoc,e₁])⟩

theorem reverse {h k : X ⟶ J.P} (r : Related J h k) : Related J k h := by
  induction r with
  | refl => exact .refl
  | tail _ m ih =>
    obtain ⟨E,a,p,q,hp,wp,hq,wq,e₀,e₁,u,v⟩ := m
    exact Relation.ReflTransGen.head ⟨E,a,q,p,hq,wq,hp,wp,e₀.symm,e₁.symm,v,u⟩ ih

theorem extend (i : A ⟶ X) [Cofibration i] (h : X ⟶ J.P) (k : A ⟶ J.P)
    (r : Related J (i ≫ h) k) : ∃ l : X ⟶ J.P, Related J h l ∧ i ≫ l = k := by
  induction r with
  | refl => exact ⟨h,.refl,rfl⟩
  | tail _ m ih =>
    obtain ⟨l,rl,el⟩ := ih
    obtain ⟨E,a,p,q,hp,wp,hq,wq,e₀,e₁,u,v⟩ := m
    have sq : CommSq a i p l := ⟨u.trans el.symm⟩
    exact ⟨sq.lift ≫ q, .tail rl ⟨E,sq.lift,p,q,hp,wp,hq,wq,e₀,e₁,sq.fac_right,rfl⟩,
      by rw [← Category.assoc,sq.fac_left,v]⟩
end

open TelescopeSpec (next)

/-- The recursive choice takes place inside the related class at each stage. -/
theorem strictify [ModelCategory Sp.{0}] {Y : Sp.{0}} (J : PathObject Y)
    (R : SeqDiagram) (co : ∀ i, Cofibration (R.map (TelescopeSpec.step i)))
    (s : ∀ i, R.obj i ⟶ J.P) (hs : ∀ i, Related J (s i) (R.map (TelescopeSpec.step i) ≫ s (next i))) :
    ∃ l : ∀ i, R.obj i ⟶ J.P, (∀ i, Related J (s i) (l i)) ∧
      ∀ i, R.map (TelescopeSpec.step i) ≫ l (next i) = l i := by
  let T (i : TelescopeSpec.J.{0}) := {h : R.obj i ⟶ J.P // Related J (s i) h}
  have advance (i) (x : T i) : ∃ y : T (next i), R.map (TelescopeSpec.step i) ≫ y.val = x.val := by
    let := co i
    obtain ⟨l,r,e⟩ := extend J (R.map (TelescopeSpec.step i)) (s (next i)) x.val
      (Relation.ReflTransGen.trans (reverse J (hs i)) x.property)
    exact ⟨⟨l,r⟩,e⟩
  let a : ∀ n : ℕ, T ⟨n⟩ := Nat.rec (motive := fun n => T ⟨n⟩)
    ⟨s ⟨0⟩,.refl⟩ (fun n x => (advance ⟨n⟩ x).choose)
  exact ⟨fun i => (a i.down).val,fun i => (a i.down).property,
    fun i => (advance i (a i.down)).choose_spec⟩

theorem glueDiagram (D : DayModel) : letI := D.mc
    ∀ (R : SeqDiagram) (t : Cocone R), IsColimit t →
      (∀ i, LevelSpec.cof LevelSpec.orth (R.map (TelescopeSpec.step i))) →
      ∀ {Z Y : Sp.{0}} (a : t.pt ⟶ Z), IsIso (orthQ.map a) →
      ∀ (b : ∀ i, R.obj i ⟶ Z), (∀ i, t.ι.app i ≫ a = b i) →
      ∀ (J : PathObject Y) (f g : Z ⟶ Y),
      (∃ s : ∀ i, J.RightHomotopy (b i ≫ f) (b i ≫ g), Compatible (R := R) J b f g s) →
        orthQ.map f = orthQ.map g := by
  let := D.mc
  intro R t ht co Z Y a ha b hb J f g paths
  obtain ⟨s,hs⟩ := paths
  have cof (i) : Cofibration (R.map (TelescopeSpec.step i)) := by
    rw [cofibration_iff,D.hc]
    exact co i
  obtain ⟨l,r,hl⟩ := strictify J R cof (fun i => (s i).h) hs
  let d : Cocone R := {
    pt := J.P
    ι := {
      app := l
      naturality := by
        obtain ⟨add,_⟩ := Triangles.additive.{0}
        intro x y u
        refine Telescope.natural (F := R) (G := (Functor.const _).obj J.P) l ?_ u
        intro i
        exact (hl i).trans (Category.comp_id _).symm } }
  have e₀ : ht.desc d ≫ J.p₀ = a ≫ f := by
    apply ht.hom_ext
    intro i
    rw [← Category.assoc,ht.fac,← Category.assoc,hb]
    exact (endpoints J (r i)).1.symm.trans (s i).h₀
  have e₁ : ht.desc d ≫ J.p₁ = a ≫ g := by
    apply ht.hom_ext
    intro i
    rw [← Category.assoc,ht.fac,← Category.assoc,hb]
    exact (endpoints J (r i)).2.symm.trans (s i).h₁
  have w : orthWeak J.ι := by rw [← D.hw,← weakEquivalence_iff]; infer_instance
  have := orthWeak.Q_inverts J.ι w
  have eq : orthQ.map J.p₀ = orthQ.map J.p₁ := by
    rw [← cancel_epi (orthQ.map J.ι),← Functor.map_comp,← Functor.map_comp,J.ι_p₀,J.ι_p₁]
  rw [← cancel_epi (orthQ.map a),← Functor.map_comp,← Functor.map_comp,
    ← e₀,← e₁,Functor.map_comp,Functor.map_comp,eq]

open Filtration
local instance : HasColimitsOfSize.{0,0} Sp.{0} := LevelModel.orthColimits

theorem glue (D : DayModel) (X : Reedy.Diagram) (c : Cocone X)
    (iso : IsIso (orthQ.map (Reedy.augment c))) {Y : Sp.{0}} :
    letI := D.mc
    let b := fun i => (Reedy.project X).app i ≫ c.ι.app i
    ∀ (J : PathObject Y) (f g : c.pt ⟶ Y),
    (∃ s : ∀ i, J.RightHomotopy (b i ≫ f) (b i ≫ g),
      Compatible (R := Reedy.replace.obj X) J b f g s) →
        orthQ.map f = orthQ.map g :=
  glueDiagram D _ _ (colimit.isColimit (Reedy.replace.obj X)) (Reedy.step_cof X)
    (Reedy.augment c) iso _ (Reedy.include_augment c)

end IndexGeometry.TOP05.ThomFunctor.Exterior.TripleDescent.Glue
