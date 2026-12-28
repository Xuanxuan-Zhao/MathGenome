import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.WideContract
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.WideModel

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial
noncomputable section
namespace JointFoundations.FND08.Wide
open Specs.JointFoundations.FND08
open Specs.JointFoundations.FND08.Wide HC
universe u
variable {n d : SimplexCategory}

private lemma lastBound (p : V n) : p ≤ (0 : V n).rev :=
  Fin.rev_le_rev.mp (by rw [Fin.rev_rev]; exact Fin.zero_le _)

/-- In reversed coordinates the full suffix ends at the peak. At time zero
we add the last vertex if keep is true and replace the row otherwise. -/
private def mixed (a : Flag n d) (keep : Bool) (t : V d →o Fin 2) : Flag n d where
  low := a.low
  high := {
    sets i := {q | q = 0 ∨ (keep = true ∧ q ∈ a.high.sets i) ∨
      (t i = 1 ∧ q ≤ PQ.peak a.high i)}
    mono := by
      rintro i j h q (l|⟨k,l⟩|⟨e,l⟩)
      · exact Or.inl l
      · exact Or.inr (Or.inl ⟨k,a.high.mono h l⟩)
      · have := t.monotone h
        exact Or.inr (Or.inr ⟨by omega, le_trans l
          ((PQ.greatest a.high j).2 (a.high.mono h (PQ.greatest a.high i).1))⟩)
    ne := ⟨0,Or.inl rfl⟩ }
  chain := by
    rintro i j p q hp (rfl|⟨_,hq⟩|⟨_,hq⟩)
    · exact lastBound p
    · exact a.chain i j p q hp hq
    · exact le_trans (a.chain i j p _ hp (PQ.greatest a.high j).1) (Fin.rev_le_rev.mpr hq)

private lemma descent (a b : Flag n d) (h : Rel a b) (k : Bool) (t : V d →o Fin 2) :
    Rel (mixed a k t) (mixed b k t) := by
  refine ⟨h.1,?_⟩
  have E : ∀ i, PQ.peak a.high i = PQ.peak b.high i := fun i =>
    congrArg (fun z : PQ.Cell.{0} n d =>
      Quot.lift (fun x => PQ.peak x i) (fun x y l => PQ.peak_eq x y l i) z.down) h.2
  have N := (PQ.Canonical a.high b.high).mp h.2
  have L (i : V d) (q : V n) (l : PQ.peak a.high 0 ≤ q) :
      q ∈ a.high.sets i ↔ q ∈ b.high.sets i := by
    have c := Set.ext_iff.mp (congrArg (fun x : PQ.Flag n d => x.sets i) N) q
    change (_ ∧ PQ.peak a.high 0 ≤ q) ↔ (_ ∧ PQ.peak b.high 0 ≤ q) at c
    rwa [← E 0,and_iff_left l,and_iff_left l] at c
  apply congrArg ULift.up
  apply Quot.sound
  cases k
  · refine ⟨0,Or.inl rfl,Or.inl rfl,?_⟩
    intro i q _
    simp [mixed,E i]
  · refine ⟨PQ.peak a.high 0,Or.inr (Or.inl ⟨rfl,(PQ.greatest a.high 0).1⟩),
      Or.inr (Or.inl ⟨rfl,by rw [E]; exact (PQ.greatest b.high 0).1⟩),?_⟩
    intro i q l
    simp [mixed,E i,L i q l]

private def cylinder (n : SimplexCategory) (k : Bool) :
    W.{u}.obj n ⊗ Δ[1] ⟶ W.obj n where
  app _ := ↾fun z => ULift.up (Quot.lift
    (fun a => Quot.mk Rel (mixed a k (stdSimplex.objEquiv z.2).toOrderHom))
    (fun a b h => Quot.sound (descent a b h k _)) z.1.down)
  naturality i j f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨z,t⟩
    obtain ⟨a,rfl⟩ := surj z
    rfl

private def embed (a : PQ.Flag n d) : Flag n d where
  low := a
  high := ⟨fun _ => {0},monotone_const,Set.singleton_nonempty _⟩
  chain := by
    intro i j p q _ h
    change q = 0 at h
    rw [h]
    exact lastBound p

def sectionQ (n : SimplexCategory) : PQ.Q.{u}.obj n ⟶ W.obj n where
  app _ := ↾fun z => ULift.up (Quot.lift (fun a => Quot.mk Rel (embed a))
    (fun a b h => Quot.sound ⟨congrArg ULift.up (Quot.sound h),rfl⟩) z.down)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨a,rfl⟩ := PQ.surj z
    rfl

private lemma startA (n : SimplexCategory) :
    ι₀ ≫ cylinder.{u} n true = 𝟙 _ := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
  obtain ⟨a,rfl⟩ := surj z
  change mk (mixed a true (OrderHom.const _ 0)) = mk a
  apply congrArg ULift.up
  apply Quot.sound
  refine ⟨rfl,congrArg ULift.up (Quot.sound ?_)⟩
  refine ⟨PQ.peak a.high 0,Or.inr (Or.inl ⟨rfl,(PQ.greatest a.high 0).1⟩),
    (PQ.greatest a.high 0).1,?_⟩
  intro i q h
  constructor
  · rintro (rfl|⟨_,l⟩|⟨e,_⟩)
    · have e := le_antisymm h (Fin.zero_le _)
      exact PQ.first a.high i (e ▸ (PQ.greatest a.high 0).1)
    · exact l
    · change (0 : Fin 2) = 1 at e; contradiction
  · exact fun l => Or.inr (Or.inl ⟨rfl,l⟩)

private lemma startC (n : SimplexCategory) :
    ι₀ ≫ cylinder.{u} n false = pinch.app n ≫ sectionQ n := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
  obtain ⟨a,rfl⟩ := surj z
  change mk (mixed a false (OrderHom.const _ 0)) = mk (embed a.low)
  apply congrArg mk
  apply Specs.JointFoundations.FND08.Wide.Flag.ext
  · rfl
  apply Specs.JointFoundations.FND08.PQ.Flag.ext
  funext i; ext q
  simp [mixed,embed]

private lemma endB (n : SimplexCategory) :
    ι₁ ≫ cylinder.{u} n true = ι₁ ≫ cylinder n false := by
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
  obtain ⟨a,rfl⟩ := surj z
  change mk (mixed a true (OrderHom.const _ 1)) = mk (mixed a false (OrderHom.const _ 1))
  apply congrArg mk
  apply Specs.JointFoundations.FND08.Wide.Flag.ext
  · rfl
  apply Specs.JointFoundations.FND08.PQ.Flag.ext
  funext i; ext q
  exact or_congr Iff.rfl ⟨by
    rintro (⟨_,h⟩|h)
    · exact Or.inr ⟨rfl,(PQ.greatest a.high i).2 h⟩
    · exact Or.inr h, by
    rintro (⟨e,_⟩|h)
    · contradiction
    · exact Or.inr h⟩

private lemma step {X : SSet.{u}} {f g : X ⟶ X} (H : X ⊗ Δ[1] ⟶ X)
    (a : ι₀ ≫ H = f) (b : ι₁ ≫ H = g) : SimpliciallyHomotopic f g :=
  Relation.EqvGen.rel _ _ ⟨{
    h := H
    h₀ := a
    h₁ := b
    rel := by
      apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext
      rintro ⟨⟨_,h⟩,_⟩
      cases h }⟩

theorem Contraction : Specs.JointFoundations.FND08.Wide.Contraction.{u} := by
  intro n
  have R : SimpliciallyHomotopic (𝟙 (W.{u}.obj n)) (pinch.app n ≫ sectionQ n) :=
    Relation.EqvGen.trans _ _ _
      (step _ (startA n) (endB n))
      (Relation.EqvGen.symm _ _ (step _ (startC n) rfl))
  constructor
  · refine ⟨sectionQ n,?_,R⟩
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
    obtain ⟨a,rfl⟩ := PQ.surj z
    rfl
  · obtain ⟨H,h₀,h₁,_⟩ := PQ.Contraction.{u} n
    refine ⟨(sectionQ n).app _ (PQ.mk (PQ.apex n ⦋0⦌)),Relation.EqvGen.trans _ _ _ R ?_⟩
    apply step ((pinch.app n ▷ Δ[1]) ≫ H ≫ sectionQ n)
    · rw [ι₀_comp_assoc,← Category.assoc ι₀,h₀,Category.id_comp]
    · rw [ι₁_comp_assoc,← Category.assoc ι₁,h₁]
      rfl

end JointFoundations.FND08.Wide
