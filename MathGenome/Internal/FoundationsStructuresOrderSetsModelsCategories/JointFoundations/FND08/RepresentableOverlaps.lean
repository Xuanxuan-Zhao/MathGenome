import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RepresentableOverlaps
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.GeneratingSite
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits Opposite
open Specs.JointFoundations.FND08 (EpicCover)
open private JointFoundations.FND08.Blocks.splitEq JointFoundations.FND08.Blocks.splitLift
  JointFoundations.FND08.Blocks.splitColimit from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.EffectiveEpis
open private JointFoundations.FND08.GeneratingSite.totalEpi from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.GeneratingSite

namespace JointFoundations.FND08
universe w u
namespace Overlaps
open Blocks
variable {E : Type u} [Category.{w} E] [HasCoproducts.{w} E]
  {J : GrothendieckTopology E} {F : Eᵒᵖ ⥤ Type w}
  (hJ : ∀ (U : E) (S : Sieve U), S ∈ J U ↔ EpicCover S)
  (hF : Presheaf.IsSheaf J F)
  {I : Type w} {X : I → E} {T A B : E}

omit [HasCoproducts E] in
private lemma res (F : Eᵒᵖ ⥤ Type w) (a : T ⟶ A) (b : A ⟶ B) (x : F.obj (op B)) :
    F.map (a ≫ b).op x = F.map a.op (F.map b.op x) := by simp

include hJ hF in
private lemma glue (f : ∀ i, X i ⟶ T) (hf : Epi (Sigma.desc f)) :
    ∀ x, Presieve.Arrows.Compatible F f x → ∃! t, ∀ i, F.map (f i).op t = x i := by
  apply (Presieve.isSheafFor_arrows_iff F f).mp
  rw [Presieve.isSheafFor_iff_generate]
  apply (isSheaf_iff_isSheaf_of_type J F).mp hF
  exact (hJ _ _).mpr ⟨I,X,f,fun i => Sieve.ofArrows_mk _ _ i,hf⟩

include hJ hF in
private lemma sep (f : ∀ i, X i ⟶ T) (hf : Epi (Sigma.desc f))
    {a b : F.obj (op T)} (e : ∀ i, F.map (f i).op a = F.map (f i).op b) : a = b := by
  apply (glue hJ hF f hf (fun i => F.map (f i).op b) ?_).unique e (fun _ => rfl)
  intro i j Z p q h
  dsimp
  rw [← res, ← res, h]

variable [HasFiniteLimits E] (H : GiraudIntrinsic.{w} E)
include H in
private lemma sameIndex {i j : I} {a : T ⟶ X i} {b : T ⟶ X j}
    (e : a ≫ Sigma.ι X i = b ≫ Sigma.ι X j) : Nonempty (IsInitial T) ∨ i = j := by
  by_cases h : i = j
  · exact .inr h
  left
  have := (H.2.2.1 I X).1
  let D : PEmpty.{w+1} → E := fun _ => T
  let z := pullback.lift a b e ≫ (IsInitial.ofCoproductDisjoint (X := X) h).to (∐ D)
  have hc := (JointFoundations.FND08.Blocks.splitColimit H D z).some
  let uniq : ∀ B : E, Unique (T ⟶ B) := fun B =>
    { default := hc.desc (Cofan.mk B (fun i => nomatch i))
      uniq := fun _ => Cofan.IsColimit.hom_ext hc _ _ (fun i => nomatch i) }
  exact ⟨IsInitial.ofUnique _⟩

include H hJ hF in
private lemma sumSection (s : ∀ i, F.obj (op (X i))) :
    ∃ t, ∀ i, F.map (Sigma.ι X i).op t = s i := by
  apply ExistsUnique.exists
  apply glue hJ hF
  · apply JointFoundations.FND08.GeneratingSite.totalEpi
    exact fun _ _ _ => Sigma.hom_ext _ _
  intro i j Z p q e
  rcases sameIndex H e with ⟨⟨h⟩⟩ | rfl
  · let f : ∀ _ : PEmpty.{w+1}, Z ⟶ Z := fun _ => 𝟙 _
    exact sep hJ hF (X := fun _ => Z) f
      (JointFoundations.FND08.GeneratingSite.totalEpi _ (fun _ _ _ _ => h.hom_ext _ _)) (fun i => nomatch i)
  have := (H.2.2.1 I X).1
  rw [(cancel_mono _).mp e]

private def Kernel (t : F.obj (op A)) (l r : B ⟶ A) : Prop :=
  F.map l.op t = F.map r.op t ∧
  (∀ (T : E) (a b : T ⟶ B), a ≫ l = b ≫ l → a ≫ r = b ≫ r → a = b) ∧
  ∀ (T : E) (a b : T ⟶ A), F.map a.op t = F.map b.op t →
    ∃ k : T ⟶ B, k ≫ l = a ∧ k ≫ r = b

include H hJ hF in
-- Split both test arrows along the summands. On each piece the overlap
-- universal property supplies the unique lift to the corresponding block.
private lemma buildKernel (s : ∀ i, F.obj (op (X i)))
    (t : F.obj (op (∐ X))) (ht : ∀ i, F.map (Sigma.ι X i).op t = s i)
    (hov : ∀ i j, ∃ (R : E) (l : R ⟶ X i) (r : R ⟶ X j),
      F.map l.op (s i) = F.map r.op (s j) ∧
      ∀ (T : E) (a : T ⟶ X i) (b : T ⟶ X j), F.map a.op (s i) = F.map b.op (s j) →
        ∃! k : T ⟶ R, k ≫ l = a ∧ k ≫ r = b) :
    ∃ (B : E) (l r : B ⟶ ∐ X), Kernel (F := F) t l r := by
  choose R l r hl using hov
  let D : I × I → E := fun d => R d.1 d.2
  let L : ∐ D ⟶ ∐ X := Sigma.desc fun d => l d.1 d.2 ≫ Sigma.ι X d.1
  let M : ∐ D ⟶ ∐ X := Sigma.desc fun d => r d.1 d.2 ≫ Sigma.ι X d.2
  refine ⟨_,L,M,?_,?_,?_⟩
  · apply sep hJ hF (Sigma.ι D)
    · apply JointFoundations.FND08.GeneratingSite.totalEpi
      exact fun _ _ _ => Sigma.hom_ext _ _
    rintro ⟨i,j⟩
    rw [← res, ← res]
    simp only [L,M,Sigma.ι_comp_desc,res,ht]
    exact (hl i j).1
  · intro T a b e f
    apply JointFoundations.FND08.Blocks.splitEq H D a
    rintro U p ⟨i,j⟩ x hx
    apply JointFoundations.FND08.Blocks.splitEq H D (p ≫ b)
    rintro W q ⟨k,m⟩ y hy
    have e1 := congrArg (fun z => q ≫ p ≫ z) e
    have e2 := congrArg (fun z => q ≫ p ≫ z) f
    simp only [← Category.assoc p, hx, ← Category.assoc q (p ≫ b), hy] at e1 e2
    simp only [L,M,Category.assoc,Sigma.ι_comp_desc] at e1 e2
    rw [← Category.assoc q x, ← Category.assoc, ← Category.assoc y] at e1 e2
    rcases sameIndex H e1 with ⟨⟨z⟩⟩ | rfl
    · exact z.hom_ext _ _
    rcases sameIndex H e2 with ⟨⟨z⟩⟩ | rfl
    · exact z.hom_ext _ _
    have := (H.2.2.1 I X).1
    have eq := (hl i j).2 W (y ≫ l i j) (y ≫ r i j) (by rw [res,res,(hl i j).1])
    rw [hx,hy,← Category.assoc]
    exact congrArg (fun z => z ≫ Sigma.ι D (i,j))
      (eq.unique ⟨(cancel_mono _).mp e1,(cancel_mono _).mp e2⟩ ⟨rfl,rfl⟩)
  · intro T a b e
    apply JointFoundations.FND08.Blocks.splitLift H X a
    intro U p i x hx
    apply JointFoundations.FND08.Blocks.splitLift H X (p ≫ b)
    intro W q j y hy
    have h := congrArg (fun z => F.map q.op (F.map p.op z)) e
    dsimp only at h
    rw [← res F p a,← res F p b, hx, ← res F q, ← res F q, hy, ← Category.assoc, res,res F y,ht,ht] at h
    obtain ⟨k,hk,_⟩ := (hl i j).2 W _ _ h
    refine ⟨k ≫ Sigma.ι D (i,j), ?_, ?_⟩
    · rw [hx,Category.assoc,show Sigma.ι D (i,j) ≫ L = _ from Sigma.ι_comp_desc _ _,← Category.assoc,hk.1,Category.assoc]
    · rw [hy,Category.assoc,show Sigma.ι D (i,j) ≫ M = _ from Sigma.ι_comp_desc _ _,← Category.assoc,hk.2]

omit [HasCoproducts E] in
private lemma relation {t : F.obj (op A)} {l r : B ⟶ A} (k : Kernel (F := F) t l r) :
    IsEquivalenceRelation l r := by
  obtain ⟨d,d₁,d₂⟩ := k.2.2 A (𝟙 _) (𝟙 _) rfl
  obtain ⟨s,s₁,s₂⟩ := k.2.2 B r l k.1.symm
  obtain ⟨c,c₁,c₂⟩ := k.2.2 _ (pullback.fst r l ≫ l) (pullback.snd r l ≫ r) (by
    rw [res,k.1,← res,pullback.condition,res,k.1,res])
  exact ⟨⟨{ right_cancellation := k.2.1
            r := d, reflexivity₁ := d₁, reflexivity₂ := d₂
            s := s, symmetry₁ := s₁, symmetry₂ := s₂
            c := pullback.cone r l, isLimit := pullback.isLimit r l
            t := c, transitivity₁ := c₁, transitivity₂ := c₂ }⟩⟩

include H hJ hF in
-- Descend the section along the effective quotient. Test injectivity
-- after two successive epic pullbacks so both arrows lift.
private lemma quotientSection {t : F.obj (op A)} {l r : B ⟶ A} (k : Kernel (F := F) t l r) :
    ∃ (Q : E) (q : A ⟶ Q) (z : F.obj (op Q)), F.map q.op z = t ∧
      ∀ (U : E) (a b : U ⟶ Q), F.map a.op z = F.map b.op z → a = b := by
  obtain ⟨c,hk,hc⟩ := H.2.2.2.1 _ _ _ _ (relation k)
  let q := c.π
  have he : EffectiveEpi q := (Cofork.IsColimit.regularEpi hc.isColimit).effectiveEpi
  let f : ∀ _ : PUnit.{w+1}, A ⟶ c.pt := fun _ => q
  have hf : Epi (Sigma.desc (f := fun _ : PUnit.{w+1} => A) f) := by
    apply JointFoundations.FND08.GeneratingSite.totalEpi
    exact fun _ _ _ e => (cancel_epi q).mp (e PUnit.unit)
  have compat : Presieve.Arrows.Compatible F (X := fun _ : PUnit.{w+1} => A) f (fun _ => t) := by
    intro i j U a b e
    have h := congrArg (fun x => F.map (hk.lift a b e).op x) k.1
    dsimp only at h
    rw [← res,← res,hk.lift_fst,hk.lift_snd] at h
    exact h
  obtain ⟨z,hz,_⟩ := glue hJ hF _ hf _ compat
  have hq : F.map q.op z = t := hz PUnit.unit
  refine ⟨_,q,z,hq,?_⟩
  intro U a b e
  let p := pullback.fst a q
  let v := pullback.fst (p ≫ b) q
  let x := v ≫ pullback.snd a q
  let y := pullback.snd (p ≫ b) q
  have hx : x ≫ q = v ≫ p ≫ a := by simp [x,p,pullback.condition]
  have hy : y ≫ q = v ≫ p ≫ b := by simp [y,v,pullback.condition]
  obtain ⟨d,dx,dy⟩ := k.2.2 _ x y (by
    rw [← hq,← res,← res,hx,hy,res,res F p,e,res,res])
  have hp : EffectiveEpi p := (stableEffectiveEpi E H q).2 _ _ a (IsPullback.of_hasPullback _ _)
  have hv : EffectiveEpi v := (stableEffectiveEpi E H q).2 _ _ (p ≫ b) (IsPullback.of_hasPullback _ _)
  apply (cancel_epi p).mp
  apply (cancel_epi v).mp
  rw [← hx,← hy,← dx,← dy,Category.assoc,Category.assoc]
  exact congrArg (fun m => d ≫ m) c.condition

end Overlaps
open Overlaps

theorem representableOverlaps : Specs.JointFoundations.FND08.RepresentableOverlaps.{w,u} := by
  intro E _ H
  let := H.2.1
  let := H.1
  intro J hJ F hF I X s hloc hov
  obtain ⟨t,ht⟩ := sumSection hJ hF H s
  obtain ⟨B,l,r,k⟩ := buildKernel hJ hF H s t ht hov
  obtain ⟨Q,q,z,hq,inj⟩ := quotientSection hJ hF H k
  let α : yoneda.obj Q ⟶ F := yonedaEquiv.symm z
  have : ∀ U, IsIso (α.app U) := by
    intro U
    apply (isIso_iff_bijective _).mpr
    refine ⟨fun a b e => inj U.unop a b e, ?_⟩
    intro x
    obtain ⟨K,D,f,hf,h⟩ := hloc U.unop x
    choose i a ha using h
    -- The local representatives agree over intersections by injectivity.
    let g : ∀ j, D j ⟶ Q := fun j => a j ≫ Sigma.ι X (i j) ≫ q
    have hg (j : K) : F.map (g j).op z = F.map (f j).op x := by
      dsimp only [g]
      rw [res,res,hq,ht,ha]
    have he : ∀ {T : E} (j m : K) (p : T ⟶ D j) (v : T ⟶ D m),
        p ≫ f j = v ≫ f m → p ≫ g j = v ≫ g m := by
      intro T j m p v e
      apply inj
      rw [res,res F v,hg,hg,← res,← res,e]
    have := GeneratingSite.effectiveFamily H f hf
    refine ⟨EffectiveEpiFamily.desc D f g he, ?_⟩
    change F.map (EffectiveEpiFamily.desc D f g he).op z = x
    apply sep hJ hF f hf
    intro j
    rw [← res,EffectiveEpiFamily.fac,hg]
  have := NatIso.isIso_of_isIso_app α
  exact ⟨Q,⟨asIso α⟩⟩

end JointFoundations.FND08
