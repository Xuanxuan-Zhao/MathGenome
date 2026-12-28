import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.GeneratorRepresentation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RepresentableOverlaps
import Batteries.Tactic.OpenPrivate

open CategoryTheory CategoryTheory.Limits Opposite
open private JointFoundations.FND08.GeneratingSite.totalEpi from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.GeneratingSite

namespace JointFoundations.FND08
universe w u

theorem generatorLifts : Specs.JointFoundations.FND08.GeneratorLifts.{w,u} := by
  intro E _ H
  let := H.2.1
  intro I G gen F U x
  let K := Σ i, G i ⟶ U
  let D : K → E := fun k => G k.1
  refine ⟨K, D, fun k => k.2, ?_, ?_⟩
  · apply JointFoundations.FND08.GeneratingSite.totalEpi
    intro Z a b h
    exact gen U Z a b (fun i g => h ⟨i,g⟩)
  · intro k
    exact ⟨⟨k.1,F.map k.2.op x⟩, 𝟙 (G k.1), by rw [op_id, F.map_id]; rfl⟩

namespace Generator
variable {E : Type u} [Category.{w} E] {F : Eᵒᵖ ⥤ Type w} {A B X T : E}

private lemma natural (m : F ⟶ yoneda.obj X) (a : T ⟶ A) (s : F.obj (op A)) :
    m.app (op T) (F.map a.op s) = a ≫ m.app (op A) s :=
  m.naturality_apply a.op s

private lemma subOverlap [HasFiniteLimits E] (m : F ⟶ yoneda.obj X)
    (hm : ∀ U, Function.Injective (m.app U)) (s : F.obj (op A)) (t : F.obj (op B)) :
    ∃ (R : E) (l : R ⟶ A) (r : R ⟶ B),
      F.map l.op s = F.map r.op t ∧
      ∀ (T : E) (a : T ⟶ A) (b : T ⟶ B), F.map a.op s = F.map b.op t →
        ∃! k : T ⟶ R, k ≫ l = a ∧ k ≫ r = b := by
  let f : A ⟶ X := m.app _ s
  let g : B ⟶ X := m.app _ t
  refine ⟨pullback f g, pullback.fst f g, pullback.snd f g, ?_, ?_⟩
  · apply hm
    rw [natural, natural]
    exact pullback.condition
  · intro T a b h
    have e : a ≫ f = b ≫ g := (natural m a s).symm.trans
      ((congrArg (m.app (op T)) h).trans (natural m b t))
    refine ⟨pullback.lift a b e, ⟨by simp, by simp⟩, ?_⟩
    intro k hk
    apply pullback.hom_ext <;> simp [hk.1,hk.2]

end Generator
open Generator

theorem subsheafRepresentation : Specs.JointFoundations.FND08.SubsheafRepresentation.{w,u} := by
  intro E _ H
  let := H.2.1
  let := H.1
  intro J hJ F hF X m hm
  obtain ⟨I,G,gen⟩ := H.2.2.2.2
  exact representableOverlaps E H J hJ F hF (Σ i, F.obj (op (G i)))
    (fun i => G i.1) (fun i => i.2) (generatorLifts E H I G gen F)
    (fun i j => subOverlap m hm i.2 j.2)

theorem sectionOverlap : Specs.JointFoundations.FND08.SectionOverlap.{w,u} := by
  intro E _ H
  let := H.2.1
  let := H.1
  intro J hJ F hF
  obtain ⟨K,hK,hsub,_⟩ := generatingSite E H
  have he : J = K := GrothendieckTopology.ext (funext fun U =>
    Set.ext fun S => (hJ U S).trans (hK U S).symm)
  have : J.Subcanonical := he.symm ▸ hsub
  intro A B s t
  let S : Subfunctor (yoneda.obj (A ⨯ B)) := {
    obj := fun U => {p : U.unop ⟶ A ⨯ B |
      F.map (p ≫ prod.fst).op s = F.map (p ≫ prod.snd).op t}
    map := by
      intro U V i p hp
      change F.map (p ≫ prod.fst).op s = F.map (p ≫ prod.snd).op t at hp
      change F.map ((i.unop ≫ p) ≫ prod.fst).op s = F.map ((i.unop ≫ p) ≫ prod.snd).op t
      simpa only [Category.assoc, op_comp, F.map_comp, types_comp_apply, Quiver.Hom.op_unop] using congrArg (F.map i) hp }
  refine ⟨S, ?_, fun _ _ => Iff.rfl⟩
  rw [isSheaf_iff_isSheaf_of_type]
  apply (S.isSheaf_iff (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (J := J) _)).mpr
  intro U p hp
  change F.map (p ≫ prod.fst).op s = F.map (p ≫ prod.snd).op t
  apply (((isSheaf_iff_isSheaf_of_type J F).mp hF) _ hp).isSeparatedFor.ext
  intro V i hi
  change F.map ((i ≫ p) ≫ prod.fst).op s = F.map ((i ≫ p) ≫ prod.snd).op t at hi
  simpa only [Category.assoc, op_comp, F.map_comp, types_comp_apply] using hi

namespace Generator
variable {E : Type u} [Category.{w} E] [HasFiniteLimits E]
  {F : Eᵒᵖ ⥤ Type w} {A B R : E}

/-- Transport the pointwise description of the overlap to its representing object. -/
private lemma representedPair (s : F.obj (op A)) (t : F.obj (op B))
    (S : Subfunctor (yoneda.obj (A ⨯ B)))
    (hs : ∀ (T : E) (p : T ⟶ A ⨯ B), p ∈ S.obj (op T) ↔
      F.map (p ≫ prod.fst).op s = F.map (p ≫ prod.snd).op t)
    (e : yoneda.obj R ≅ S.toFunctor) :
    ∃ (l : R ⟶ A) (r : R ⟶ B),
      F.map l.op s = F.map r.op t ∧
      ∀ (T : E) (a : T ⟶ A) (b : T ⟶ B), F.map a.op s = F.map b.op t →
        ∃! k : T ⟶ R, k ≫ l = a ∧ k ≫ r = b := by
  let p : R ⟶ A ⨯ B := (e.hom.app (op R) (𝟙 R)).val
  have fac (T : E) (k : T ⟶ R) : k ≫ p = (e.hom.app (op T) k).val :=
    congrArg Subtype.val (map_yonedaEquiv e.hom k)
  refine ⟨p ≫ prod.fst, p ≫ prod.snd, (hs R p).mp (e.hom.app (op R) (𝟙 R)).property, ?_⟩
  intro T a b h
  let z : S.toFunctor.obj (op T) := ⟨prod.lift a b, (hs T _).mpr (by simpa using h)⟩
  let d := (e.app (op T)).toEquiv
  have hz : d (d.symm z) = z := d.apply_symm_apply z
  have eq : d.symm z ≫ p = prod.lift a b :=
    (fac T _).trans (congrArg Subtype.val hz)
  refine ⟨d.symm z, ⟨by rw [← Category.assoc, eq, prod.lift_fst],
    by rw [← Category.assoc, eq, prod.lift_snd]⟩, ?_⟩
  intro k hk
  apply d.injective
  rw [hz]
  apply Subtype.ext
  change (e.hom.app (op T) k).val = prod.lift a b
  rw [← fac]
  apply prod.hom_ext <;> simp [hk.1, hk.2]

end Generator

theorem generatorRepresentation : Specs.JointFoundations.FND08.GeneratorRepresentation.{w,u} := by
  intro E _ H
  let := H.2.1
  let := H.1
  intro J hJ F hF
  obtain ⟨I,G,gen⟩ := H.2.2.2.2
  refine representableOverlaps E H J hJ F hF (Σ i, F.obj (op (G i)))
    (fun i => G i.1) (fun i => i.2) (generatorLifts E H I G gen F) ?_
  intro i j
  obtain ⟨S,hS,hs⟩ := sectionOverlap E H J hJ F hF (G i.1) (G j.1) i.2 j.2
  obtain ⟨R,⟨e⟩⟩ := subsheafRepresentation E H J hJ S.toFunctor hS _ S.ι
    (fun _ _ _ h => Subtype.ext h)
  exact ⟨R, representedPair i.2 j.2 S hs e⟩

end JointFoundations.FND08
