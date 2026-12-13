import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesDiagonal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesTorsors
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DES03

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite CartesianMonoidalCategory
open scoped CategoryTheory.Obj MonObj GrpObj ModObj
open GeoVolumeTwo.Stacks GeoVolumeTwo.DesDiagonal Specs.GeoVolumeTwo.DES03
universe u
noncomputable section
namespace GeoVolumeTwo.DES03
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {S : Scheme.{u}} {G X T V W : Over S} [GrpObj G] [ModObj G X]
  {y : Object G X T}

abbrev atlasObj (G X : Over S) [GrpObj G] [ModObj G X] : Object G X X :=
  trivialAtlas G X

def frame (G : Over S) [GrpObj G] [ModObj G X] (l : V ⟶ X) :
    Frame (atlasObj G X).data.toBundle (l ≫ (atlasObj G X).along) where
  s := lift l 1
  over := by change lift l (1 : V ⟶ G) ≫ fst X G = l ≫ 𝟙 X; simp
  coord Z k p e := by
    change p ≫ fst X G = k ≫ l ≫ 𝟙 X at e
    change ∃! g : Z ⟶ G, (trivialBundle G X).act (k ≫ lift l 1) g = p
    refine ⟨p ≫ snd X G, ?_, ?_⟩
    · apply CartesianMonoidalCategory.hom_ext <;> simp [trivialBundle, MonObj.comp_one]
      simpa using e.symm
    · intro g hg
      simpa [trivialBundle, MonObj.comp_one] using congrArg (fun a => a ≫ snd X G) hg

lemma image_base (a : AtlasPoint y V) :
    identityImage a ≫ y.data.π = a.r ≫ y.along := by
  unfold identityImage
  rw [BundleIso.over,Category.id_comp]
  rfl

lemma image_map (a : AtlasPoint y V) : identityImage a ≫ y.data.uMap = a.l := by
  unfold identityImage
  have h : (forgetPoint a).Preserves := a.iso.hom.preserve
  rw [h]
  change lift a.l (1 : V ⟶ G) ≫ ((snd X G)⁻¹ • fst X G) = a.l
  simp [ModObj.comp_smul, GrpObj.comp_inv]

lemma point_ext {a b : AtlasPoint y V} (hr : a.r = b.r)
    (he : identityImage a = identityImage b) : a = b := by
  have hl : a.l = b.l := by rw [← image_map a, he, image_map]
  apply forget_injective
  apply eval_ext hl hr (frame G a.l) (by change lift a.l (1 : V ⟶ G) ≫ fst X G = 𝟙 V ≫ a.l ≫ 𝟙 X; simp)
    (by change lift a.l (1 : V ⟶ G) ≫ fst X G = 𝟙 V ≫ b.l ≫ 𝟙 X; simp [hl])
  unfold identityImage at he
  exact he.trans (by congr 1; change lift b.l (1 : V ⟶ G) = lift a.l 1; rw [hl])

def universalIso (y : Object G X T) :
    BundleIso (atlasObj G X) y y.scheme.left where
  l := y.proj ≫ y.data.uMap
  r := y.base
  app k p _ := y.data.act (k ≫ y.proj) (p ≫ snd X G)
  over k p e := by rw [y.data.over, Category.assoc, y.square]
  natural h k p e := by rw [y.data.natural]; simp
  action k p e g := by
    rw [y.data.mul]
    simp [atlasObj, trivialAtlas, trivialPair, trivialBundle]
  bij := by
    intro Z k q e
    obtain ⟨g,hg,ug⟩ := DesTorsors.orbit _ y.data.principal (k ≫ y.proj) q
      (by rw [Category.assoc,y.square,e])
    refine ⟨lift (k ≫ y.proj ≫ y.data.uMap) g, ⟨?_,?_⟩,?_⟩
    · simp [atlasObj, trivialAtlas, trivialPair, trivialBundle]
    · simpa using hg
    · rintro p ⟨ep,hp⟩
      apply CartesianMonoidalCategory.hom_ext
      · simpa [atlasObj, trivialAtlas, trivialPair, trivialBundle] using ep
      · rw [lift_snd]; exact ug _ hp

lemma preserves (y : Object G X T) : (universalIso y).Preserves := by
  intro Z k p e
  change p ≫ fst X G = k ≫ (y.proj ≫ y.data.uMap) ≫ 𝟙 X at e
  change y.data.act (k ≫ y.proj) (p ≫ snd X G) ≫ y.data.uMap =
    p ≫ ((snd X G)⁻¹ • fst X G)
  simp [y.data.equiv, ModObj.comp_smul, GrpObj.comp_inv, e]

lemma eval_universal {d : AtlasPoint y y.scheme.left} (hd : forgetPoint d = universalIso y)
    (k : V ⟶ y.scheme.left) : identityImage (d.pre k) = k ≫ y.proj := by
  have e := (forget_pre d k).trans (congrArg (fun a => a.pre k) hd)
  have l : (d.pre k).l = k ≫ y.proj ≫ y.data.uMap := congrArg BundleIso.l e
  unfold identityImage
  refine (eval_eq e _ _ (by
    change lift (d.pre k).l (1 : V ⟶ G) ≫ fst X G =
      𝟙 V ≫ (k ≫ y.proj ≫ y.data.uMap) ≫ 𝟙 X
    simp [l])).trans ?_
  simp [BundleIso.pre, universalIso, y.data.unit]

theorem atlasPullback : Specs.GeoVolumeTwo.DES03.atlasPullback.{u} := by
  intro S G X grp act sm aff sep T y
  obtain ⟨d,hd⟩ := liftPoint (universalIso y) (preserves y)
  have r : d.r = y.base := congrArg BundleIso.r hd
  have l : d.l = y.proj ≫ y.data.uMap := congrArg BundleIso.l hd
  refine ⟨d,r,fun V => ⟨⟨?_,?_⟩,fun k => ⟨eval_universal hd k,by
    change k ≫ d.l = _
    rw [l]⟩⟩⟩
  · intro i j h
    apply pullback.hom_ext
    · change i ≫ y.base = j ≫ y.base
      rw [← r]
      exact congrArg System.Point.r h
    · change i ≫ y.proj = j ≫ y.proj
      rw [← eval_universal hd i, ← eval_universal hd j, show d.pre i = d.pre j from h]
  · intro a
    refine ⟨pullback.lift a.r (identityImage a) (image_base a).symm, point_ext ?_ ?_⟩
    · change pullback.lift _ _ _ ≫ d.r = _
      rw [r]; exact pullback.lift_fst ..
    · rw [eval_universal hd]; exact pullback.lift_snd ..

section
variable (P : (Over S)ᵒᵖ ⥤ Type (u+1)) {R : Over S} (d : P.obj (op R))
  (h : ∀ V : Over S, Function.Bijective (fun k : V ⟶ R => P.map k.op d))

lemma restrict_comp {A B : Over S} (f : A ⟶ B) (g : B ⟶ R) :
    P.map (f ≫ g).op d = P.map f.op (P.map g.op d) := by simp

include h
lemma chart_of_rep : Chart P d := by
  intro B b
  obtain ⟨g,rfl⟩ := (h B).2 b
  refine ⟨B,g,𝟙 B,⟨?_,?_⟩,by simp,?_⟩
  · exact inferInstanceAs (Etale (𝟙 B.left))
  · exact inferInstanceAs (Surjective (𝟙 B.left))
  intro V i j e
  refine ⟨j,⟨(h V).1 ((restrict_comp P d j g).trans e.symm),Category.comp_id _⟩,?_⟩
  exact fun k hk => (Category.comp_id k).symm.trans hk.2

lemma space_of_rep : Space P := by
  refine ⟨?_,?_,R,d,chart_of_rep P d h⟩
  · have rep : P.RepresentableBy R :=
      { homEquiv := fun {V} => Equiv.ofBijective _ (h V)
        homEquiv_comp := fun f g => restrict_comp P d f g }
    let := rep.isRepresentable
    have le : Scheme.etaleTopology.{u} ≤ Scheme.fppfTopology :=
      Precoverage.toGrothendieck_mono (Scheme.precoverage_mono
        (P := @Etale) (Q := @Flat ⊓ @LocallyOfFinitePresentation)
        fun _ _ _ _ => ⟨inferInstance,inferInstance⟩)
    let : Scheme.etaleTopology.{u}.Subcanonical :=
      GrothendieckTopology.Subcanonical.of_le le
    rw [isSheaf_iff_isSheaf_of_type]
    exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  · intro A B a b
    obtain ⟨f,rfl⟩ := (h A).2 a
    obtain ⟨g,rfl⟩ := (h B).2 b
    refine ⟨pullback f g,pullback.fst _ _,pullback.snd _ _,trivial,?_,?_⟩
    · rw [← restrict_comp,← restrict_comp,pullback.condition]
    intro V i j e
    rw [← restrict_comp,← restrict_comp] at e
    refine ⟨pullback.lift i j ((h V).1 e),⟨pullback.lift_fst ..,pullback.lift_snd ..⟩,?_⟩
    intro k hk
    apply pullback.hom_ext <;> simp [hk.1,hk.2]
end

lemma diagonal_space (G X : Over S) [GrpObj G] [ModObj G X]
    [Smooth G.hom] [IsAffineHom G.hom] [IsSeparated X.hom] :
    (quotientSystem G X).SpaceDiagonal := by
  intro A B x y
  obtain ⟨_,_,_,_,C,_,d,_,_,_,hd⟩ := DesDiagonal.diagonal G X A B x y
  exact space_of_rep ((quotientSystem G X).product x y) (R := C) d hd

lemma atlas_for (G X : Over S) [GrpObj G] [ModObj G X]
    [Smooth G.hom] [IsAffineHom G.hom] [IsSeparated X.hom]
    (Q : MorphismProperty Scheme.{u})
    (hq : ∀ D : Bundle G, D.Principal → Q D.π.left) :
    (quotientSystem G X).Atlas (trivialAtlas G X) Q := by
  intro T y
  change Object G X T at y
  obtain ⟨d,r,h⟩ := atlasPullback G X T y
  refine ⟨diagonal_space G X X T _ y,y.scheme.left,d,
    chart_of_rep ((quotientSystem G X).product (trivialAtlas G X) y)
      (R := y.scheme.left) d (fun V => (h V).1),?_⟩
  rw [r]
  exact ⟨hq _ y.realizedPrincipal,(DesTorsors.geometry _ y.realizedPrincipal).2.2.1⟩

theorem quotient : Specs.GeoVolumeTwo.DES03.quotient.{u} := by
  intro S G X grp act sm aff sep
  have stack : (quotientSystem G X).Fppf := (DesTorsors.descent G X).2
  have diag := diagonal_space G X
  have atlas := atlas_for G X (@Smooth) (fun D h => (DesTorsors.geometry D h).2.1)
  refine ⟨⟨stack,diag,X,_,atlas⟩,atlas,fun fin et => ?_⟩
  have e := atlas_for G X (@Etale) (fun D h =>
    (DesTorsors.geometry D h).2.2.2.1 fin et)
  exact ⟨e,stack,diag,X,_,e⟩

theorem classifying : Specs.GeoVolumeTwo.DES03.classifying.{u} := by
  intro S G grp sm aff
  let : ModObj G (Over.mk (𝟙 S)) :=
    ⟨Over.mkIdTerminal.from _,Over.mkIdTerminal.hom_ext _ _,Over.mkIdTerminal.hom_ext _ _⟩
  let : IsSeparated (Over.mk (𝟙 S)).hom := inferInstanceAs (IsSeparated (𝟙 S))
  exact ⟨inferInstance,quotient G _⟩

end GeoVolumeTwo.DES03
