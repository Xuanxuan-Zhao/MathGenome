import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.GraphPresentations
import Mathlib.CategoryTheory.ObjectProperty.ColimitsCardinalClosure
import Mathlib.CategoryTheory.Presentable.Limits

open CategoryTheory Limits Specs.JointFoundations.FND08.Graph
noncomputable section
namespace JointFoundations.FND08.Graph
universe w u
variable {J : Type w} [SmallCategory J] {κ : Cardinal.{w}}
  {C : Type u} [Category.{w} C] [HasColimitsOfSize.{w,w} C]
  (D : J ⥤ C) (S : Part J κ)

private theorem compFirst (a : E S) {X : C} (d : ∐ vertices D S ⟶ X) :
    Sigma.ι (sources D S) a ≫ first D S ≫ d = Sigma.ι (vertices D S) (src S a) ≫ d := by
  rw [← Category.assoc]
  exact congrArg (fun f => f ≫ d) (show Sigma.ι (sources D S) a ≫ first D S =
    Sigma.ι (vertices D S) (src S a) from Sigma.ι_comp_desc _ _)

private theorem compSecond (a : E S) {X : C} (d : ∐ vertices D S ⟶ X) :
    Sigma.ι (sources D S) a ≫ second D S ≫ d =
      (D.map a.val.hom ≫ Sigma.ι (vertices D S) (tgt S a)) ≫ d := by
  rw [← Category.assoc]
  exact congrArg (fun f => f ≫ d) (show Sigma.ι (sources D S) a ≫ second D S =
    D.map a.val.hom ≫ Sigma.ι (vertices D S) (tgt S a) from Sigma.ι_comp_desc _ _)

private theorem relation (a : E S) :
    D.map a.val.hom ≫ leg D S (tgt S a) = leg D S (src S a) := by
  have h := congrArg (fun f => Sigma.ι (sources D S) a ≫ f)
    (coequalizer.condition (first D S) (second D S))
  let q := coequalizer.π (first D S) (second D S)
  exact (Category.assoc _ _ _).symm.trans
    ((compSecond D S a q).symm.trans (h.symm.trans (compFirst D S a q)))

private theorem extPiece {X : C} {f g : piece D S ⟶ X}
    (h : ∀ v, leg D S v ≫ f = leg D S v ≫ g) : f = g := by
  apply coequalizer.hom_ext
  apply Sigma.hom_ext
  intro v
  erw [← Category.assoc, ← Category.assoc]
  exact h v

theorem graphFormula :
  ∀ {C : Type u} [Category.{w} C] [HasColimitsOfSize.{w,w} C]
    {J : Type w} [SmallCategory J] {κ : Cardinal.{w}} (D : J ⥤ C) (S : Part J κ),
    (∀ a : E S, D.map a.val.hom ≫ leg D S (tgt S a) = leg D S (src S a)) ∧
    ∀ (X : C) (l : ∀ v : V S, D.obj v.val ⟶ X),
      (∀ a : E S, D.map a.val.hom ≫ l (tgt S a) = l (src S a)) →
      ∃! f : piece D S ⟶ X, ∀ v, leg D S v ≫ f = l v := by
  intro C _ _ J _ κ D S
  refine ⟨relation D S, ?_⟩
  intro X l hl
  let d : ∐ vertices D S ⟶ X := Sigma.desc (f := vertices D S) l
  have e : first D S ≫ d = second D S ≫ d := by
    apply Sigma.hom_ext
    intro a
    have hd (v : V S) : Sigma.ι (vertices D S) v ≫ d = l v := Sigma.ι_comp_desc _ _
    have ht := congrArg (fun f => D.map a.val.hom ≫ f) (hd (tgt S a)).symm
    exact (compFirst D S a d).trans ((hd (src S a)).trans
      ((hl a).symm.trans (ht.trans
        ((Category.assoc _ _ _).symm.trans (compSecond D S a d).symm))))
  let f := coequalizer.desc d e
  have hf : ∀ v, leg D S v ≫ f = l v := by
    intro v
    unfold leg
    erw [Category.assoc, coequalizer.π_desc]
    exact Sigma.ι_comp_desc _ _
  exact ⟨f, hf, fun g hg => extPiece D S fun v => (hg v).trans (hf v).symm⟩

private theorem existsSystem : Nonempty (System (κ := κ) D) := by
  have aux (S T : Part J κ) (h : S ≤ T) :
      ∃ f : piece D S ⟶ piece D T, ∀ v, leg D S v ≫ f = leg D T (inc h v) :=
    ((graphFormula D S).2 _ (fun v => leg D T (inc h v))
      (fun a => relation D T ⟨a.val, h.2 a.property⟩)).exists
  choose m hm using aux
  refine ⟨⟨fun {S T} => m S T, fun {S T} => hm S T, ?_, ?_⟩⟩
  · intro S
    apply extPiece D S
    intro v
    rw [Category.comp_id, hm]
    rfl
  · intro S T U h k
    apply extPiece D S
    intro v
    rw [← Category.assoc, hm, hm]
    exact (hm T U k (inc h v)).symm

private theorem filteredParts (J : Type w) [SmallCategory J] (κ : Cardinal.{w})
    [Fact κ.IsRegular] : IsCardinalFiltered (Part J κ) κ := by
  apply isCardinalFiltered_preorder
  intro K f h
  have hK : HasCardinalLT K κ := by simpa [hasCardinalLT_iff_cardinal_mk_lt] using h
  refine ⟨⟨(⋃ i, (f i).val.1, ⋃ i, (f i).val.2),
    hasCardinalLT_iUnion _ hK (fun i => (f i).property.1),
    hasCardinalLT_iUnion _ hK (fun i => (f i).property.2.1), ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨l, r⟩ := (f i).property.2.2 a hi
    exact ⟨Set.mem_iUnion.mpr ⟨i,l⟩, Set.mem_iUnion.mpr ⟨i,r⟩⟩
  · intro i
    exact ⟨Set.subset_iUnion (fun j => (f j).val.1) i,
      Set.subset_iUnion (fun j => (f j).val.2) i⟩

variable [Fact κ.IsRegular]

private def point (κ : Cardinal.{w}) [Fact κ.IsRegular] (j : J) : Part J κ :=
  ⟨({j}, ∅), hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out),
    hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out), by simp⟩

private def edge (κ : Cardinal.{w}) [Fact κ.IsRegular] {i j : J} (f : i ⟶ j) : Part J κ :=
  ⟨({i,j}, {Arrow.mk f}), hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out),
    hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out), by simp⟩

variable {D} (F : System (κ := κ) D) (s : Cocone F.diagram)

private def atVertex (j : J) : D.obj j ⟶ s.pt :=
  leg D (point κ j) ⟨j, rfl⟩ ≫ s.ι.app (point κ j)

private theorem atVertex_eq (v : V S) :
    atVertex F s v.val = leg D S v ≫ s.ι.app S := by
  have h : point κ v.val ≤ S := ⟨Set.singleton_subset_iff.mpr v.property, Set.empty_subset _⟩
  have e : F.map h ≫ s.ι.app S = s.ι.app (point κ v.val) := s.w (homOfLE h)
  unfold atVertex
  erw [← e, ← Category.assoc, F.fac]
  rfl

private def glue : Cocone D where
  pt := s.pt
  ι :=
    { app := atVertex F s
      naturality := by
        intro i j f
        let T := edge κ f
        let a : E T := ⟨Arrow.mk f, rfl⟩
        change D.map f ≫ atVertex F s j = atVertex F s i ≫ 𝟙 _
        rw [Category.comp_id]
        exact (congrArg (fun p => D.map f ≫ p) (atVertex_eq T F s (tgt T a))).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (fun p => p ≫ s.ι.app T) (relation D T a)).trans
              (atVertex_eq T F s (src T a)).symm)) }

theorem graphPresentation :
  ∀ {C : Type u} [Category.{w} C] [HasColimitsOfSize.{w,w} C]
    {J : Type w} [SmallCategory J] (κ : Cardinal.{w}) [Fact κ.IsRegular] (D : J ⥤ C),
    IsCardinalFiltered (Part J κ) κ ∧
    ∃ F : System (κ := κ) D, ∀ c : Cocone D, IsColimit c →
      ∃ ι : F.diagram ⟶ (Functor.const _).obj c.pt,
        (∀ S v, leg D S v ≫ ι.app S = c.ι.app v.val) ∧
        Nonempty (IsColimit (Cocone.mk c.pt ι)) := by
  intro C _ _ J _ κ _ D
  obtain ⟨F⟩ := existsSystem (κ := κ) D
  refine ⟨filteredParts J κ, F, ?_⟩
  intro c hc
  choose m hm using fun S : Part J κ =>
    ((graphFormula D S).2 c.pt (fun v => c.ι.app v.val) (fun a => c.w a.val.hom)).exists
  let ι : F.diagram ⟶ (Functor.const _).obj c.pt :=
    { app := m
      naturality := by
        intro S T f
        change F.map (leOfHom f) ≫ m T = m S ≫ 𝟙 _
        rw [Category.comp_id]
        apply extPiece D S
        intro v
        erw [← Category.assoc, F.fac, hm, hm]
        rfl }
  refine ⟨ι, hm, ⟨IsColimit.mk (fun s => hc.desc (glue F s)) ?_ ?_⟩⟩
  · intro s S
    apply extPiece D S
    intro v
    change leg D S v ≫ m S ≫ hc.desc (glue F s) = _
    erw [← Category.assoc, hm, hc.fac]
    exact atVertex_eq S F s v
  · intro s g hg
    apply hc.hom_ext
    intro j
    erw [hc.fac]
    let S := point κ j
    let v : V S := ⟨j,rfl⟩
    exact (congrArg (fun p => p ≫ g) (hm S v).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (fun p => leg D S v ≫ p) (hg S)))

private theorem sumInClosure (P : ObjectProperty C) {I : Type w}
    (f : I → C) (hI : HasCardinalLT I κ) (hf : ∀ i, P (f i)) :
    P.colimitsCardinalClosure κ (∐ f) := by
  have hd : HasCardinalLT (Arrow (Discrete I)) κ := by
    rw [hasCardinalLT_arrow_iff_of_isThin _ _ (Cardinal.IsRegular.aleph0_le Fact.out),
      hasCardinalLT_iff_of_equiv discreteEquiv]
    exact hI
  have := P.isClosedUnderColimitsOfShape_colimitsCardinalClosure κ _ hd
  exact (P.colimitsCardinalClosure κ).prop_of_isColimit (coproductIsCoproduct f)
    (fun i => P.le_colimitsCardinalClosure κ _ (hf i.as))

private theorem inClosure (P : ObjectProperty C) : pieces P κ ≤ P.colimitsCardinalClosure κ := by
  rintro _ ⟨J, inst, D, h, S, rfl⟩
  have hd : HasCardinalLT (Arrow WalkingParallelPair) κ :=
    hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)
  have := P.isClosedUnderColimitsOfShape_colimitsCardinalClosure κ _ hd
  apply (P.colimitsCardinalClosure κ).prop_of_isColimit
    (coequalizerIsCoequalizer (first D S) (second D S))
  rintro (_ | _)
  · exact sumInClosure P (sources D S) S.property.2.1 (fun a => h a.val.left)
  · exact sumInClosure P (vertices D S) S.property.1 (fun v => h v.val)

theorem graphSmall :
  ∀ {C : Type u} [Category.{w} C] [HasColimitsOfSize.{w,w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (P : ObjectProperty C)
    [ObjectProperty.EssentiallySmall.{w} P], P ≤ isCardinalPresentable C κ →
    pieces P κ ≤ isCardinalPresentable C κ ∧
    ∃ Q : ObjectProperty C, ObjectProperty.Small.{w} Q ∧ Q ≤ pieces P κ ∧ pieces P κ ≤ Q.isoClosure := by
  intro C _ _ κ _ P _ hP
  have h := inClosure (κ := κ) P
  have : ObjectProperty.EssentiallySmall.{w} (pieces P κ) :=
    ObjectProperty.EssentiallySmall.of_le h
  refine ⟨le_trans h (P.colimitsCardinalClosure_le κ
    (fun _ _ hJ => isClosedUnderColimitsOfShape_isCardinalPresentable.{w,w,w,w,u} C hJ) hP), ?_⟩
  obtain ⟨Q, hQ, h₁, h₂⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w} (pieces P κ)
  exact ⟨Q, hQ, h₁, h₂⟩

end JointFoundations.FND08.Graph
