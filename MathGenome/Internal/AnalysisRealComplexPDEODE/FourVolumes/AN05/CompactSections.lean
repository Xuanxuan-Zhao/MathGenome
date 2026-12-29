import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CompactSections
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf
universe u v
namespace FourVolumes.AN05.CompactSections

variable {X : TopCat.{u}} {C : Type (u+1)} [Category.{u} C]
  {FC : C → C → Type u} {CC : C → Type u}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory C FC]
  [HasColimits C] [HasLimits C]
  [PreservesFilteredColimits (forget C)] [PreservesLimits (forget C)]
  [(forget C).ReflectsIsomorphisms]

omit [HasLimits C] [PreservesLimits (forget C)] [(forget C).ReflectsIsomorphisms] in
private theorem agreement (A : X.Sheaf C) (U V : Opens X)
    (t : ToType (A.obj.obj (op U))) (r : ToType (A.obj.obj (op V))) :
    IsOpen {x : X | ∃ (h : x ∈ U) (k : x ∈ V),
      A.presheaf.germ U x h t = A.presheaf.germ V x k r} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨h,k,e⟩
  obtain ⟨W,m,i,j,w⟩ := A.presheaf.germ_eq x h k t r e
  exact ⟨W, fun y hy => ⟨i.le hy,j.le hy,A.presheaf.germ_ext W hy i j w⟩, W.isOpen,m⟩

private theorem shrinkPair [T2Space X] {K L E : Set X}
    (hK : IsCompact K) (hL : IsCompact L) (o : IsOpen E) (h : K ∩ L ⊆ E) :
    ∃ P Q : Opens X, K ⊆ P ∧ L ⊆ Q ∧ (P : Set X) ∩ Q ⊆ E := by
  classical
  obtain ⟨P,Q,p,q,a,b,d⟩ := SeparatedNhds.of_isCompact_isCompact (hK.diff o) (hL.diff o)
    (Set.disjoint_left.mpr fun _ i j => i.2 (h ⟨i.1,j.1⟩))
  refine ⟨⟨P ∪ E,p.union o⟩,⟨Q ∪ E,q.union o⟩,?_,?_,?_⟩
  · intro x hx
    exact or_iff_not_imp_right.mpr fun n => a ⟨hx,n⟩
  · intro x hx
    exact or_iff_not_imp_right.mpr fun n => b ⟨hx,n⟩
  · rintro x ⟨hp,hq⟩
    exact hp.elim (fun i => hq.elim (fun j => (Set.disjoint_left.mp d i j).elim) id) id

theorem gluing : gluingType.{u,v} := by
  intro X _ C _ FC CC _ _ _ _ _ _ _ A ι _ K c U h t e
  choose P Q a b d using fun i j => shrinkPair (X := X) (c i) (c j)
    (agreement A (U i) (U j) (t i) (t j)) (fun x hx =>
      ⟨h i hx.1,h j hx.2,e i j x hx.1 hx.2⟩)
  let W (i : ι) : Opens X := ⟨(U i : Set X) ∩ ⋂ j, (P i j : Set X) ∩ Q j i,
    (U i).isOpen.inter (isOpen_iInter_of_finite fun j => (P i j).isOpen.inter (Q j i).isOpen)⟩
  have m (i : ι) : K i ⊆ W i := fun x hx =>
    ⟨h i hx, Set.mem_iInter.mpr fun j => ⟨a i j hx,b j i hx⟩⟩
  let f (i : ι) : W i ⟶ U i := homOfLE (fun _ hx => hx.1)
  let r (i : ι) := A.obj.map (f i).op (t i)
  have compat : IsCompatible A.presheaf W r := by
    intro i j
    apply section_ext A
    intro x hx
    have hi : x ∈ W i := hx.1
    have hj : x ∈ W j := hx.2
    obtain ⟨_,_,w⟩ := d i j (show x ∈ (P i j : Set X) ∩ Q i j from
      ⟨(Set.mem_iInter.mp hi.2 j).1,(Set.mem_iInter.mp hj.2 i).2⟩)
    unfold r
    simp only [germ_res_apply]
    exact w
  obtain ⟨s,hs,_⟩ := A.existsUnique_gluing W r compat
  refine ⟨iSup W,s,fun i => (m i).trans (le_iSup W i : W i ≤ iSup W),?_⟩
  intro i x hx
  have w := congrArg (fun z => A.presheaf.germ (W i) x (m i hx) z) (hs i)
  dsimp only [r] at w
  simp only [germ_res_apply] at w
  exact w

section
variable (K : Set X) [HasWeakSheafify (Opens.grothendieckTopology (TopCat.of K)) C]
  (A : X.Sheaf C)

private def liftSection (U : Opens X) :
    A.obj.obj (op U) ⟶ (inverseImage K A).obj.obj (op ((Opens.map (inclusion K)).obj U)) :=
  ((pullbackPushforwardAdjunction C (inclusion K)).unit.app A.obj).app (op U) ≫
    (CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of K))
      ((TopCat.Presheaf.pullback C (inclusion K)).obj A.obj)).app _

private lemma lift_germ (U : Opens X) (x : TopCat.of K) (hx : x.val ∈ U) :
    A.presheaf.germ U x.val hx ≫ (inverseImageStalk K A x).hom =
      liftSection K A U ≫ (inverseImage K A).presheaf.germ
        ((Opens.map (inclusion K)).obj U) x hx := by
  let f := inclusion K
  let P := (TopCat.Presheaf.pullback C f).obj A.obj
  let η := CategoryTheory.toSheafify (Opens.grothendieckTopology (TopCat.of K)) P
  change A.presheaf.germ U (f x) hx ≫ stalkPullbackHom C f A.presheaf x ≫
    (stalkFunctor C x).map η = _
  erw [germ_stalkPullbackHom_assoc C f A.presheaf x U hx, stalkFunctor_map_germ _ x _ η]
  unfold liftSection
  exact (Category.assoc _ _ _).symm

omit [PreservesFilteredColimits (forget C)] [PreservesLimits (forget C)] [(forget C).ReflectsIsomorphisms] in
private lemma lift_apply (U : Opens X) (x : TopCat.of K) (hx : x.val ∈ U)
    (t : ToType (A.obj.obj (op U))) :
    (inverseImageStalk K A x).hom (A.presheaf.germ U x.val hx t) =
    (inverseImage K A).presheaf.germ ((Opens.map (inclusion K)).obj U) x hx
      (liftSection K A U t) := by
  have e := congrArg (fun g => (ConcreteCategory.hom g) t) (lift_germ K A U x hx)
  erw [ConcreteCategory.comp_apply] at e
  rw [ConcreteCategory.comp_apply] at e
  exact e

omit [PreservesLimits (forget C)] [(forget C).ReflectsIsomorphisms] in
private lemma local_rep [LocallyCompactSpace X] [T2Space X] (c : IsCompact K)
    (s : ToType ((inverseImage K A).obj.obj (op ⊤))) (x : TopCat.of K) :
    ∃ (L : Set X), IsCompact L ∧ L ⊆ K ∧
      (∃ O : Set X, IsOpen O ∧ x.val ∈ O ∧ K ∩ O ⊆ L) ∧
      ∃ (U : Opens X) (t : ToType (A.obj.obj (op U))) (h : L ⊆ U),
      ∀ y : TopCat.of K, ∀ hy : y.val ∈ L, (inverseImageStalk K A y).hom
        (A.presheaf.germ U y.val (h hy) t) = (inverseImage K A).presheaf.germ ⊤ y trivial s := by
  obtain ⟨z,hz⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K A x).hom).2
    ((inverseImage K A).presheaf.germ ⊤ x trivial s)
  obtain ⟨U,m,t,ht⟩ := A.presheaf.exists_germ_eq (x := x.val) z
  rw [← ht,lift_apply] at hz
  obtain ⟨W,w,i,j,e⟩ := (inverseImage K A).presheaf.germ_eq (U := (Opens.map (inclusion K)).obj U) (V := ⊤) x m trivial
    (liftSection K A U t) s hz
  obtain ⟨V,o,v⟩ := isOpen_induced_iff.mp (show IsOpen (X := ↥K) (W : Set ↥K) from W.isOpen)
  have xv : x.val ∈ V := show x ∈ Subtype.val ⁻¹' V from v.symm ▸ w
  obtain ⟨D,d,p,q⟩ := exists_compact_subset (o.inter U.isOpen) (show x.val ∈ V ∩ (U : Set X) from ⟨xv,m⟩)
  refine ⟨K ∩ D,c.inter_right d.isClosed,Set.inter_subset_left,
    ⟨interior D,isOpen_interior,p,fun _ h => ⟨h.1,interior_subset h.2⟩⟩,
    U,t,fun y hy => (q hy.2).2,?_⟩
  intro y hy
  rw [lift_apply]
  have yw : y ∈ W := by
    change y ∈ (W : Set ↥K)
    rw [← v]
    exact (q hy.2).1
  exact (inverseImage K A).presheaf.germ_ext W yw i j e
end

theorem comparison : comparisonType.{u} := by
  intro X _ _ C _ FC CC _ _ _ _ _ _ _ A K _ c
  refine ⟨?_,?_,?_⟩
  · intro s
    choose L d l w using local_rep K A c s
    choose O o p a using fun x => (w x).1
    choose U t h e using fun x => (w x).2
    obtain ⟨I,b⟩ := c.elim_finite_subcover O o (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,p ⟨x,hx⟩⟩)
    obtain ⟨W,r,k,g⟩ := gluing (X := X) A (ι := ↥I) (fun i => L i.val)
      (fun i => d i.val) (fun i => U i.val) (fun i => h i.val) (fun i => t i.val)
      (by
        intro i j x hi hj
        let y : TopCat.of K := ⟨x,l i.val hi⟩
        exact (ConcreteCategory.bijective_of_isIso (inverseImageStalk K A y).hom).1
          ((e i.val y hi).trans (e j.val y hj).symm))
    have cover (x : TopCat.of K) : ∃ i : ↥I, x.val ∈ L i.val := by
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (b x.property)
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
      exact ⟨⟨i,j⟩,a i ⟨x.property,hj⟩⟩
    choose i m using cover
    refine ⟨W,fun x hx => k (i ⟨x,hx⟩) (m ⟨x,hx⟩),r,?_⟩
    intro x
    exact (congrArg _ (g (i x) x.val (m x))).trans (e (i x).val x (m x))
  · intro U h t
    let B := inverseImage K A
    let j : (⊤ : Opens (TopCat.of K)) ⟶ (Opens.map (inclusion K)).obj U :=
      homOfLE (fun x _ => h x.property)
    let s := B.obj.map j.op (liftSection K A U t)
    have hs : Represents A K s U h t := by
      intro x
      exact (lift_apply K A U x (h x.property) t).trans
        (B.presheaf.germ_res_apply j x trivial _).symm
    exact ⟨s,hs,fun r hr => section_ext B ⊤ r s fun x _ => (hr x).symm.trans (hs x)⟩
  · intro s U h t V k r ht hr
    let W : Opens X := ⟨_,agreement A U V t r⟩
    let i : W ⟶ U := homOfLE (fun _ hx => hx.choose)
    let j : W ⟶ V := homOfLE (fun _ hx => hx.choose_spec.choose)
    refine ⟨W,?_,i,j,?_⟩
    · intro x hx
      let y : TopCat.of K := ⟨x,hx⟩
      exact ⟨h hx,k hx,(ConcreteCategory.bijective_of_isIso (inverseImageStalk K A y).hom).1
        ((ht y).trans (hr y).symm)⟩
    · apply section_ext A
      rintro x hx
      exact (A.presheaf.germ_res_apply i x hx t).trans
        (hx.choose_spec.choose_spec.trans (A.presheaf.germ_res_apply j x hx r).symm)

private lemma lift_natural (K : Set X) {A B : AbSheaf X} (f : A ⟶ B) (U : Opens X) :
    f.hom.app (op U) ≫ liftSection K B U =
    liftSection K A U ≫ (pullMap K f).hom.app (op ((Opens.map (inclusion K)).obj U)) := by
  let i := inclusion K
  let η := (pullbackPushforwardAdjunction AddCommGrpCat i).unit
  let g := (TopCat.Presheaf.pullback AddCommGrpCat i).map f.hom
  have a := NatTrans.congr_app (η.naturality f.hom) (op U)
  have b := NatTrans.congr_app (CategoryTheory.toSheafify_naturality
    (Opens.grothendieckTopology (TopCat.of K)) g) (op ((Opens.map i).obj U))
  simp only [NatTrans.comp_app, Functor.id_map] at a b
  erw [NatTrans.comp_app, NatTrans.comp_app] at a
  unfold liftSection
  erw [← Category.assoc, a, Category.assoc, b, Category.assoc]

private lemma stalk_natural (K : Set X) {A B : AbSheaf X} (f : A ⟶ B) (x : TopCat.of K) :
    (stalkFunctor AddCommGrpCat x.val).map f.hom ≫ (inverseImageStalk K B x).hom =
    (inverseImageStalk K A x).hom ≫ (stalkFunctor AddCommGrpCat x).map (pullMap K f).hom := by
  apply stalk_hom_ext A.presheaf
  intro U hx
  erw [← Category.assoc, stalkFunctor_map_germ, Category.assoc, lift_germ K B U x hx,
    ← Category.assoc, lift_natural, Category.assoc, ← stalkFunctor_map_germ,
    ← Category.assoc, ← lift_germ K A U x hx, Category.assoc]


private lemma stalk_apply (K : Set X) {A B : AbSheaf X} (f : A ⟶ B) (x : TopCat.of K)
    (z : A.presheaf.stalk x.val) :
    (inverseImageStalk K B x).hom ((stalkFunctor AddCommGrpCat x.val).map f.hom z) =
    (stalkFunctor AddCommGrpCat x).map (pullMap K f).hom ((inverseImageStalk K A x).hom z) := by
  exact (AddCommGrpCat.comp_apply ((stalkFunctor AddCommGrpCat x.val).map f.hom)
    (inverseImageStalk K B x).hom z).symm.trans
      ((congrArg (fun g : A.presheaf.stalk x.val ⟶ (inverseImage K B).presheaf.stalk x => g z)
        (stalk_natural K f x)).trans (AddCommGrpCat.comp_apply _ _ z))

theorem restrictionExact : restrictionExactType.{u} := by
  intro X K A B D f g h x y
  obtain ⟨z,rfl⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K B x).hom).2 y
  constructor
  · intro hy
    obtain ⟨a,ha⟩ := (h x.val z).mp ((ConcreteCategory.bijective_of_isIso
      (inverseImageStalk K D x).hom).1 ((stalk_apply K g x z).trans
        (hy.trans (map_zero (inverseImageStalk K D x).hom.hom).symm)))
    exact ⟨(inverseImageStalk K A x).hom a,(stalk_apply K f x a).symm.trans
      (congrArg (fun w => (inverseImageStalk K B x).hom w) ha)⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,rfl⟩ := (ConcreteCategory.bijective_of_isIso (inverseImageStalk K A x).hom).2 a
    have hz := (h x.val z).mpr ⟨b,(ConcreteCategory.bijective_of_isIso
      (inverseImageStalk K B x).hom).1 ((stalk_apply K f x b).trans ha)⟩
    exact (stalk_apply K g x z).symm.trans ((congrArg (fun w => (inverseImageStalk K D x).hom w)
      hz).trans (map_zero (inverseImageStalk K D x).hom.hom))
end FourVolumes.AN05.CompactSections
