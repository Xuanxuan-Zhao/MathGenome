import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C02_03

open CategoryTheory CategoryTheory.Limits
open HasLimitOfHasProductsOfHasEqualizers HasColimitOfHasCoproductsOfHasCoequalizers

namespace JointFoundations.FND08

universe w v u

theorem limitFromFork :
  ∀ {C : Type u} [Category.{v} C] {J : Type w} [SmallCategory J] (D : J ⥤ C)
    (P : Fan D.obj) (Q : Fan fun a : Σ p : J × J, p.1 ⟶ p.2 => D.obj a.1.2)
    (_ : IsLimit P) (hQ : IsLimit Q),
    let s := hQ.lift (Fan.mk P.pt fun a => P.π.app ⟨a.1.1⟩ ≫ D.map a.2)
    let t := hQ.lift (Fan.mk P.pt fun a => P.π.app ⟨a.1.2⟩)
    ∀ e : Fork s t, IsLimit e →
      ∃ c : Cone D, Nonempty (IsLimit c) ∧
        ∃ h : c.pt = e.pt, ∀ j, c.π.app j = eqToHom h ≫ e.ι ≫ P.π.app ⟨j⟩ := by
  intro C _ J _ D P Q hP hQ s t e he
  have hs : ∀ a : Σ p : J × J, p.1 ⟶ p.2,
      s ≫ Q.π.app ⟨a⟩ = P.π.app ⟨a.1.1⟩ ≫ D.map a.2 :=
    fun a => hQ.fac _ ⟨a⟩
  have ht : ∀ a : Σ p : J × J, p.1 ⟶ p.2,
      t ≫ Q.π.app ⟨a⟩ = P.π.app ⟨a.1.2⟩ :=
    fun a => hQ.fac _ ⟨a⟩
  exact ⟨_, ⟨buildIsLimit (F := D) s t hs ht hP hQ he⟩, rfl,
    fun j => (Category.id_comp _).symm⟩

theorem colimitFromCofork :
  ∀ {C : Type u} [Category.{v} C] {J : Type w} [SmallCategory J] (D : J ⥤ C)
    (P : Cofan D.obj) (Q : Cofan fun a : Σ p : J × J, p.1 ⟶ p.2 => D.obj a.1.1)
    (_ : IsColimit P) (hQ : IsColimit Q),
    let s := hQ.desc (Cofan.mk P.pt fun a => D.map a.2 ≫ P.ι.app ⟨a.1.2⟩)
    let t := hQ.desc (Cofan.mk P.pt fun a => P.ι.app ⟨a.1.1⟩)
    ∀ e : Cofork s t, IsColimit e →
      ∃ c : Cocone D, Nonempty (IsColimit c) ∧
        ∃ h : e.pt = c.pt, ∀ j, c.ι.app j = P.ι.app ⟨j⟩ ≫ e.π ≫ eqToHom h := by
  intro C _ J _ D P Q hP hQ s t e he
  have hs : ∀ a : Σ p : J × J, p.1 ⟶ p.2,
      Q.ι.app ⟨a⟩ ≫ s = D.map a.2 ≫ P.ι.app ⟨a.1.2⟩ :=
    fun a => hQ.fac _ ⟨a⟩
  have ht : ∀ a : Σ p : J × J, p.1 ⟶ p.2,
      Q.ι.app ⟨a⟩ ≫ t = P.ι.app ⟨a.1.1⟩ :=
    fun a => hQ.fac _ ⟨a⟩
  refine ⟨_, ⟨buildIsColimit (F := D) s t hs ht hQ hP he⟩, rfl, fun j => ?_⟩
  exact congrArg (fun k => P.ι.app ⟨j⟩ ≫ k) (Category.comp_id e.π).symm

theorem smallLimits :
  ∀ (C : Type u) [Category.{v} C] [HasProducts.{w} C] [HasEqualizers C],
    HasLimitsOfSize.{w,w} C := by
  intro C _ _ _
  exact has_limits_of_hasEqualizers_and_products

theorem smallColimits :
  ∀ (C : Type u) [Category.{v} C] [HasCoproducts.{w} C] [HasCoequalizers C],
    HasColimitsOfSize.{w,w} C := by
  intro C _ _ _
  exact has_colimits_of_hasCoequalizers_and_coproducts

private noncomputable abbrev finOfArrows (J : Type w) [SmallCategory J]
    [Finite (Σ p : J × J, p.1 ⟶ p.2)] : FinCategory J where
  fintypeObj := by
    haveI := Finite.of_surjective (fun a : Σ p : J × J, p.1 ⟶ p.2 => a.1.1)
      (fun j => ⟨⟨(j,j), 𝟙 j⟩, rfl⟩)
    exact Fintype.ofFinite J
  fintypeHom i j := by
    haveI := Finite.of_injective (fun f : i ⟶ j => (⟨(i,j), f⟩ : Σ p : J × J, p.1 ⟶ p.2))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
    exact Fintype.ofFinite _

theorem finiteLimitsBinary :
  ∀ (C : Type u) [Category.{v} C] [HasTerminal C] [HasBinaryProducts C] [HasEqualizers C]
    (J : Type w) [SmallCategory J] [Finite (Σ p : J × J, p.1 ⟶ p.2)], HasLimitsOfShape J C := by
  intro C _ _ _ _ J _ _
  let := finOfArrows J
  have : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  have : HasFiniteLimits C := hasFiniteLimits_of_hasEqualizers_and_finite_products
  infer_instance

theorem finiteColimitsBinary :
  ∀ (C : Type u) [Category.{v} C] [HasInitial C] [HasBinaryCoproducts C] [HasCoequalizers C]
    (J : Type w) [SmallCategory J] [Finite (Σ p : J × J, p.1 ⟶ p.2)], HasColimitsOfShape J C := by
  intro C _ _ _ _ J _ _
  let := finOfArrows J
  have : HasFiniteCoproducts C := hasFiniteCoproducts_of_has_binary_and_initial
  have : HasFiniteColimits C := hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts
  infer_instance

theorem finiteLimitsPullbacks :
  ∀ (C : Type u) [Category.{v} C] [HasTerminal C] [HasPullbacks C]
    (J : Type w) [SmallCategory J] [Finite (Σ p : J × J, p.1 ⟶ p.2)], HasLimitsOfShape J C := by
  intro C _ _ _ J _ _
  let := finOfArrows J
  have : HasFiniteLimits C := hasFiniteLimits_of_hasTerminal_and_pullbacks
  infer_instance

theorem finiteColimitsPushouts :
  ∀ (C : Type u) [Category.{v} C] [HasInitial C] [HasPushouts C]
    (J : Type w) [SmallCategory J] [Finite (Σ p : J × J, p.1 ⟶ p.2)], HasColimitsOfShape J C := by
  intro C _ _ _ J _ _
  let := finOfArrows J
  have : HasFiniteColimits C := hasFiniteColimits_of_hasInitial_and_pushouts
  infer_instance

theorem diagonalEqualizer :
  ∀ {C : Type u} [Category.{v} C] {X Y : C} (f g : X ⟶ Y) [HasBinaryProduct Y Y]
    [HasPullback (prod.lift f g) (prod.lift (𝟙 Y) (𝟙 Y))],
    let i := pullback.fst (prod.lift f g) (prod.lift (𝟙 Y) (𝟙 Y))
    ∃ h : i ≫ f = i ≫ g, Nonempty (IsLimit (Fork.ofι i h)) := by
  intro C _ X Y f g _ _ i
  let j := pullback.snd (prod.lift f g) (prod.lift (𝟙 Y) (𝟙 Y))
  have w : i ≫ prod.lift f g = j ≫ prod.lift (𝟙 Y) (𝟙 Y) := pullback.condition
  have hf : i ≫ f = j := by simpa using eq_whisker w prod.fst
  have hg : i ≫ g = j := by simpa using eq_whisker w prod.snd
  refine ⟨hf.trans hg.symm, ⟨Fork.IsLimit.mk _
    (fun s => pullback.lift s.ι (s.ι ≫ f) ?_) ?_ ?_⟩⟩
  · apply prod.hom_ext
    · simp
    · simp [s.condition]
  · intro s
    exact pullback.lift_fst _ _ _
  · intro s m hm
    change m ≫ i = s.ι at hm
    apply pullback.hom_ext
    · exact hm.trans (pullback.lift_fst _ _ _).symm
    · rw [pullback.lift_snd]
      change m ≫ j = s.ι ≫ f
      exact (whisker_eq m hf.symm).trans ((Category.assoc m i f).symm.trans (eq_whisker hm f))

theorem codiagonalCoequalizer :
  ∀ {C : Type u} [Category.{v} C] {X Y : C} (f g : X ⟶ Y) [HasBinaryCoproduct X X]
    [HasPushout (coprod.desc f g) (coprod.desc (𝟙 X) (𝟙 X))],
    let i := pushout.inl (coprod.desc f g) (coprod.desc (𝟙 X) (𝟙 X))
    ∃ h : f ≫ i = g ≫ i, Nonempty (IsColimit (Cofork.ofπ i h)) := by
  intro C _ X Y f g _ _ i
  let j := pushout.inr (coprod.desc f g) (coprod.desc (𝟙 X) (𝟙 X))
  have w : coprod.desc f g ≫ i = coprod.desc (𝟙 X) (𝟙 X) ≫ j := pushout.condition
  have hf : f ≫ i = j := by simpa using whisker_eq coprod.inl w
  have hg : g ≫ i = j := by simpa using whisker_eq coprod.inr w
  refine ⟨hf.trans hg.symm, ⟨Cofork.IsColimit.mk _
    (fun s => pushout.desc s.π (f ≫ s.π) ?_) ?_ ?_⟩⟩
  · apply coprod.hom_ext
    · simp
    · simp [s.condition]
  · intro s
    exact pushout.inl_desc _ _ _
  · intro s m hm
    change i ≫ m = s.π at hm
    apply pushout.hom_ext
    · exact hm.trans (pushout.inl_desc _ _ _).symm
    · rw [pushout.inr_desc]
      change j ≫ m = f ≫ s.π
      exact (eq_whisker hf.symm m).trans ((Category.assoc f i m).trans (whisker_eq f hm))

end JointFoundations.FND08
