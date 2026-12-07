import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CommonProjectiveSurfaceModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupAlongSmoothCenter
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveIdealGenerators
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReesProjectiveEmbedding
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ResolvingSurfaceMapToProjectiveTarget
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveSurfaceComponents
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTypeClosedPoints
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.CommonProjectiveSurfaceModel
open Specs.SchemeFoundations.PrincipalizingRegularSurfaceIdeals (PointBlowupSequence)
open Specs.SchemeFoundations.SmoothSurfaceComponents (PointSequence pointBlowup pointIdeal)
open Specs.SchemeFoundations.BlowupOfIdeal (imageIdeal)
open Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus (regularSurface)
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)

universe u

namespace SchemeFoundations.CommonProjectiveSurfaceModel

noncomputable section

open private blowup_isProper from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup

private structure TowerProperties {X W : Scheme.{u}} (p : W ⟶ X) : Prop where
  integral : IsIntegral W
  noetherian : IsNoetherian W
  regular : regularSurface W
  proper : IsProper p

private theorem towerProperties {X W : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (hX : regularSurface X) {s : Set X} {p : W ⟶ X} {n : ℕ}
    (h : PointBlowupSequence X s W p n) : TowerProperties p := by
  induction h with
  | nil => exact ⟨inferInstance, inferInstance, hX, inferInstance⟩
  | @snoc Z q n prev z _ _ hint hnoeth hreg hd ih =>
      have : IsNoetherian Z := ih.noetherian
      have : IsProper q := ih.proper
      have : IsProper (pointBlowup z).hom := blowup_isProper Z (pointIdeal z)
      exact ⟨hint, hnoeth, ⟨hd, hreg⟩, inferInstanceAs (IsProper ((pointBlowup z).hom ≫ q))⟩

private def appendPointBlowup {X Z : Scheme.{u}} (s : PointSequence X Z) (p : Z)
    (hp : IsClosed ({p} : Set Z)) : PointSequence X (pointBlowup p).left := by
  induction s with
  | nil X => exact .cons p hp (.nil _)
  | cons q hq tail ih => exact .cons q hq (ih p hp)

@[simp]
private theorem appendPointBlowup_map {X Z : Scheme.{u}} (s : PointSequence X Z) (p : Z)
    (hp : IsClosed ({p} : Set Z)) :
    (appendPointBlowup s p hp).map = (pointBlowup p).hom ≫ s.map := by
  induction s with
  | nil => simp [appendPointBlowup, PointSequence.map]
  | cons q hq tail ih =>
      change (appendPointBlowup tail p hp).map ≫ (pointBlowup q).hom = _
      rw [ih, Category.assoc]
      rfl

/-- Forget the regularity certificates on a tower over an integral surface
to obtain a tower of the same actual point blowups. -/
theorem towerOfRegularSurfaceSequence {X W : Scheme.{u}} {s : Set X} {p : W ⟶ X}
    {n : ℕ} (hp : PointBlowupSequence X s W p n) :
    ∃ tower : PointSequence X W, tower.map = p := by
  induction hp with
  | nil => exact ⟨.nil _, rfl⟩
  | snoc _ z hclosed _ _ _ _ _ ih =>
      obtain ⟨tower, htower⟩ := ih
      exact ⟨appendPointBlowup tower z hclosed, by rw [appendPointBlowup_map, htower]⟩

private theorem isPointBlowupComposite_of_sequence {X Z W : Scheme.{u}} {s : Set X}
    {p : Z ⟶ X} {n : ℕ} (hp : PointBlowupSequence X s Z p n)
    (e : W ≅ Z) {q : W ⟶ X} (hq : e.hom ≫ p = q) :
    IsPointBlowupComposite q := by
  obtain ⟨tower, rfl⟩ := towerOfRegularSurfaceSequence hp
  exact ⟨Z, tower, e, hq⟩

/-- The agreement furnished by resolution gives a dense open of the resolving
surface on which the two maps induce the specified identification. -/
theorem inducesPartialIso_of_resolution {W X Y : Scheme.{u}} [IsIntegral W]
    (p : W ⟶ X) (q : W ⟶ Y) (α : X.PartialIso Y)
    [IsIso (pullback.snd p α.source.ι)]
    (h : pullback.fst p α.source.ι ≫ q =
      pullback.snd p α.source.ι ≫ α.iso.hom ≫ α.target.ι) :
    InducesPartialIso p q α := by
  let T := p ⁻¹ᵁ α.source
  let e := pullbackRestrictIsoRestrict p α.source
  let a := e.inv ≫ pullback.snd p α.source.ι
  have ha : IsIso a := inferInstance
  have hX : T.ι ≫ p = a ≫ α.source.ι := by
    dsimp [a, T, e]
    rw [Category.assoc, ← pullback.condition, pullbackRestrictIsoRestrict_inv_fst_assoc]
  have hY : T.ι ≫ q = a ≫ α.iso.hom ≫ α.target.ι := by
    dsimp [a, T, e]
    rw [Category.assoc, ← h, pullbackRestrictIsoRestrict_inv_fst_assoc]
  have hd : Dense (T : Set W) := by
    have : Nonempty X := Nonempty.map p (inferInstance : Nonempty W)
    apply T.2.dense
    · have hsource := α.dense_source.nonempty
      obtain ⟨z, hz⟩ := hsource
      let t : T.toScheme := inv a ⟨z, hz⟩
      exact ⟨t.val, t.property⟩
  exact ⟨T, a, hd, inferInstance, inferInstance, hX, hY⟩

private theorem isDominant_of_inducesPartialIso {W X Y : Scheme.{u}}
    {p : W ⟶ X} {q : W ⟶ Y} {α : X.PartialIso Y}
    (h : InducesPartialIso p q α) : IsDominant q := by
  obtain ⟨T, a, _, _, ha, _, hq⟩ := h
  have : IsDominant α.target.ι := Opens.isDominant_ι α.dense_target
  have : IsDominant (T.ι ≫ q) := hq ▸ inferInstanceAs
    (IsDominant (a ≫ α.iso.hom ≫ α.target.ι))
  exact IsDominant.of_comp T.ι q

private theorem genericStalkIso_of_inducesPartialIso {W X Y : Scheme.{u}} [IsIntegral W]
    {p : W ⟶ X} {q : W ⟶ Y} {α : X.PartialIso Y}
    (h : InducesPartialIso p q α) : IsIso (q.stalkMap (genericPoint W)) := by
  obtain ⟨T, a, hT, ha, _, _, hq⟩ := h
  have hη : genericPoint W ∈ T := by
    apply ((genericPoint_spec W).mem_open_set_iff T.2).mpr
    obtain ⟨z, hz⟩ := hT.nonempty
    exact ⟨z, Set.mem_univ _, hz⟩
  let z : T.toScheme := ⟨genericPoint W, hη⟩
  have h₀ : IsIso ((T.ι ≫ q).stalkMap z) := by
    rw [hq]
    infer_instance
  have : IsIso (q.stalkMap (T.ι z) ≫ T.ι.stalkMap z) := by
    rw [← Scheme.Hom.stalkMap_comp]
    exact h₀
  change IsIso (q.stalkMap (T.ι z))
  exact IsIso.of_isIso_comp_right (q.stalkMap (T.ι z)) (T.ι.stalkMap z)

open SchemeFoundations.ProjectiveMorphismCalculus (isProper_of_classicallyProjective)

/-- Resolve the specified identification on integral regular surfaces, then
apply factorization to the resulting proper birational morphism. This records
the same source tower so its geometric properties can be verified by induction. -/
private theorem resolveAndFactor
    {S X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    (x : X ⟶ S) (y : Y ⟶ S) (hx : ClassicallyProjective x) (hy : ClassicallyProjective y)
    (hX : regularSurface X) (hY : regularSurface Y)
    (α : X.PartialIso Y) (hα : α.IsOver x y) :
    ∃ (W : Scheme.{u}) (p : W ⟶ X) (q : W ⟶ Y) (n : ℕ),
      PointBlowupSequence X (α.source : Set X)ᶜ W p n ∧
      q ≫ y = p ≫ x ∧ IsPointBlowupComposite q ∧ InducesPartialIso p q α := by
  obtain ⟨N, i, hi, hiy⟩ := hy
  obtain ⟨W, p, n, q, hp, hIso, hq, hcomp⟩ :=
    SchemeFoundations.ResolvingSurfaceMapToProjectiveTarget.resolve S X x hX.2 hX.1
      N Y i α.source α.dense_source (α.iso.hom ≫ α.target.ι) (by
        simpa only [Category.assoc, hiy] using hα)
  have hqy : q ≫ y = p ≫ x := by simpa only [Category.assoc, hiy] using hq
  have hprops := towerProperties hX hp
  have : IsIntegral W := hprops.integral
  have : IsNoetherian W := hprops.noetherian
  have : IsProper p := hprops.proper
  have : IsProper x := isProper_of_classicallyProjective x hx
  have : IsProper y := isProper_of_classicallyProjective y ⟨N, i, hi, hiy⟩
  have : IsProper (q ≫ y) := hqy.symm ▸ inferInstanceAs (IsProper (p ≫ x))
  have : IsProper q := IsProper.of_comp q y
  have hcompare := inducesPartialIso_of_resolution p q α hcomp
  have : IsDominant q := isDominant_of_inducesPartialIso hcompare
  have : IsIso (q.stalkMap (genericPoint W)) := genericStalkIso_of_inducesPartialIso hcompare
  obtain ⟨Z, b, m, e, hb, hbq⟩ :=
    FactorizationOfProperBirationalSurfaceMaps.factorsAsPointBlowups q hprops.regular hY
  exact ⟨W, p, q, n, hp, hqy, isPointBlowupComposite_of_sequence hb e hbq, hcompare⟩

/-- In a space with open irreducible components, intersection with a dense
open induces a bijection on irreducible components. -/
def componentsOfDenseOpen {X : Scheme.{u}} (U : X.Opens) (hU : Dense (U : Set X))
    (hopen : ∀ C : irreducibleComponents X, IsOpen C.1) :
    irreducibleComponents X ≃ irreducibleComponents U.toScheme := by
  let f : irreducibleComponents X → irreducibleComponents U.toScheme := fun C =>
    ⟨U.ι ⁻¹' C.1, preimage_mem_irreducibleComponents C.2 U.ι.isOpenEmbedding
      (by simpa using hU.inter_open_nonempty C.1 (hopen C) C.2.1.1)⟩
  have hclosure (C : irreducibleComponents X) : closure (U.ι '' (f C).1) = C.1 :=
    closure_image_preimage_of_isPreirreducible U.ι U.ι.isOpenEmbedding.isOpenMap C.1
      (f C).2.1.1 C.2.1.2 (isClosed_of_mem_irreducibleComponents _ C.2)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro C D h
    apply Subtype.ext
    rw [← hclosure C, ← hclosure D, h]
  · intro D
    obtain ⟨z, hz⟩ := D.2.1.1
    let C : irreducibleComponents X :=
      ⟨irreducibleComponent (U.ι z), irreducibleComponent_mem_irreducibleComponents _⟩
    have hC : z ∈ (f C).1 := mem_irreducibleComponent
    have hclopen : IsClopen (f C).1 :=
      ⟨(isClosed_of_mem_irreducibleComponents _ (f C).2), (hopen C).preimage U.ι.continuous⟩
    have hsub : D.1 ⊆ (f C).1 := by
      by_contra hn
      have hne : (D.1 ∩ (f C).1ᶜ).Nonempty := by
        obtain ⟨w, hw, hw'⟩ := Set.not_subset.mp hn
        exact ⟨w, hw, hw'⟩
      obtain ⟨w, _, hw, hw'⟩ := D.2.1.2 _ _ hclopen.2 hclopen.1.isOpen_compl
        ⟨z, hz, hC⟩ hne
      exact hw' hw
    exact ⟨C, Subtype.ext (subset_antisymm (D.2.2 (f C).2.1 hsub) hsub)⟩

/-- Match the components met by the source and target opens of a partial
isomorphism. The equivalence is induced by the actual open isomorphism. -/
def matchComponents {X Y : Scheme.{u}} (α : X.PartialIso Y)
    (hx : ∀ C : irreducibleComponents X, IsOpen C.1)
    (hy : ∀ C : irreducibleComponents Y, IsOpen C.1) :
    irreducibleComponents X ≃ irreducibleComponents Y := by
  let e := α.iso.schemeIsoToHomeo
  let a := irreducibleComponentsEquivOfIsPreirreducibleFiber e e.continuous e.isOpenMap
    (fun x => (Set.subsingleton_singleton.preimage e.injective).isPreirreducible)
    e.surjective
  exact (componentsOfDenseOpen α.source α.dense_source hx).trans
    (a.symm.toEquiv.trans (componentsOfDenseOpen α.target α.dense_target hy).symm)

theorem matchComponents_preimage {X Y : Scheme.{u}} (α : X.PartialIso Y)
    (hx : ∀ C : irreducibleComponents X, IsOpen C.1)
    (hy : ∀ C : irreducibleComponents Y, IsOpen C.1)
    (C : irreducibleComponents X) :
    α.iso.hom ⁻¹' (α.target.ι ⁻¹' (matchComponents α hx hy C).1) =
      α.source.ι ⁻¹' C.1 := by
  let e := α.iso.schemeIsoToHomeo
  let a := irreducibleComponentsEquivOfIsPreirreducibleFiber e e.continuous e.isOpenMap
    (fun x => (Set.subsingleton_singleton.preimage e.injective).isPreirreducible)
    e.surjective
  let S := componentsOfDenseOpen α.source α.dense_source hx
  let T := componentsOfDenseOpen α.target α.dense_target hy
  change α.iso.hom ⁻¹' (T (T.symm (a.symm (S C)))).1 = (S C).1
  rw [T.apply_symm_apply]
  exact congrArg Subtype.val (a.apply_symm_apply (S C))

private def swapOpenPreimages {X : Scheme.{u}} (U V : X.Opens) :
    (U.ι ⁻¹ᵁ V).toScheme ≅ (V.ι ⁻¹ᵁ U).toScheme :=
  (pullbackRestrictIsoRestrict U.ι V).symm ≪≫ pullbackSymmetry _ _ ≪≫
    pullbackRestrictIsoRestrict V.ι U

@[reassoc]
private theorem swapOpenPreimages_hom_ι {X : Scheme.{u}} (U V : X.Opens) :
    (swapOpenPreimages U V).hom ≫ (V.ι ⁻¹ᵁ U).ι = U.ι ∣_ V := by
  simp [swapOpenPreimages, morphismRestrict, Category.assoc]

/-- Restrict a partial isomorphism to a pair of matching open components. -/
abbrev componentPartialIso {X Y : Scheme.{u}} (α : X.PartialIso Y)
    (U : X.Opens) (V : Y.Opens)
    (hUV : α.source.ι ⁻¹ᵁ U = α.iso.hom ⁻¹ᵁ (α.target.ι ⁻¹ᵁ V)) :
    U.toScheme.PartialIso V.toScheme where
  source := U.ι ⁻¹ᵁ α.source
  dense_source := α.dense_source.preimage U.ι.isOpenEmbedding.isOpenMap
  target := V.ι ⁻¹ᵁ α.target
  dense_target := α.dense_target.preimage V.ι.isOpenEmbedding.isOpenMap
  iso := swapOpenPreimages U α.source ≪≫ α.source.toScheme.isoOfEq hUV ≪≫
    α.iso.hom.preimageIso (α.target.ι ⁻¹ᵁ V) ≪≫ swapOpenPreimages α.target V

@[reassoc]
theorem componentPartialIso_comp {X Y : Scheme.{u}} (α : X.PartialIso Y)
    (U : X.Opens) (V : Y.Opens)
    (hUV : α.source.ι ⁻¹ᵁ U = α.iso.hom ⁻¹ᵁ (α.target.ι ⁻¹ᵁ V)) :
    (componentPartialIso α U V hUV).iso.hom ≫ (componentPartialIso α U V hUV).target.ι ≫ V.ι =
      (U.ι ∣_ α.source) ≫ α.iso.hom ≫ α.target.ι := by
  simp only [componentPartialIso, Iso.trans_hom, Category.assoc, swapOpenPreimages_hom_ι_assoc,
    morphismRestrict_ι, Scheme.Hom.preimageIso_hom_ι_assoc, Scheme.isoOfEq_hom_ι_assoc]

theorem componentPartialIso_isOver {X Y S : Scheme.{u}} {x : X ⟶ S} {y : Y ⟶ S}
    {α : X.PartialIso Y} (hα : α.IsOver x y) (U : X.Opens) (V : Y.Opens)
    (hUV : α.source.ι ⁻¹ᵁ U = α.iso.hom ⁻¹ᵁ (α.target.ι ⁻¹ᵁ V)) :
    (componentPartialIso α U V hUV).IsOver (U.ι ≫ x) (V.ι ≫ y) := by
  unfold Scheme.PartialIso.IsOver
  rw [componentPartialIso_comp_assoc]
  change (U.ι ∣_ α.source ≫ α.iso.hom ≫ α.target.ι) ≫ y =
    (U.ι ⁻¹ᵁ α.source).ι ≫ U.ι ≫ x
  simp only [Category.assoc, hα, morphismRestrict_ι_assoc]

private theorem sigmaDesc_dominant_of_cover {ι : Type u} {A B : ι → Scheme.{u}}
    {Z : Scheme.{u}} (f : ∀ i, A i ⟶ B i) [∀ i, IsDominant (f i)]
    (j : ∀ i, B i ⟶ Z) [∀ i, IsOpenImmersion (j i)]
    (hcover : ⨆ i, (j i).opensRange = ⊤) :
    IsDominant (Sigma.desc fun i => f i ≫ j i) := by
  constructor
  intro z
  have hz : z ∈ ⨆ i, (j i).opensRange := by rw [hcover]; trivial
  obtain ⟨i, b, rfl⟩ := (by
    simpa only [Opens.iSup_mk, Opens.mem_mk, Set.mem_iUnion, Opens.carrier_eq_coe, Scheme.Hom.coe_opensRange] using hz :
      ∃ i, z ∈ Set.range (j i))
  apply closure_mono (s := (j i) '' Set.range (f i)) ?_
    (mem_closure_image (j i).continuous.continuousAt ((f i).denseRange b))
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨Sigma.ι A i a, by
    simp only [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]⟩

/-- Glue compatible dense open comparisons along a disjoint union of their
domains. Density is checked in the model and in the given source open. -/
theorem inducesPartialIso_of_coproduct {ι : Type u} {A : ι → Scheme.{u}}
    {W X Y : Scheme.{u}} (p : W ⟶ X) (q : W ⟶ Y) (α : X.PartialIso Y)
    (j : ∀ i, A i ⟶ W) (a : ∀ i, A i ⟶ α.source.toScheme)
    [∀ i, IsOpenImmersion (j i)] [∀ i, IsOpenImmersion (a i)]
    (hj : Pairwise fun i k => Disjoint (Set.range (j i)) (Set.range (j k)))
    (ha : Pairwise fun i k => Disjoint (Set.range (a i)) (Set.range (a k)))
    [IsDominant (Sigma.desc j)] [IsDominant (Sigma.desc a)]
    (hp : ∀ i, j i ≫ p = a i ≫ α.source.ι)
    (hq : ∀ i, j i ≫ q = a i ≫ α.iso.hom ≫ α.target.ι) :
    InducesPartialIso p q α := by
  let J := Sigma.desc j
  let A₀ := Sigma.desc a
  have : IsOpenImmersion J := isOpenImmersion_sigmaDesc _ _ hj
  have : IsOpenImmersion A₀ := isOpenImmersion_sigmaDesc _ _ ha
  let e := J.isoOpensRange
  have he : e.inv ≫ J = J.opensRange.ι := J.isoOpensRange_inv_comp
  have hpx : J ≫ p = A₀ ≫ α.source.ι := by
    apply Sigma.hom_ext
    intro i
    simpa only [J, A₀, Sigma.ι_comp_desc_assoc] using hp i
  have hqy : J ≫ q = A₀ ≫ α.iso.hom ≫ α.target.ι := by
    apply Sigma.hom_ext
    intro i
    simpa only [J, A₀, Sigma.ι_comp_desc_assoc] using hq i
  refine ⟨J.opensRange, e.inv ≫ A₀, ?_, inferInstance, inferInstance, ?_, ?_⟩
  · simpa only [Scheme.Hom.coe_opensRange, DenseRange] using J.denseRange
  · rw [← he, Category.assoc, hpx, Category.assoc]
  · rw [← he, Category.assoc, hqy, Category.assoc]

/-- Componentwise comparisons glue to the given partial isomorphism on a dense
open of the actual scheme coproduct. -/
theorem inducesPartialIso_of_components {ι : Type u} {X Y : Scheme.{u}}
    (α : X.PartialIso Y) (U : ι → X.Opens) (V : ι → Y.Opens)
    (hUV : ∀ i, α.source.ι ⁻¹ᵁ U i = α.iso.hom ⁻¹ᵁ (α.target.ι ⁻¹ᵁ V i))
    (hcover : ⨆ i, U i = ⊤)
    (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    {W : ι → Scheme.{u}} (p : ∀ i, W i ⟶ (U i).toScheme)
    (q : ∀ i, W i ⟶ (V i).toScheme)
    (h : ∀ i, InducesPartialIso (p i) (q i) (componentPartialIso α (U i) (V i) (hUV i))) :
    InducesPartialIso (Sigma.desc fun i => p i ≫ (U i).ι)
      (Sigma.desc fun i => q i ≫ (V i).ι) α := by
  choose T a hT hOpenA hDomA hp hq using h
  let r (i : ι) := (U i).ι ∣_ α.source
  let J (i : ι) := (T i).ι ≫ Sigma.ι W i
  let A (i : ι) := a i ≫ r i
  have : ∀ i, IsDominant (T i).ι := fun i => Opens.isDominant_ι (hT i)
  have : ∀ i, IsDominant (a i) := hDomA
  have : ∀ i, IsOpenImmersion (a i) := hOpenA
  have rOpen : ∀ i, IsOpenImmersion (r i) := fun i =>
    inferInstanceAs (IsOpenImmersion ((U i).ι ∣_ α.source))
  have : ∀ i, IsOpenImmersion (J i) := fun i =>
    inferInstanceAs (IsOpenImmersion ((T i).ι ≫ Sigma.ι W i))
  have : ∀ i, IsOpenImmersion (A i) := fun i =>
    @IsOpenImmersion.comp _ _ _ (a i) (r i) (hOpenA i) (rOpen i)
  have hr (i : ι) : (r i).opensRange = α.source.ι ⁻¹ᵁ U i := by
    dsimp [r, morphismRestrict]
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackSnd,
      Scheme.Opens.opensRange_ι]
  have hrcov : ⨆ i, (r i).opensRange = ⊤ := by
    simp_rw [hr]
    rw [← Scheme.Hom.preimage_iSup, hcover]
    rfl
  have hdomJ : IsDominant (Sigma.desc J) :=
    sigmaDesc_dominant_of_cover (fun i => (T i).ι) (Sigma.ι W)
      (sigmaOpenCover W).iSup_opensRange
  have hdomA : IsDominant (Sigma.desc A) := @sigmaDesc_dominant_of_cover ι _ _ _ a hDomA r rOpen hrcov
  refine inducesPartialIso_of_coproduct _ _ α J A ?_ ?_ ?_ ?_
  · intro i j hij
    have hd : Disjoint (Set.range (Sigma.ι W i)) (Set.range (Sigma.ι W j)) := by
      simpa [disjoint_iff, Opens.ext_iff] using disjoint_opensRange_sigmaι W i j hij
    exact hd.mono (Set.range_comp_subset_range (T i).ι (Sigma.ι W i))
      (Set.range_comp_subset_range (T j).ι (Sigma.ι W j))
  · intro i j hij
    have hd : Disjoint (U i : Set X) (U j : Set X) := by
      simpa [disjoint_iff, Opens.ext_iff] using hdisj hij
    have hdr : Disjoint (Set.range (r i)) (Set.range (r j)) := by
      rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange, hr, hr]
      exact Set.disjoint_left.mpr fun z hi hj => Set.disjoint_left.mp hd hi hj
    exact hdr.mono (Set.range_comp_subset_range (a i) (r i))
      (Set.range_comp_subset_range (a j) (r j))
  · intro i
    have hp' : (T i).ι ≫ p i = a i ≫ ((U i).ι ⁻¹ᵁ α.source).ι := hp i
    change ((T i).ι ≫ Sigma.ι W i) ≫ _ = (a i ≫ (U i).ι ∣_ α.source) ≫ α.source.ι
    rw [Category.assoc, Sigma.ι_comp_desc, ← Category.assoc (T i).ι, hp']
    simp only [Category.assoc, morphismRestrict_ι]
  · intro i
    change ((T i).ι ≫ Sigma.ι W i) ≫ _ =
      (a i ≫ (U i).ι ∣_ α.source) ≫ α.iso.hom ≫ α.target.ι
    rw [Category.assoc, Sigma.ι_comp_desc, ← Category.assoc (T i).ι, hq i]
    simp only [Category.assoc]
    exact congrArg (a i ≫ ·) (componentPartialIso_comp α (U i) (V i) (hUV i))

/-- An isomorphism pulls back the closed-point ideal to the ideal of the
corresponding closed point, with the reduced residue-field structure. -/
theorem pointIdeal_comap_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (p : X)
    (hp : IsClosed ({p} : Set X)) : (pointIdeal (e.hom p)).comap e.hom = pointIdeal p := by
  have hp' : IsClosed ({e.hom p} : Set Y) := by
    rw [← Set.image_singleton]
    exact e.schemeIsoToHomeo.isClosedMap _ hp
  let a := X.fromSpecResidueField p
  let b := Y.fromSpecResidueField (e.hom p)
  let φ := Spec.map (e.hom.residueFieldMap p)
  have : IsClosedImmersion b := isClosed_singleton_iff_isClosedImmersion.mp hp'
  have : IsIso φ := inferInstance
  have h : IsPullback a φ e.hom b :=
    IsPullback.of_vert_isIso ⟨(e.hom.SpecMap_residueFieldMap_fromSpecResidueField p).symm⟩
  change b.ker.comap e.hom = a.ker
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.Hom.ker_comp_of_isIso h.isoPullback.hom, h.isoPullback_hom_fst]

/-- Point blowups along corresponding closed points agree under an
isomorphism of their base schemes. -/
theorem pointBlowup_iso_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (p : X)
    (hp : IsClosed ({p} : Set X)) :
    ∃ b : (pointBlowup p).left ≅ (pointBlowup (e.hom p)).left,
      b.hom ≫ (pointBlowup (e.hom p)).hom = (pointBlowup p).hom ≫ e.hom := by
  have hI : imageIdeal (pointIdeal (e.hom p)) e.hom = pointIdeal p :=
    pointIdeal_comap_of_iso e p hp
  obtain ⟨_, _, _, _, _, _, _, g, ⟨_, hg⟩, _⟩ :=
    SchemeFoundations.BlowupUniversalProperty.flatBaseChange (pointIdeal (e.hom p)) e.hom
  have hh : ∃ g, IsPullback g
      (Specs.SchemeFoundations.BlowupOfIdeal.blowup X (imageIdeal (pointIdeal (e.hom p)) e.hom)).hom
      (pointBlowup (e.hom p)).hom e.hom := ⟨g, hg⟩
  rw [hI] at hh
  obtain ⟨g, hg⟩ := hh
  have : IsIso g := hg.isIso_fst_of_isIso
  exact ⟨asIso g, hg.w⟩

private def towerLength : {X Z : Scheme.{u}} → PointSequence X Z → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ tail => towerLength tail + 1

/-- Rebase an actual sequence of point blowups along an isomorphism. -/
theorem rebasePointSequence {X Y Z : Scheme.{u}} (s : PointSequence X Z) (e : X ≅ Y) :
    ∃ (Z' : Scheme.{u}) (t : PointSequence Y Z') (e' : Z ≅ Z'),
      e'.hom ≫ t.map = s.map ≫ e.hom ∧ towerLength t = towerLength s := by
  induction s generalizing Y with
  | nil X =>
      exact ⟨Y, .nil _, e, by simp [PointSequence.map], rfl⟩
  | cons p hp tail ih =>
      have hp' : IsClosed ({e.hom p} : Set Y) := by
        rw [← Set.image_singleton]
        exact e.schemeIsoToHomeo.isClosedMap _ hp
      obtain ⟨b, hb⟩ := pointBlowup_iso_of_iso e p hp
      obtain ⟨Z', t, e', he', hl⟩ := ih b
      refine ⟨Z', .cons (e.hom p) hp' t, e', ?_, ?_⟩
      · rw [PointSequence.map, PointSequence.map, ← Category.assoc, he', Category.assoc,
          hb, Category.assoc]
      · exact congrArg (· + 1) hl

private def compPointSequences {X Y Z : Scheme.{u}}
    (p : PointSequence X Y) (q : PointSequence Y Z) : PointSequence X Z := by
  induction p with
  | nil X => exact q
  | cons c hc tail ih => exact .cons c hc (ih q)

private theorem compPointSequences_map {X Y Z : Scheme.{u}}
    (p : PointSequence X Y) (q : PointSequence Y Z) :
    (compPointSequences p q).map = q.map ≫ p.map := by
  induction p with
  | nil => simp [compPointSequences, PointSequence.map]
  | cons c hc tail ih =>
      change (compPointSequences tail q).map ≫ (pointBlowup c).hom = _
      rw [ih, Category.assoc]
      rfl

/-- Finite point-blowup compositions compose, including the endpoint
isomorphisms of both towers. -/
theorem pointBlowupComposite_comp {X Y Z : Scheme.{u}} {p : Y ⟶ X} {q : Z ⟶ Y}
    (hp : Specs.SchemeFoundations.CommonProjectiveSurfaceModel.IsPointBlowupComposite p)
    (hq : Specs.SchemeFoundations.CommonProjectiveSurfaceModel.IsPointBlowupComposite q) :
    Specs.SchemeFoundations.CommonProjectiveSurfaceModel.IsPointBlowupComposite (q ≫ p) := by
  obtain ⟨W, s, e, rfl⟩ := hp
  obtain ⟨V, t, d, rfl⟩ := hq
  obtain ⟨V', t', g, hg, _⟩ := rebasePointSequence t e
  exact ⟨V', compPointSequences s t', d ≪≫ g, by
    simp only [Iso.trans_hom, compPointSequences_map, Category.assoc]
    rw [← Category.assoc g.hom, hg, Category.assoc]⟩

open scoped BigOperators
open Specs.SchemeFoundations.CommonProjectiveSurfaceModel (IsPointBlowupComposite)
open Specs.SchemeFoundations.SmoothSurfaceComponents (IntegralPartition PointBlowupComponentsStatement)

private theorem exists_firstPointBlowup {X W : Scheme.{u}} (s : PointSequence X W)
    (h : 0 < towerLength s) :
    ∃ (p : X) (_hp : IsClosed ({p} : Set X))
      (t : PointSequence (pointBlowup p).left W),
      s.map = t.map ≫ (pointBlowup p).hom ∧ towerLength s = towerLength t + 1 := by
  cases s with
  | nil => exact (Nat.lt_irrefl 0 h).elim
  | cons p hp t => exact ⟨p, hp, t, rfl, rfl⟩

private theorem zeroLength_isIso {X W : Scheme.{u}} (s : PointSequence X W)
    (h : towerLength s = 0) : IsIso s.map := by
  cases s with
  | nil => exact inferInstanceAs (IsIso (𝟙 X))
  | cons _ _ t => exact (Nat.succ_ne_zero _ h).elim

private theorem pointBlowupComposite_precomp_iso {W Z X : Scheme.{u}}
    (e : W ≅ Z) {f : Z ⟶ X} (hf : IsPointBlowupComposite f) :
    IsPointBlowupComposite (e.hom ≫ f) := by
  obtain ⟨Z', s, e', rfl⟩ := hf
  exact ⟨Z', s, e ≪≫ e', Category.assoc _ _ _⟩

private theorem assembleTowersAux {ι : Type u} [Fintype ι]
    (compare : PointBlowupComponentsStatement.{u}) (n : ℕ) :
    ∀ {X : Scheme.{u}} (U : ι → X.Opens) (_hU : IntegralPartition U)
      {W : ι → Scheme.{u}} (s : ∀ i, PointSequence (U i).toScheme (W i)),
      (∑ i, towerLength (s i)) = n →
      IsPointBlowupComposite (Sigma.desc (fun i => (s i).map ≫ (U i).ι)) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X U hU W s hn
    by_cases hzero : ∀ i, towerLength (s i) = 0
    · let f (i : ι) := (s i).map ≫ (U i).ι
      have : ∀ i, IsIso (s i).map := fun i => zeroLength_isIso (s i) (hzero i)
      have : ∀ i, IsOpenImmersion (f i) := fun i =>
        IsOpenImmersion.comp (s i).map (U i).ι
      have hr (i : ι) : (f i).opensRange = U i := by
        dsimp [f]
        rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
      have hc := nonempty_isColimit_cofanMk_of f (by simpa only [hr] using hU.cover)
        (by simpa only [Function.onFun_apply, hr] using hU.disjoint)
      have : IsIso (Sigma.desc f) := by
        simpa only [Cofan.nonempty_isColimit_iff_isIso_sigmaDesc, cofan_mk_inj, Cofan.mk_pt] using hc
      exact ⟨X, .nil _, asIso (Sigma.desc f), Category.comp_id _⟩
    · push Not at hzero
      obtain ⟨i, hi⟩ := hzero
      obtain ⟨p, hp, tail, hs, hlen⟩ := exists_firstPointBlowup (s i) (Nat.pos_of_ne_zero hi)
      let z := (U i).ι p
      have hz : IsClosed ({z} : Set X) := by
        rw [← Set.image_singleton]
        exact (hU.closed i).isClosedEmbedding_subtypeVal.isClosedMap _ hp
      let π := (pointBlowup z).hom
      let V (j : ι) := π ⁻¹ᵁ U j
      have hc := compare U hU z hz
      have hlocal (j : ι) :
          ∃ (Z : Scheme.{u}) (t : PointSequence (V j).toScheme Z) (e : W j ≅ Z),
            e.hom ≫ t.map ≫ (π ∣_ U j) = (s j).map ∧
            towerLength t + (if j = i then 1 else 0) = towerLength (s j) := by
        by_cases hji : j = i
        · subst j
          obtain ⟨b, hb, _⟩ := hc.affected i p.property
          change b.hom ≫ (π ∣_ U i) = (pointBlowup p).hom at hb
          obtain ⟨Z, t, e, he, ht⟩ := rebasePointSequence tail b
          refine ⟨Z, t, e, ?_, by simpa [ht] using hlen.symm⟩
          exact ((Category.assoc e.hom t.map _).symm.trans (congrArg (· ≫ (π ∣_ U i)) he)).trans
            ((Category.assoc tail.map b.hom _).trans ((congrArg (tail.map ≫ ·) hb).trans hs.symm))
        · have hzj : z ∉ U j := by
            intro hzj
            exact (disjoint_iff_inf_le.mp (hU.disjoint (Ne.symm hji)))
              (show z ∈ U i ⊓ U j from ⟨p.property, hzj⟩)
          have hπ : IsIso (π ∣_ U j) := (hc.unaffected j hzj).2.1
          let b : (U j).toScheme ≅ (V j).toScheme := (asIso (π ∣_ U j)).symm
          obtain ⟨Z, t, e, he, ht⟩ := rebasePointSequence (s j) b
          refine ⟨Z, t, e, ?_, by simpa [hji] using ht⟩
          rw [← Category.assoc e.hom, he, Category.assoc]
          simp [b]
      choose Z t e he hlen using hlocal
      have hlt : (∑ j, towerLength (t j)) < n := by
        rw [← hn]
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
        · rw [← hlen j]
          exact Nat.le_add_right ..
        · rw [← hlen i, ite_eq_left rfl]
          exact Nat.lt_succ_self _
      let g := Sigma.desc (fun j => (t j).map ≫ (V j).ι)
      have hg : IsPointBlowupComposite g :=
        ih _ hlt V hc.partition t rfl
      have hb : IsPointBlowupComposite π :=
        ⟨_, .cons z hz (.nil _), Iso.refl _, by simp [π, PointSequence.map]⟩
      let es := Sigma.mapIso e
      have hcomp := pointBlowupComposite_precomp_iso es (pointBlowupComposite_comp hb hg)
      have heq : es.hom ≫ g ≫ π = Sigma.desc (fun j => (s j).map ≫ (U j).ι) := by
        apply Sigma.hom_ext
        intro j
        simp only [es, g, Sigma.ι_mapIso_hom_assoc, Sigma.ι_comp_desc_assoc,
          Sigma.ι_comp_desc, Category.assoc]
        have hr : (V j).ι ≫ π = (π ∣_ U j) ≫ (U j).ι := (morphismRestrict_ι π (U j)).symm
        rw [hr]
        simpa only [Category.assoc] using congrArg (· ≫ (U j).ι) (he j)
      rwa [heq] at hcomp

/-- Finite families of point-blowup towers on clopen integral components
assemble into an actual point-blowup tower on the whole scheme. -/
theorem assemblePointBlowupComposites
    {ι : Type u} [Finite ι] (compare : PointBlowupComponentsStatement.{u})
    {X : Scheme.{u}} (U : ι → X.Opens) (hU : IntegralPartition U)
    {W : ι → Scheme.{u}} (f : ∀ i, W i ⟶ (U i).toScheme)
    (hf : ∀ i, IsPointBlowupComposite (f i)) :
    IsPointBlowupComposite (Sigma.desc (fun i => f i ≫ (U i).ι)) := by
  classical
  let := Fintype.ofFinite ι
  choose Z s e he using hf
  let es := Sigma.mapIso e
  have h := pointBlowupComposite_precomp_iso es (assembleTowersAux compare _ U hU s rfl)
  have heq : es.hom ≫ Sigma.desc (fun i => (s i).map ≫ (U i).ι) =
      Sigma.desc (fun i => f i ≫ (U i).ι) := by
    apply Sigma.hom_ext
    intro i
    simp only [es, Sigma.ι_mapIso_hom_assoc, Sigma.ι_comp_desc,
      Category.assoc, ← he i]
  rwa [heq] at h

private theorem smoothPointCenter {k : Type u} [Field k]
    {X : Scheme.{u}} (x : X ⟶ Spec (.of k))
    (p : X) (hp : IsClosed ({p} : Set X))
    (hb : Function.Bijective (Specs.SchemeFoundations.FiniteTypeClosedPoints.residueScalarMap x p)) :
    Smooth ((pointIdeal p).subschemeι ≫ x) := by
  let f := X.fromSpecResidueField p
  have : IsClosedImmersion f := isClosed_singleton_iff_isClosedImmersion.mp hp
  have hdecomp : f.toImage ≫ ((pointIdeal p).subschemeι ≫ x) = f ≫ x := by
    simp only [← Category.assoc]
    exact congrArg (· ≫ x) f.toImage_imageι
  let scalar := Specs.SchemeFoundations.FiniteTypeClosedPoints.residueScalarMap x p
  have : IsIso scalar := (ConcreteCategory.isIso_iff_bijective scalar).mpr hb
  have hfx : f ≫ x = Spec.map scalar := by
    dsimp only [f, scalar, Specs.SchemeFoundations.FiniteTypeClosedPoints.residueScalarMap]
    rw [Spec.map_comp]
    have hbase : Spec.map (Scheme.Spec.residueFieldIsoOfField (x p)).inv =
        (Spec (.of k)).fromSpecResidueField (x p) := by
      rw [Scheme.Spec.residueFieldIsoOfField_eq, Iso.trans_inv, Spec.map_comp]
      rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
      congr 2
    rw [hbase, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have : IsIso (f.toImage ≫ ((pointIdeal p).subschemeι ≫ x)) := by
    rw [hdecomp, hfx]
    infer_instance
  have : IsIso ((pointIdeal p).subschemeι ≫ x) :=
    IsIso.of_isIso_comp_left f.toImage ((pointIdeal p).subschemeι ≫ x)
  infer_instance

open Specs.SchemeFoundations.SmoothDimensionStrata (ConstantCodimension)
open SchemeFoundations.Specs.IntegralSchemeDimension (residueFieldAlgebra)
open private pointIdeal_support from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

private theorem noetherian_of_properOverField {k : Type u} [Field k]
    {X : Scheme.{u}} (x : X ⟶ Spec (.of k)) [IsProper x] : IsNoetherian X := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace x
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian x }

private theorem closedPoint_height {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsIntegral X] (x : X ⟶ Spec (.of k))
    [LocallyOfFiniteType x] [QuasiCompact x] (hX : topologicalKrullDim X = 2)
    (p : X) (hp : IsClosed ({p} : Set X)) :
    @Order.coheight X (specializationOrder X).toPreorder p = (2 : ℕ∞) := by
  let := residueFieldAlgebra x p
  have hb := (SchemeFoundations.FiniteTypeClosedPoints.closed_iff_residue_scalar_bijective
      k X x inferInstance p).mp hp
  have hAlgMap : Function.Surjective (algebraMap k (X.residueField p)) := by
    simpa only [RingHom.algebraMap_toAlgebra,
      Specs.SchemeFoundations.FiniteTypeClosedPoints.residueScalarMap,
      Scheme.Hom.residueFieldIsoOfField_inv_residueFieldMap] using hb.surjective
  have : Algebra.IsAlgebraic k (X.residueField p) := ⟨fun r => by
    obtain ⟨a, rfl⟩ := hAlgMap r
    exact isAlgebraic_algebraMap a⟩
  obtain ⟨d, h, r, hd, hh, hr, hs⟩ :=
    SchemeFoundations.IntegralSchemeDimension.stalk_dimension k X x p
  have htr : Algebra.trdeg k (X.residueField p) = 0 := trdeg_eq_zero
  have hd' : d = 2 := by exact_mod_cast (hd.symm.trans hX)
  have hr' : r = 0 := by exact_mod_cast (hr.symm.trans htr)
  have hh' : h = 2 := by omega
  have hdimp : ringKrullDim (X.presheaf.stalk p) = 2 := by simpa [hh'] using hh
  rw [ringKrullDim_stalk_eq_coheight] at hdimp
  exact WithBot.coe_eq_coe.mp hdimp

/-- Smoothness of the actual closed-point blowup follows from the smooth-center
theorem after identifying the closed center and checking its codimension. -/
private theorem smoothPointBlowup
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (x : X ⟶ Spec (.of k)) [Smooth x] [IsProper x]
    (hX : topologicalKrullDim X = 2) (p : X) (hp : IsClosed ({p} : Set X)) :
    Smooth ((pointBlowup p).hom ≫ x) := by
  let I := pointIdeal p
  have hb := (SchemeFoundations.FiniteTypeClosedPoints.closed_iff_residue_scalar_bijective
      k X x inferInstance p).mp hp
  have : Smooth (I.subschemeι ≫ x) := smoothPointCenter x p hp hb
  have hc : ConstantCodimension I.subschemeι 2 := by
    intro _ z _
    have hz : I.subschemeι z = p := by
      have hm : I.subschemeι z ∈ Set.range I.subschemeι := Set.mem_range_self z
      rw [I.range_subschemeι, pointIdeal_support hp] at hm
      exact Set.mem_singleton_iff.mp hm
    rw [hz]
    exact closedPoint_height x hX p hp
  exact (BlowupAlongSmoothCenter.smoothBlowup x I 2 (by decide) hc).1

private theorem smoothRegularSurface {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (x : X ⟶ Spec (.of k)) [Smooth x]
    (hX : topologicalKrullDim X = 2) : regularSurface X :=
  ⟨hX, regularStalks_of_smooth x⟩

open SchemeFoundations.ProjectiveSurfaceComponents (projectiveComponents coproductSurface)
open SchemeFoundations.SmoothSurfaceComponents (pointBlowupComponents)

private theorem pureSurfaceOfPartition {ι : Type u} {X : Scheme.{u}}
    (U : ι → X.Opens) (hU : IntegralPartition U)
    (hd : ∀ i, topologicalKrullDim (U i).toScheme = 2) : IsPureSurface X := by
  intro C
  obtain ⟨z, hz⟩ := C.2.1.1
  have hcov : z ∈ ⨆ i, U i := by rw [hU.cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hcov
  have hsub : C.1 ⊆ (U i : Set X) := by
    by_contra hn
    obtain ⟨w, hw, hwu⟩ := Set.not_subset.mp hn
    obtain ⟨_, _, hmem, hnot⟩ := C.2.1.2 _ _ (U i).2 (hU.closed i).isOpen_compl
      ⟨z, hz, hi⟩ ⟨w, hw, hwu⟩
    exact hnot hmem
  have : IsIntegral (U i).toScheme := hU.integral i
  have hirr : IsIrreducible (U i : Set X) := isIrreducible_iff_irreducibleSpace.mpr
    (inferInstanceAs (IrreducibleSpace (U i).toScheme))
  have he := subset_antisymm hsub (C.2.2 hirr hsub)
  exact (congrArg (fun S : Set X => topologicalKrullDim S) he).trans (hd i)

/-- Local generators from the projective embedding give a global Rees embedding
of the point blowup. Compose the two projective presentations over the field. -/
private theorem pointBlowupProjective {k : Type u} [Field k] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of k)) (hx : ClassicallyProjective x) (p : X) :
    ClassicallyProjective ((pointBlowup p).hom ≫ x) := by
  have : IsProper x := isProper_of_classicallyProjective x hx
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian x
  have hx' := hx
  obtain ⟨N, i, hi, _⟩ := hx'
  have : IsClosedImmersion i := hi
  obtain ⟨n, F, s, hF, hdown, hs, hscale⟩ :=
    ProjectiveIdealGenerators.exists_localGenerators (CommRingCat.of k) N i (pointIdeal p)
  obtain ⟨j, hj, hproj⟩ := ReesProjectiveEmbedding.projective_of_localGenerators
    X (pointIdeal p) n F hF (fun h => hdown h) s hs (fun h => hscale h)
  exact ProjectiveMorphismCalculus.classicallyProjective_comp (pointBlowup p).hom x
    ⟨n, j, hj, hproj⟩ hx

private theorem geometryOfResolvingTower {k : Type u} [Field k] [IsAlgClosed k]
    {X W : Scheme.{u}} [IsIntegral X] [IsNoetherian X] (x : X ⟶ Spec (.of k))
    [Smooth x] (hx : ClassicallyProjective x) (hX : regularSurface X)
    {S : Set X} {p : W ⟶ X} {n : ℕ} (hp : PointBlowupSequence X S W p n) :
    Smooth (p ≫ x) ∧ ClassicallyProjective (p ≫ x) := by
  induction hp with
  | nil => simpa using And.intro (inferInstance : Smooth x) hx
  | @snoc Z r n prev z hz _ _ _ _ _ ih =>
      obtain ⟨hs, hproj⟩ := ih
      have hprops := towerProperties hX prev
      have : IsIntegral Z := hprops.integral
      have : IsProper (r ≫ x) := isProper_of_classicallyProjective (r ≫ x) hproj
      refine ⟨?_, ?_⟩
      · simpa only [Category.assoc] using
          (smoothPointBlowup (r ≫ x) hprops.regular.1 z hz)
      · simpa only [Category.assoc] using
          (pointBlowupProjective (r ≫ x) hproj z)

/-- A specified birational identification of smooth projective surfaces admits
one smooth projective model obtained by closed-point blowups of each surface. -/
theorem commonModel : CommonModelStatement.{u} := by
  intro k _ _ X Y x y hsx hsy hpx hpy hX hY α hα
  obtain ⟨hfinite, U, hUeq, hU, hUx, _⟩ := projectiveComponents x hpx hX
  obtain ⟨_, V, hVeq, hV, hVy, _⟩ := projectiveComponents y hpy hY
  let e := matchComponents α
    (fun C => hUeq C ▸ (U C).2) (fun C => hVeq C ▸ (V C).2)
  let V₀ (i : irreducibleComponents X) := V (e i)
  have hV₀ : IntegralPartition V₀ :=
    ⟨e.iSup_comp.trans hV.cover, fun i j hij => hV.disjoint (e.injective.ne hij),
      fun i => hV.closed (e i), fun i => hV.integral (e i), fun i => hV.infinite (e i)⟩
  have hUV (i : irreducibleComponents X) :
      α.source.ι ⁻¹ᵁ U i = α.iso.hom ⁻¹ᵁ α.target.ι ⁻¹ᵁ V₀ i := by
    apply Opens.ext
    simp only [Scheme.Hom.coe_preimage, V₀, hUeq, hVeq]
    exact (matchComponents_preimage α _ _ i).symm
  let β (i : irreducibleComponents X) := componentPartialIso α (U i) (V₀ i) (hUV i)
  have models (i : irreducibleComponents X) :
      ∃ (W : Scheme.{u}) (p : W ⟶ (U i).toScheme) (q : W ⟶ (V₀ i).toScheme),
        IsIntegral W ∧ topologicalKrullDim W = 2 ∧
        Smooth (p ≫ (U i).ι ≫ x) ∧ ClassicallyProjective (p ≫ (U i).ι ≫ x) ∧
        q ≫ (V₀ i).ι ≫ y = p ≫ (U i).ι ≫ x ∧
        IsPointBlowupComposite p ∧ IsPointBlowupComposite q ∧ InducesPartialIso p q (β i) := by
    let x' := (U i).ι ≫ x
    let y' := (V₀ i).ι ≫ y
    obtain ⟨hsx', hpx'⟩ : Smooth x' ∧ ClassicallyProjective x' := hUx i
    obtain ⟨hsy', hpy'⟩ : Smooth y' ∧ ClassicallyProjective y' := hVy (e i)
    have : IsIntegral (U i).toScheme := hU.integral i
    have : IsIntegral (V₀ i).toScheme := hV₀.integral i
    have : IsProper x' := isProper_of_classicallyProjective x' hpx'
    have : IsProper y' := isProper_of_classicallyProjective y' hpy'
    have : IsNoetherian (U i).toScheme := noetherian_of_properOverField x'
    have : IsNoetherian (V₀ i).toScheme := noetherian_of_properOverField y'
    have hdx : topologicalKrullDim (U i).toScheme = 2 := by
      change topologicalKrullDim ↥((U i : X.Opens) : Set X) = _
      rw [hUeq]
      exact hX i
    have hdy : topologicalKrullDim (V₀ i).toScheme = 2 := by
      change topologicalKrullDim ↥((V (e i) : Y.Opens) : Set Y) = _
      rw [hVeq]
      exact hY (e i)
    have hrx := smoothRegularSurface x' hdx
    have hry := smoothRegularSurface y' hdy
    have hb : (β i).IsOver x' y' := componentPartialIso_isOver hα _ _ (hUV i)
    obtain ⟨W, p, q, n, hp, hqy, hq, hc⟩ :=
      resolveAndFactor x' y' hpx' hpy' hrx hry (β i) hb
    have hprops := towerProperties hrx hp
    obtain ⟨hs, hj⟩ := geometryOfResolvingTower x' hpx' hrx hp
    exact ⟨W, p, q, hprops.integral, hprops.regular.1, hs, hj, hqy,
      isPointBlowupComposite_of_sequence hp (Iso.refl _) (Category.id_comp _), hq, hc⟩
  choose W p q hint hd hs hj hqy hp hq hc using models
  let f (i : irreducibleComponents X) := p i ≫ (U i).ι ≫ x
  let w := Sigma.desc f
  let P := Sigma.desc (fun i => p i ≫ (U i).ι)
  let Q := Sigma.desc (fun i => q i ≫ (V₀ i).ι)
  obtain ⟨hsw, hjw, hW, _, hwi⟩ := coproductSurface f hs hj hint hd
  have hdW (i : irreducibleComponents X) :
      topologicalKrullDim ((Sigma.ι W i).opensRange.toScheme) = 2 := by
    obtain ⟨e, _, _⟩ := hwi i
    exact (e.schemeIsoToHomeo.isHomeomorph.topologicalKrullDim_eq _).symm.trans (hd i)
  refine ⟨∐ W, w, P, Q, hsw, hjw, pureSurfaceOfPartition _ hW hdW, ?_, ?_, ?_, ?_, ?_⟩
  · apply Sigma.hom_ext
    intro i
    simp only [P, w, f, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.assoc]
  · apply Sigma.hom_ext
    intro i
    simp only [Q, w, f, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.assoc, hqy]
  · exact assemblePointBlowupComposites pointBlowupComponents U hU p hp
  · exact assemblePointBlowupComposites pointBlowupComponents V₀ hV₀ q hq
  · exact inducesPartialIso_of_components α U V₀ hUV hU.cover hU.disjoint p q hc

end

end SchemeFoundations.CommonProjectiveSurfaceModel
