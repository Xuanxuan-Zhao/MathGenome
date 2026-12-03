import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.GroupClassifyingSpace
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EdgePresentation
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Covers
import Mathlib.Topology.Covering.Quotient
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set Topology Convexity P202Specs.Topology
open scoped Simplicial Topology unitInterval

universe u v w

namespace KTheoryFoundations.Topology

abbrev BG := @GroupClassifyingSpec.BG
abbrev bgPoint := @GroupClassifyingSpec.bgPoint
abbrev Translation := @GroupClassifyingSpec.Translation
abbrev TranslationSpace := @GroupClassifyingSpec.TranslationSpace
abbrev translationProjection := @GroupClassifyingSpec.translationProjection
abbrev translationPoint := @GroupClassifyingSpec.translationPoint
abbrev translationMap := @GroupClassifyingSpec.translationMap
abbrev EG := @GroupClassifyingSpec.EG
abbrev QuotientModel := @GroupClassifyingSpec.QuotientModel
abbrev quotientFunctor := @GroupClassifyingSpec.quotientFunctor
abbrev toQuotientModel := @GroupClassifyingSpec.toQuotientModel
abbrev subgroupInclusion := @GroupClassifyingSpec.subgroupInclusion
abbrev rightTranslation := @GroupClassifyingSpec.rightTranslation
abbrev subgroupConjugation := @GroupClassifyingSpec.subgroupConjugation
abbrev sourcePiOne := @GroupClassifyingSpec.sourcePiOne

open GroupClassifyingSpec (GroupCategory groupObject EdgeFormula groupFunctor)
open EdgePresentationSpec (nerveEndpoints nerveRelators)
open P202.Cellular (EdgeEndpoints)

private theorem emptySpanningTree (D : Type u) [Category.{v} D] [Unique D] :
    (nerveEndpoints D).IsSpanningTree ∅ := by
  have hs : (nerveEndpoints D).support ∅ = ⊥ := by
    ext a b
    simp [EdgeEndpoints.support]
  constructor
  · exact ⟨by simp, by simp, hs ▸ SimpleGraph.isAcyclic_bot⟩
  · exact { preconnected := fun a b => (Subsingleton.elim a b) ▸ SimpleGraph.Reachable.rfl }

private abbrev GroupArrow (G : Type u) [Group G] := Σ a b : GroupCategory G, a ⟶ b

private def groupGenerator {G : Type u} [Group G] (g : G) : GroupArrow G :=
  ⟨groupObject G, groupObject G, g⟩

private def groupPresentation (G : Type u) [Group G] :
    PresentedGroup (nerveRelators (GroupCategory G) ∅) ≃* G := by
  let rels := nerveRelators (GroupCategory G) ∅
  let label : GroupArrow G → G := fun a => a.2.2
  let gen : G →* PresentedGroup rels := {
    toFun g := PresentedGroup.of (groupGenerator g)
    map_one' := PresentedGroup.one_of_mem (show FreeGroup.of (groupGenerator (1 : G)) ∈ rels from
      Or.inl (Or.inr ⟨groupObject G, rfl⟩))
    map_mul' g h := (PresentedGroup.mk_eq_mk_of_mul_inv_mem
      (show FreeGroup.of (groupGenerator g) * FreeGroup.of (groupGenerator h) *
          (FreeGroup.of (groupGenerator (g * h)))⁻¹ ∈ rels from
        Or.inr ⟨groupObject G, groupObject G, groupObject G, h, g, rfl⟩)).symm.trans
          (map_mul (PresentedGroup.mk rels) _ _) }
  have hrels : ∀ r ∈ rels, FreeGroup.lift label r = 1 := by
    intro r hr
    rcases hr with (⟨a, ha, _⟩ | ⟨a, rfl⟩) | ⟨a, b, c, f, g, rfl⟩
    · exact ha.elim
    · rw [FreeGroup.lift_apply_of]
      rfl
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      change (g : G) * (f : G) * ((g : G) * (f : G))⁻¹ = 1
      exact mul_inv_cancel _
  let φ := PresentedGroup.toGroup hrels
  have hleft : gen.comp φ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    rintro ⟨a, b, f⟩
    have ha : a = groupObject G := Subsingleton.elim _ _
    have hb : b = groupObject G := Subsingleton.elim _ _
    subst a
    subst b
    change gen (φ (PresentedGroup.of (groupGenerator f))) = PresentedGroup.of (groupGenerator f)
    rw [PresentedGroup.toGroup.of]
    rfl
  refine { toFun := φ, invFun := gen, map_mul' := φ.map_mul, left_inv := ?_, right_inv := ?_ }
  · exact DFunLike.congr_fun hleft
  · intro g
    exact PresentedGroup.toGroup.of hrels

theorem groupFundamentalGroup : GroupClassifyingSpec.groupFundamentalGroup.{u} := by
  intro G _
  let r := groupObject G
  obtain ⟨p, e, hp, he⟩ := nerveEdgePresentation (GroupCategory G) r ∅
    (emptySpanningTree (GroupCategory G))
  have hp0 : p r = Path.refl (classifyingVertex r) := by
    ext t
    have ht := hp r t
    simp only [iUnion_of_empty, union_empty] at ht
    obtain ⟨d, hd⟩ := ht
    rw [Subsingleton.elim d r] at hd
    exact hd.symm
  refine ⟨(groupPresentation G).symm.trans e, fun g => ?_⟩
  obtain ⟨q, hq, hf⟩ := he r r g
  refine ⟨q, hq, ?_⟩
  change e (PresentedGroup.of (groupGenerator g)) = _
  refine hf.trans ?_
  have h : Path.Homotopic (((p r).trans q).trans (p r).symm) q := by
    rw [hp0, Path.refl_symm]
    exact ((Path.Homotopic.refl_trans q).hcomp (Path.Homotopic.refl _)).trans
      (Path.Homotopic.trans_refl q)
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h)

private def translationInitial (G : Type u) [Group G] :
    IsInitial (⟨1⟩ : Translation (MonoidHom.id G)) :=
  @IsInitial.ofUnique _ _ _ (fun a => {
    default := ⟨a.value, mul_one _⟩
    uniq f := Subtype.ext (by simpa using f.property) })

theorem translationContractible (G : Type u) [Group G] : ContractibleSpace (EG G) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨translationPoint (MonoidHom.id G), classifyingInitialContraction (translationInitial G)⟩

private theorem classifyingMap_vertex {A B : Type u} [Category.{u} A] [Category.{u} B]
    (F : A ⥤ B) (a : A) :
    classifyingSpace.map F.toCatHom (classifyingVertex a) = classifyingVertex (F.obj a) := by
  apply (vertexNaturality (nerveMap F) _).trans
  congr 1
  exact nerveMap_app_mk₀ F a

private theorem translationMap_point {G Q : Type u} [Group G] [Group Q] (ρ : G →* Q) :
    translationMap ρ (translationPoint ρ) = bgPoint G :=
  classifyingMap_vertex (translationProjection ρ) ⟨1⟩


private theorem group_transport_label {G : Type u} [Group G]
    {a b c d : GroupCategory G} (h : a = c) (k : d = b) (f : c ⟶ d) :
    ((eqToHom h ≫ f ≫ eqToHom k : a ⟶ b) : G) = (f : G) := by
  subst c
  subst d
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem translation_transport_label {G Q : Type u} [Group G] [Group Q] {ρ : G →* Q}
    {a b c d : Translation ρ} (h : a = c) (k : d = b) (f : c ⟶ d) :
    (eqToHom h ≫ f ≫ eqToHom k).val = f.val := by
  subst c
  subst d
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

section TranslationSimplices

variable {G Q : Type u} [Group G] [Group Q]
variable (ρ : G →* Q)

private def labelSimplex {n : ℕ} (x : ComposableArrows (Translation ρ) n) :
    ComposableArrows (GroupCategory G) n :=
  x ⋙ translationProjection ρ

/-- A simplex of the base and a point over any of its vertices determine a lift. -/
private def liftSimplex {n : ℕ} (x : ComposableArrows (GroupCategory G) n)
    (i : Fin (n + 1)) (a : Q) : ComposableArrows (Translation ρ) n where
  obj j := ⟨ρ (x.map (homOfLE (Fin.zero_le j))) *
    (ρ (x.map (homOfLE (Fin.zero_le i))))⁻¹ * a⟩
  map {j k} f := ⟨x.map f, by
    have h : x.map (homOfLE (Fin.zero_le j)) ≫ x.map f =
      x.map (homOfLE (Fin.zero_le k)) := by rw [← x.map_comp]; rfl
    change (x.map f : G) * (x.map (homOfLE (Fin.zero_le j)) : G) = _ at h
    change ρ (x.map f) * (ρ (x.map (homOfLE (Fin.zero_le j))) *
      (ρ (x.map (homOfLE (Fin.zero_le i))))⁻¹ * a) =
      ρ (x.map (homOfLE (Fin.zero_le k))) * _ * a
    rw [← mul_assoc, ← mul_assoc, ← map_mul, h]⟩
  map_id j := Subtype.ext (x.map_id j)
  map_comp f g := Subtype.ext (x.map_comp f g)

private theorem liftSimplex_obj {n : ℕ} (x : ComposableArrows (GroupCategory G) n)
    (i : Fin (n + 1)) (a : Q) : ((liftSimplex ρ x i a).obj i).value = a := by
  change ρ (x.map (homOfLE (Fin.zero_le i))) * (ρ (x.map (homOfLE (Fin.zero_le i))))⁻¹ * a = a
  rw [mul_inv_cancel, one_mul]

private theorem label_liftSimplex {n : ℕ} (x : ComposableArrows (GroupCategory G) n)
    (i : Fin (n + 1)) (a : Q) : labelSimplex ρ (liftSimplex ρ x i a) = x := by
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) ?_
  intro j k f
  exact (group_transport_label _ _ (x.map f)).symm

private theorem liftSimplex_label {n : ℕ} (x : ComposableArrows (Translation ρ) n)
    (i : Fin (n + 1)) : liftSimplex ρ (labelSimplex ρ x) i (x.obj i).value = x := by
  refine CategoryTheory.Functor.ext (fun j => GroupClassifyingSpec.Translation.ext ?_) ?_
  · let g := (x.map (homOfLE (Fin.zero_le j))).val
    let h := (x.map (homOfLE (Fin.zero_le i))).val
    change ρ g * (ρ h)⁻¹ * (x.obj i).value = (x.obj j).value
    calc
      _ = ρ g * (ρ h)⁻¹ * (ρ h * (x.obj 0).value) :=
        congrArg (fun a => ρ g * (ρ h)⁻¹ * a) (x.map (homOfLE (Fin.zero_le i))).property.symm
      _ = ρ g * (x.obj 0).value := by rw [mul_assoc, inv_mul_cancel_left]
      _ = _ := (x.map (homOfLE (Fin.zero_le j))).property
  · intro j k f
    apply Subtype.ext
    exact (translation_transport_label _ _ (x.map f)).symm

private theorem translationSimplex_ext {n : ℕ} {x y : ComposableArrows (Translation ρ) n}
    (i : Fin (n + 1)) (h : labelSimplex ρ x = labelSimplex ρ y)
    (hi : (x.obj i).value = (y.obj i).value) : x = y := by
  rw [← liftSimplex_label ρ x i, ← liftSimplex_label ρ y i, h, hi]

private theorem labelSimplex_nonDegenerate {n : ℕ}
    {x : (nerve (Translation ρ)) _⦋n⦌} (hx : x ∈ (nerve (Translation ρ)).nonDegenerate n) :
    labelSimplex ρ x ∈ (nerve (GroupCategory G)).nonDegenerate n := by
  let B := nerve (GroupCategory G)
  unfold SSet.nonDegenerate at hx ⊢
  intro h
  obtain ⟨k, hk, b, y, hy⟩ := h
  let z := liftSimplex ρ y (b.toOrderHom 0) (x.obj 0).value
  have hxz : (nerve (Translation ρ)).map b.op z = x := by
    apply translationSimplex_ext ρ 0
    · change B.map b.op (labelSimplex ρ z) = _
      exact (congrArg (fun a => B.map b.op a) (label_liftSimplex ρ y _ _)).trans hy
    · exact liftSimplex_obj ρ y (b.toOrderHom 0) (x.obj 0).value
  exact hx ⟨k, hk, b, z, hxz⟩

end TranslationSimplices


open private Barycentric InteriorRepresentative InteriorRepresentative.mk
  InteriorRepresentative.dim InteriorRepresentative.simplex InteriorRepresentative.point
  InteriorRepresentative.positive InteriorRepresentative.mk.inj
  interiorRealizationEquiv realizationChart realizationChart_naturality
  realizationChart_continuous_iff realizationChart_isClosed_iff from
  MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private def mapInterior {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : ∀ n (x : X.nonDegenerate n), f.app _ x.val ∈ Y.nonDegenerate n)
    (x : InteriorRepresentative X) : InteriorRepresentative Y :=
  InteriorRepresentative.mk (InteriorRepresentative.dim x)
    ⟨f.app _ (InteriorRepresentative.simplex x).val, hf _ (InteriorRepresentative.simplex x)⟩
    (InteriorRepresentative.point x) (InteriorRepresentative.positive x)

private theorem mapInterior_realization {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : ∀ n (x : X.nonDegenerate n), f.app _ x.val ∈ Y.nonDegenerate n)
    (x : InteriorRepresentative X) :
    realization.map f (interiorRealizationEquiv X x) =
      interiorRealizationEquiv Y (mapInterior f hf x) :=
  realizationChart_naturality f (InteriorRepresentative.simplex x).val (InteriorRepresentative.point x)

private theorem mapInterior_injective_on_chart {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : ∀ n (x : X.nonDegenerate n), f.app _ x.val ∈ Y.nonDegenerate n)
    (x y : InteriorRepresentative X)
    (h : realization.map f (interiorRealizationEquiv X x) =
      realization.map f (interiorRealizationEquiv X y)) :
    ∃ _e : (InteriorRepresentative.dim x) = (InteriorRepresentative.dim y), HEq (f.app _ (InteriorRepresentative.simplex x).val) (f.app _ (InteriorRepresentative.simplex y).val) ∧
      HEq (InteriorRepresentative.point x) (InteriorRepresentative.point y) := by
  have h' := (interiorRealizationEquiv Y).injective
    ((mapInterior_realization f hf x).symm.trans (h.trans (mapInterior_realization f hf y)))
  obtain ⟨n, a, s, hs⟩ := x
  obtain ⟨m, b, t, ht⟩ := y
  obtain rfl : n = m := congrArg InteriorRepresentative.dim h'
  refine ⟨rfl, ?_, ?_⟩
  · exact heq_of_eq (congrArg (fun z : Y.nonDegenerate n => z.val) (eq_of_heq
      (InteriorRepresentative.mk.inj h').2.1))
  · exact (InteriorRepresentative.mk.inj h').2.2

private theorem realizationQuotientMap {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : ∀ n, Function.Surjective (f.app n)) :
    IsQuotientMap (realization.map f) := by
  have hs : Function.Surjective (realization.map f) := by
    intro z
    obtain ⟨n, y, ⟨t⟩, rfl⟩ := exists_simplexMap_eq Y z
    obtain ⟨x, rfl⟩ := hf (op n) y
    exact ⟨realizationChart x t, realizationChart_naturality f x t⟩
  refine ⟨⟨?_⟩, hs⟩
  apply TopologicalSpace.ext
  funext s
  apply propext
  change IsOpen s ↔ IsOpen ((realization.map f) ⁻¹' s)
  refine ⟨fun h => h.preimage (realization.map f).hom.continuous, fun h => ?_⟩
  rw [← isClosed_compl_iff, realizationChart_isClosed_iff]
  intro n y
  obtain ⟨x, rfl⟩ := hf (op n) y
  have hc := (isClosed_compl_iff.mpr h).preimage (realizationChart x).continuous
  convert hc using 1
  ext t
  simp only [Set.mem_preimage, Set.mem_compl_iff]
  rw [realizationChart_naturality]

section TranslationQuotients

variable {G Q : Type u} [Group G] [Group Q] (ρ : G →* Q)

private theorem translationProjection_surjective (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((nerveMap (translationProjection ρ)).app n) := by
  intro x
  exact ⟨liftSimplex ρ x 0 1, label_liftSimplex ρ x 0 1⟩

private theorem quotientFunctor_surjective {N : Subgroup G} [N.Normal]
    (n : SimplexCategoryᵒᵖ) : Function.Surjective ((nerveMap (quotientFunctor N)).app n) := by
  intro x
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective N (x.obj 0).value
  let z := liftSimplex (MonoidHom.id G) (labelSimplex (QuotientGroup.mk' N) x) 0 g
  refine ⟨z, translationSimplex_ext (QuotientGroup.mk' N) 0 ?_ ?_⟩
  · change labelSimplex (MonoidHom.id G) z = labelSimplex (QuotientGroup.mk' N) x
    exact label_liftSimplex _ _ _ _
  · change QuotientGroup.mk' N (z.obj 0).value = (x.obj 0).value
    rw [liftSimplex_obj, hg]

private theorem rightTranslation_comp (a b : Q) :
    rightTranslation ρ a ⋙ rightTranslation ρ b = rightTranslation ρ (b * a) := by
  refine CategoryTheory.Functor.ext (fun q => GroupClassifyingSpec.Translation.ext ?_) ?_
  · exact (mul_assoc q.value a⁻¹ b⁻¹).trans
      (congrArg (q.value * ·) (mul_inv_rev b a).symm)
  · intro x y f
    apply Subtype.ext
    exact (translation_transport_label _ _ ((rightTranslation ρ (b * a)).map f)).symm

private theorem rightTranslation_one : rightTranslation ρ 1 = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun q => GroupClassifyingSpec.Translation.ext ?_) ?_
  · change q.value * (1 : Q)⁻¹ = q.value
    simp
  · intro x y f
    apply Subtype.ext
    exact (translation_transport_label _ _ f).symm

private theorem rightTranslation_over_projection (g : Q) :
    rightTranslation ρ g ⋙ translationProjection ρ = translationProjection ρ := rfl

private def translationDeck (q : Q) : deck (translationMap ρ) :=
  let F := classifyingSpace.map (rightTranslation ρ q).toCatHom
  let H := classifyingSpace.map (rightTranslation ρ q⁻¹).toCatHom
  ⟨{
    toFun := F
    invFun := H
    continuous_toFun := F.hom.continuous
    continuous_invFun := H.hom.continuous
    left_inv := fun x => by
      change H (F x) = x
      rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
      have h := rightTranslation_comp ρ q q⁻¹
      rw [inv_mul_cancel, rightTranslation_one] at h
      have he : (rightTranslation ρ q).toCatHom ≫ (rightTranslation ρ q⁻¹).toCatHom = 𝟙 _ :=
        congrArg Functor.toCatHom h
      rw [he, CategoryTheory.Functor.map_id]
      rfl
    right_inv := fun x => by
      change F (H x) = x
      rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
      have h := rightTranslation_comp ρ q⁻¹ q
      rw [mul_inv_cancel, rightTranslation_one] at h
      have he : (rightTranslation ρ q⁻¹).toCatHom ≫ (rightTranslation ρ q).toCatHom = 𝟙 _ :=
        congrArg Functor.toCatHom h
      rw [he, CategoryTheory.Functor.map_id]
      rfl }, by
    funext x
    change (classifyingSpace.map (translationProjection ρ).toCatHom) (F x) = _
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
    rfl⟩

end TranslationQuotients


private theorem map_degenerate {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ}
    {x : X _⦋n⦌} (hx : x ∈ X.degenerate n) :
    f.app _ x ∈ Y.degenerate n := by
  obtain ⟨m, hm, a, y, rfl⟩ := hx
  exact ⟨m, hm, a, f.app _ y, (NatTrans.naturality_apply f a.op y).symm⟩

private theorem changeInterior_nonDegenerate {G Q R : Type u}
    [Group G] [Group Q] [Group R] {ρ : G →* Q} {τ : G →* R}
    (F : Translation ρ ⥤ Translation τ) (hF : F ⋙ translationProjection τ = translationProjection ρ)
    (n : ℕ) (x : (nerve (Translation ρ)).nonDegenerate n) :
    (nerveMap F).app _ x.val ∈ (nerve (Translation τ)).nonDegenerate n := by
  intro h
  have hd := map_degenerate (nerveMap (translationProjection τ)) h
  have he : labelSimplex τ ((nerveMap F).app (op ⦋n⦌) x.val) = labelSimplex ρ x.val := by
    exact congrArg (fun H => (show ComposableArrows (Translation ρ) n from x.val) ⋙ H) hF
  exact labelSimplex_nonDegenerate ρ x.property (he ▸ hd)

private theorem quotientFunctor_over_projection {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] :
    quotientFunctor N ⋙ translationProjection (QuotientGroup.mk' N) =
      translationProjection (MonoidHom.id G) := rfl

theorem translationQuotient : GroupClassifyingSpec.translationQuotient.{u} := by
  intro G _ N _
  let E := nerve (Translation (MonoidHom.id G))
  let F := nerveMap (quotientFunctor N)
  have hF : ∀ n (x : E.nonDegenerate n),
      F.app _ x.val ∈ (nerve (Translation (QuotientGroup.mk' N))).nonDegenerate n :=
    changeInterior_nonDegenerate _ (quotientFunctor_over_projection N)
  refine ⟨realizationQuotientMap F quotientFunctor_surjective, ?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨⟨n, a, s, hs⟩, rfl⟩ := (interiorRealizationEquiv E).surjective x
    obtain ⟨⟨m, b, t, ht⟩, rfl⟩ := (interiorRealizationEquiv E).surjective y
    obtain ⟨e, h₁, h₂⟩ := mapInterior_injective_on_chart F hF _ _ h
    change n = m at e
    subst m
    obtain rfl : s = t := eq_of_heq h₂
    have he : a.val ⋙ quotientFunctor N = b.val ⋙ quotientFunctor N := eq_of_heq h₁
    have hab : QuotientGroup.mk' N (a.val.obj 0).value =
        QuotientGroup.mk' N (b.val.obj 0).value :=
      congrArg (fun z : ComposableArrows (Translation (QuotientGroup.mk' N)) n =>
        (z.obj 0).value) he
    let g := (b.val.obj 0).value⁻¹ * (a.val.obj 0).value
    have hg : g ∈ N := (QuotientGroup.eq_one_iff g).mp (by
      change QuotientGroup.mk' N ((b.val.obj 0).value⁻¹ * (a.val.obj 0).value) = 1
      rw [map_mul, map_inv, hab, inv_mul_cancel])
    refine ⟨⟨g, hg⟩, ?_⟩
    change realization.map (nerveMap (rightTranslation (MonoidHom.id G) g))
      (realizationChart a.val s) = realizationChart b.val s
    rw [realizationChart_naturality]
    apply congrArg (fun z => realizationChart z s)
    apply translationSimplex_ext (MonoidHom.id G) 0
    · exact congrArg (fun z => labelSimplex (QuotientGroup.mk' N) z) he
    · change (a.val.obj 0).value * g⁻¹ = (b.val.obj 0).value
      simp [g, mul_inv_rev]
  · rintro ⟨g, rfl⟩
    change (classifyingSpace.map (quotientFunctor N).toCatHom) x =
      (classifyingSpace.map (quotientFunctor N).toCatHom)
        ((classifyingSpace.map (rightTranslation (MonoidHom.id G) g.val).toCatHom) x)
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
    have hg : rightTranslation (MonoidHom.id G) g.val ⋙ quotientFunctor N =
        quotientFunctor N := by
      refine CategoryTheory.Functor.ext (fun z => GroupClassifyingSpec.Translation.ext ?_) ?_
      · change QuotientGroup.mk' N (z.value * g.val⁻¹) = QuotientGroup.mk' N z.value
        have hg' : QuotientGroup.mk' N g.val = 1 :=
          (QuotientGroup.eq_one_iff g.val).mpr g.property
        rw [map_mul, map_inv, hg', inv_one, mul_one]
      · intro a b f
        apply Subtype.ext
        exact (translation_transport_label _ _ ((quotientFunctor N).map f)).symm
    exact congrArg (fun A => classifyingSpace.map A.toCatHom x) hg.symm


section CoveringAction

open Filter
open private realizationLift realizationLift_chart realizationT2 from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

variable {G Q : Type u} [Group G] [Group Q] (ρ : G →* Q)

@[instance_reducible]
private def translationAction : MulAction Q (TranslationSpace ρ) where
  smul q := (translationDeck ρ q).val
  one_smul z := by
    change classifyingSpace.map (rightTranslation ρ 1).toCatHom z = z
    rw [rightTranslation_one]
    change classifyingSpace.map (𝟙 (Cat.of (Translation ρ))) z = z
    rw [CategoryTheory.Functor.map_id]
    rfl
  mul_smul a b z := by
    change classifyingSpace.map (rightTranslation ρ (a * b)).toCatHom z =
      classifyingSpace.map (rightTranslation ρ a).toCatHom
        (classifyingSpace.map (rightTranslation ρ b).toCatHom z)
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, ← rightTranslation_comp ρ b a]
    rfl

attribute [local instance] translationAction

private theorem translationAction_chart (q : Q) {n : SimplexCategory}
    (a : (nerve (Translation ρ)).obj (op n)) (t : Barycentric n) :
    (translationAction ρ).smul q (realizationChart a t) =
      realizationChart (X := nerve (Translation ρ)) (a ⋙ rightTranslation ρ q) t :=
  realizationChart_naturality (nerveMap (rightTranslation ρ q)) a t

private theorem translationAction_free (q : Q) (z : TranslationSpace ρ)
    (h : q • z = z) : q = 1 := by
  let X := nerve (Translation ρ)
  let f := nerveMap (rightTranslation ρ q)
  have hf : ∀ n (a : X.nonDegenerate n), f.app _ a.val ∈ X.nonDegenerate n :=
    changeInterior_nonDegenerate _ (rightTranslation_over_projection ρ q)
  obtain ⟨⟨n, a, s, hs⟩, rfl⟩ := (interiorRealizationEquiv X).surjective z
  have he := (interiorRealizationEquiv X).injective
    ((mapInterior_realization f hf (InteriorRepresentative.mk n a s hs)).symm.trans h)
  have ha : a.val ⋙ rightTranslation ρ q = a.val :=
    congrArg Subtype.val (eq_of_heq (InteriorRepresentative.mk.inj he).2.1)
  have hq : (a.val.obj 0).value * q⁻¹ = (a.val.obj 0).value :=
    congrArg (fun y : ComposableArrows (Translation ρ) n => (y.obj 0).value) ha
  have hq' : q⁻¹ = 1 := mul_left_cancel (hq.trans (mul_one _).symm)
  simpa using hq'

private theorem translationMap_orbit {x y : TranslationSpace ρ} :
    translationMap ρ x = translationMap ρ y ↔ x ∈ MulAction.orbit Q y := by
  constructor
  · intro h
    let X := nerve (Translation ρ)
    let f := nerveMap (translationProjection ρ)
    have hf : ∀ n (a : X.nonDegenerate n), f.app _ a.val ∈
        (nerve (GroupCategory G)).nonDegenerate n :=
      fun _ a => labelSimplex_nonDegenerate ρ a.property
    obtain ⟨⟨n, a, s, hs⟩, rfl⟩ := (interiorRealizationEquiv X).surjective x
    obtain ⟨⟨m, b, t, ht⟩, rfl⟩ := (interiorRealizationEquiv X).surjective y
    obtain ⟨e, h₁, h₂⟩ := mapInterior_injective_on_chart f hf _ _ h
    change n = m at e
    subst m
    obtain rfl : s = t := eq_of_heq h₂
    let q := (a.val.obj 0).value⁻¹ * (b.val.obj 0).value
    refine ⟨q, (translationAction_chart ρ q b.val s).trans ?_⟩
    apply congrArg (fun z => realizationChart z s)
    apply translationSimplex_ext ρ 0
    · exact (eq_of_heq h₁).symm
    · change (b.val.obj 0).value * q⁻¹ = (a.val.obj 0).value
      simp [q, mul_inv_rev]
  · rintro ⟨q, rfl⟩
    exact congrFun (translationDeck ρ q).property y

private def vertexDistribution (z : TranslationSpace ρ) : StdSimplex ℝ Q :=
  realizationLift (nerve (Translation ρ))
    (fun {_} x t => t.map (fun i => (x.obj i).value))
    (by
      intro n m a x t
      change t.map ((fun i => (x.obj i).value) ∘ a.toOrderHom) =
        (t.map a.toOrderHom).map (fun i => (x.obj i).value)
      exact StdSimplex.map_comp t a.toOrderHom (fun i => (x.obj i).value)) z

private theorem vertexDistribution_chart {n : SimplexCategory}
    (a : (nerve (Translation ρ)).obj (op n)) (t : Barycentric n) :
    vertexDistribution ρ (realizationChart a t) = t.map (fun i => (a.obj i).value) :=
  realizationLift_chart _ _ a t

private theorem vertexDistribution_continuous : Continuous (vertexDistribution ρ) := by
  rw [realizationChart_continuous_iff]
  intro n a
  have he : vertexDistribution ρ ∘ realizationChart a =
      StdSimplex.map (R := ℝ) (fun i => (a.obj i).value) :=
    funext (vertexDistribution_chart ρ a)
  rw [he]
  exact StdSimplex.continuous_map ℝ _

private def vertexMass (S : Finset Q) (z : TranslationSpace ρ) : ℝ :=
  ∑ q ∈ S, (vertexDistribution ρ z).weights q

private theorem vertexMass_continuous (S : Finset Q) : Continuous (vertexMass ρ S) :=
  continuous_finsetSum _ (fun i _ => (StdSimplex.continuous_weights_apply ℝ i).comp
    (vertexDistribution_continuous ρ))

private theorem vertexMass_chart [DecidableEq Q] (S : Finset Q) {n : SimplexCategory}
    (a : (nerve (Translation ρ)).obj (op n)) (t : Barycentric n) :
    vertexMass ρ S (realizationChart a t) =
      ∑ i, if (a.obj i).value ∈ S then t.weights i else 0 := by
  unfold vertexMass
  rw [vertexDistribution_chart]
  simp only [StdSimplex.weights_map, Finsupp.mapDomain_fintype, Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (a.obj i).value ∈ S
  · rw [ite_eq_left hi, Finset.sum_eq_single_of_mem _ hi]
    · simp
    · intro q _ hq
      exact Finsupp.single_eq_of_ne hq
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro q hq
    exact Finsupp.single_eq_of_ne (fun h => hi (h ▸ hq))

private theorem action_neighborhood (z : TranslationSpace ρ) :
    ∃ U ∈ 𝓝 z, ∀ g : Q, ((g • ·) '' U ∩ U).Nonempty → g = 1 := by
  classical
  let X := nerve (Translation ρ)
  let : T2Space (TranslationSpace ρ) := realizationT2 X
  let S := (vertexDistribution ρ z).weights.support
  let V : Set (TranslationSpace ρ) := {x | 1 / 2 < vertexMass ρ S x}
  have hzV : V ∈ 𝓝 z := by
    apply IsOpen.mem_nhds (isOpen_lt continuous_const (vertexMass_continuous ρ S))
    change (1 : ℝ) / 2 < ∑ q ∈ S, (vertexDistribution ρ z).weights q
    change (1 : ℝ) / 2 < (vertexDistribution ρ z).weights.sum (fun _ r => r)
    rw [(vertexDistribution ρ z).total]
    norm_num
  let K : Finset Q := (S ×ˢ S).image (fun p => p.2⁻¹ * p.1)
  have hK (g : Q) (h : ((g • ·) '' V ∩ V).Nonempty) : g ∈ K := by
    obtain ⟨_, ⟨y, hy, rfl⟩, hgy⟩ := h
    obtain ⟨n, a, ⟨t⟩, rfl⟩ := exists_simplexMap_eq X y
    change (1 : ℝ) / 2 < vertexMass ρ S (realizationChart a t) at hy
    change (1 : ℝ) / 2 < vertexMass ρ S ((translationAction ρ).smul g (realizationChart a t)) at hgy
    rw [vertexMass_chart] at hy
    rw [translationAction_chart] at hgy
    have hm := vertexMass_chart ρ S (n := n)
      ((show ComposableArrows (Translation ρ) n.len from a) ⋙ rightTranslation ρ g) t
    rw [hm] at hgy
    change (1 : ℝ) / 2 <
      ∑ i, if (a.obj i).value * g⁻¹ ∈ S then t.weights i else 0 at hgy
    by_contra hn
    have hc : ∀ i, ¬ ((a.obj i).value ∈ S ∧ (a.obj i).value * g⁻¹ ∈ S) := by
      intro i hi
      apply hn
      apply Finset.mem_image.mpr
      exact ⟨((a.obj i).value, (a.obj i).value * g⁻¹), Finset.mem_product.mpr hi, by
        simp [mul_inv_rev, mul_assoc]⟩
    have hb : (∑ i, if (a.obj i).value ∈ S then t.weights i else 0) +
        (∑ i, if (a.obj i).value * g⁻¹ ∈ S then t.weights i else 0) ≤ 1 := by
      rw [← Finset.sum_add_distrib, ← t.total, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      apply Finset.sum_le_sum
      intro i _
      by_cases h₁ : (a.obj i).value ∈ S <;>
        by_cases h₂ : (a.obj i).value * g⁻¹ ∈ S
      · exact (hc i ⟨h₁, h₂⟩).elim
      · simp [h₁, h₂]
      · simp [h₁, h₂]
      · simp [h₁, h₂]
    linarith
  have hsep (g : Q) (hg : g ≠ 1) :
      ∃ U ∈ 𝓝 z, ¬ ((g • ·) '' U ∩ U).Nonempty := by
    obtain ⟨A, B, hA, hB, hab⟩ := t2_separation_nhds
      (fun he => hg (translationAction_free ρ g z he))
    let U := B ∩ (g • ·) ⁻¹' A
    have hz : U ∈ 𝓝 z := inter_mem hB
      ((translationDeck ρ g).val.continuous.continuousAt.preimage_mem_nhds hA)
    refine ⟨U, hz, ?_⟩
    rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact Set.disjoint_left.mp hab hx.2 h.1
  let A (g : Q) : Set (TranslationSpace ρ) := if h : g = 1 then univ else (hsep g h).choose
  have hA (g : Q) : A g ∈ 𝓝 z := by
    by_cases he : g = 1
    · simp [A, he]
    · simpa [A, he] using (hsep g he).choose_spec.1
  let U := V ∩ ⋂ g ∈ K, A g
  refine ⟨U, inter_mem hzV ((Filter.biInter_finset_mem K).mpr (fun g _ => hA g)), ?_⟩
  intro g h
  obtain ⟨_, ⟨y, hy, rfl⟩, hgy⟩ := h
  have hgK : g ∈ K := hK g ⟨_, ⟨y, hy.1, rfl⟩, hgy.1⟩
  by_contra hne
  have hyA := Set.mem_iInter.mp (Set.mem_iInter.mp hy.2 g) hgK
  have hgyA := Set.mem_iInter.mp (Set.mem_iInter.mp hgy.2 g) hgK
  exact (hsep g hne).choose_spec.2 ⟨_, ⟨y, by simpa [A, hne] using hyA, rfl⟩,
    by simpa [A, hne] using hgyA⟩

theorem translationCovering : Covering (translationMap ρ) := by
  have hq := realizationQuotientMap (nerveMap (translationProjection ρ))
    (translationProjection_surjective ρ)
  let h : IsQuotientCoveringMap (translationMap ρ) Q := {
    toIsQuotientMap := hq
    continuous_const_smul q := (translationDeck ρ q).val.continuous
    apply_eq_iff_mem_orbit := translationMap_orbit ρ
    disjoint := action_neighborhood ρ }
  exact (P202.Topology.coveringBridge _ _ _).mpr ⟨h.isCoveringMap, h.surjective⟩

end CoveringAction


section Comparisons

open P202.Topology
open private simplyConnected_range_eq_bot pathConnected_pullback from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Covers

private theorem bgPathConnected (G : Type u) [Group G] : PathConnectedSpace (BG G) := by
  let : ContractibleSpace (EG G) := translationContractible G
  exact (translationCovering (MonoidHom.id G)).1.pathConnectedSpace
    (translationMap (MonoidHom.id G)).continuous

private theorem quotientModelPathConnected {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
    PathConnectedSpace (QuotientModel N) := by
  let : ContractibleSpace (EG G) := translationContractible G
  exact (translationQuotient N).1.surjective.pathConnectedSpace (toQuotientModel N).continuous

theorem groupUniversalCover : GroupClassifyingSpec.groupUniversalCover.{u} := by
  intro G _
  let ρ := MonoidHom.id G
  let : ContractibleSpace (EG G) := translationContractible G
  let : PathConnectedSpace (BG G) := bgPathConnected G
  let : P202.Cellular.CWStructure (BG G) := (realizationCW (nerve (GroupCategory G))).choose
  let : LocallyPathConnectedSpace (BG G) := (cwCoveringConditions (BG G)).1
  obtain ⟨hp, hs⟩ := universalCovering (BG G) (bgPoint G)
  let : SimplyConnectedSpace (UniversalCover (bgPoint G)) := hs
  let p : BasedMap (translationPoint ρ) (bgPoint G) := ⟨translationMap ρ, translationMap_point ρ⟩
  let q : BasedMap (universalPoint (bgPoint G)) (bgPoint G) := ⟨⟨universalEndpoint (bgPoint G),
    (P202.Topology.covering_to_library hp).continuous⟩, rfl⟩
  have hq : Covering q.map := hp
  have hcov : Covering p.map := translationCovering ρ
  refine ⟨inferInstance, hcov, ?_⟩
  exact (CoveringClassification.pointedIsomorphismCriterion _ _ _ _ _ _ p q hcov hq).mp
    ((simplyConnected_range_eq_bot p).trans (simplyConnected_range_eq_bot q).symm)

private def realizedArrowPath {D : Type u} [Category.{u} D] {a b : D} (f : a ⟶ b) :
    Path (classifyingVertex a) (classifyingVertex b) where
  toFun t := edgePathMap (nerve.edgeMk f) (ULift.up t)
  continuous_toFun := (edgePathMap (nerve.edgeMk f)).hom.continuous.comp continuous_uliftUp
  source' := (edgeEndpoints (nerve.edgeMk f)).1
  target' := (edgeEndpoints (nerve.edgeMk f)).2

private theorem realizedArrowPath_natural {D E : Type u} [Category.{u} D] [Category.{u} E]
    (F : D ⥤ E) {a b : D} (f : a ⟶ b) (t : I) :
    classifyingSpace.map F.toCatHom (realizedArrowPath f t) = realizedArrowPath (F.map f) t := by
  change realization.map (nerveMap F) (edgePathMap (nerve.edgeMk f) (ULift.up t)) = _
  change realization.map (nerveMap F)
    (realization.map (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f))
      (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t))) =
    realization.map (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (F.map f)))
      (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t))
  let x : (nerve D) _⦋1⦌ := ComposableArrows.mk₁ f
  let y : (nerve E) _⦋1⦌ := ComposableArrows.mk₁ (F.map f)
  have hxy : (nerveMap F).app (op ⦋1⦌) x = y := nerveMap_app_mk₁ F f
  have h : SSet.yonedaEquiv.symm x ≫ nerveMap F = SSet.yonedaEquiv.symm y :=
    (SSet.yonedaEquiv_symm_comp x _).trans (congrArg SSet.yonedaEquiv.symm hxy)
  rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
  exact congrArg (fun k => realization.map k (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t))) h

private theorem translation_monodromy {G Q : Type u} [Group G] [Group Q] (ρ : G →* Q)
    (κ : G ≃* FundamentalGroup (BG G) (bgPoint G)) (hκ : EdgeFormula κ) (g : G) :
    (fiberAction (translationMap ρ) (bgPoint G)
      ⟨translationPoint ρ, translationMap_point ρ⟩ (sourcePiOne κ g)).val =
      classifyingVertex (⟨(ρ g)⁻¹⟩ : Translation ρ) := by
  let h : (⟨1⟩ : Translation ρ) ⟶ (⟨(ρ g)⁻¹⟩ : Translation ρ) :=
    ⟨g⁻¹, by simp⟩
  obtain ⟨p, hp, hg⟩ := hκ g⁻¹
  have he : sourcePiOne κ g = loopClass p := congrArg MulOpposite.op hg
  rw [he]
  exact (monodromyEndpointFormula _ _ (translationMap ρ) (translationCovering ρ) _
    ⟨_, translationMap_point ρ⟩ p (realizedArrowPath h).toContinuousMap
    (fun t => (realizedArrowPath_natural (translationProjection ρ) h t).trans (hp t).symm)
    (realizedArrowPath h).source).trans (realizedArrowPath h).target

open private realizationChart_zero Positive from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem classifyingVertex_injective {D : Type u} [Category.{u} D] :
    Function.Injective (classifyingVertex (D := D)) := by
  intro a b h
  let X := nerve D
  let t : Barycentric ⦋0⦌ := default
  have ht : Positive t := by
    intro i
    have hsum : ∑ j, t.weights j = 1 := (Finsupp.sum_fintype _ _ (fun _ => rfl)).symm.trans t.total
    change Fin 1 at i
    rw [Fin.sum_univ_one] at hsum
    rw [Subsingleton.elim i (0 : Fin 1), hsum]
    exact zero_lt_one
  let x : InteriorRepresentative X :=
    InteriorRepresentative.mk 0 ⟨nerveEquiv.symm a, by rw [SSet.nonDegenerate_zero]; exact mem_univ _⟩ t ht
  let y : InteriorRepresentative X :=
    InteriorRepresentative.mk 0 ⟨nerveEquiv.symm b, by rw [SSet.nonDegenerate_zero]; exact mem_univ _⟩ t ht
  have hxy : interiorRealizationEquiv X x = interiorRealizationEquiv X y :=
    (realizationChart_zero _ t).trans (h.trans (realizationChart_zero _ t).symm)
  have hrep := (interiorRealizationEquiv X).injective hxy
  have he : (⟨nerveEquiv.symm a, by rw [SSet.nonDegenerate_zero]; exact mem_univ _⟩ : X.nonDegenerate 0) =
      ⟨nerveEquiv.symm b, by rw [SSet.nonDegenerate_zero]; exact mem_univ _⟩ := eq_of_heq (InteriorRepresentative.mk.inj hrep).2.1
  exact nerveEquiv.symm.injective (congrArg Subtype.val he)

theorem quotientPullback : GroupClassifyingSpec.quotientPullback.{u,v,w} := by
  intro G _ N _ κ hκ Y E _ _ _ y e f p hp φ hφ
  let ρ := QuotientGroup.mk' N
  let Q := QuotientModel N
  let : P202.Cellular.CWStructure (BG G) := (realizationCW (nerve (GroupCategory G))).choose
  let : PathConnectedSpace (BG G) := bgPathConnected G
  let : LocallyPathConnectedSpace (BG G) := (cwCoveringConditions (BG G)).1
  let : PathConnectedSpace Q := quotientModelPathConnected N
  let x := bgPoint G
  let q : BasedMap (translationPoint ρ) x := ⟨translationMap ρ, translationMap_point ρ⟩
  have hsurj : Function.Surjective f.induced := fun z => by
    obtain ⟨a, rfl⟩ := φ.surjective z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N a
    exact ⟨sourcePiOne κ g, hφ g⟩
  let : PathConnectedSpace (CoverPullback f.map p.map) := pathConnected_pullback f p hp hsurj
  let r : BasedMap (pullbackPoint f p) x := ⟨pullbackProjection f.map p.map, rfl⟩
  have hq : Covering q.map := translationCovering ρ
  have hr : Covering r.map := coverPullback f.map p.map hp
  refine (CoveringClassification.pointedIsomorphismCriterion _ _ _ _ _ _ q r hq hr).mp ?_
  have hrker : r.induced.range = f.induced.ker := by
    exact (pullbackSubgroup f p hp).trans (by rw [simplyConnected_range_eq_bot p]; rfl)
  rw [hrker]
  ext b
  obtain ⟨g, rfl⟩ := (sourcePiOne κ).surjective b
  rw [MonoidHom.mem_ker, hφ, MulEquiv.map_eq_one_iff]
  refine (monodromyStabilizer _ _ q.map hq x ⟨translationPoint ρ, translationMap_point ρ⟩
    (sourcePiOne κ g)).symm.trans ?_
  constructor
  · intro ht
    have h := (translation_monodromy ρ κ hκ g).symm.trans (congrArg Subtype.val ht)
    have he := classifyingVertex_injective h
    exact inv_eq_one.mp (congrArg GroupClassifyingSpec.Translation.value he)
  · intro ht
    apply Subtype.ext
    exact (translation_monodromy ρ κ hκ g).trans (by
      change classifyingVertex (⟨(ρ g)⁻¹⟩ : Translation ρ) =
        classifyingVertex (⟨1⟩ : Translation ρ)
      change ρ g = 1 at ht
      rw [ht, inv_one])

end Comparisons


section Conjugation

attribute [local instance] translationAction

variable {G : Type u} [Group G] (N : Subgroup G) [N.Normal]

private def quotientDeckHom : (G ⧸ N) →* deck (translationMap (QuotientGroup.mk' N)) where
  toFun q := translationDeck (QuotientGroup.mk' N) q
  map_one' := Subtype.ext (Homeomorph.ext fun x => one_smul (G ⧸ N) x)
  map_mul' a b := Subtype.ext (Homeomorph.ext fun x => mul_smul a b x)

private def quotientDeckEquiv : (G ⧸ N) ≃* deck (translationMap (QuotientGroup.mk' N)) :=
  MulEquiv.ofBijective (quotientDeckHom N) (by
    let ρ := QuotientGroup.mk' N
    let : PathConnectedSpace (QuotientModel N) := quotientModelPathConnected N
    constructor
    · apply (injective_iff_map_eq_one (quotientDeckHom N)).mpr
      intro a ha
      apply translationAction_free ρ a (translationPoint ρ)
      exact congrArg (fun d : deck (translationMap ρ) => d.val (translationPoint ρ)) ha
    · intro d
      let x := translationPoint ρ
      have hp : translationMap ρ (d.val x) = translationMap ρ x := congrFun d.property x
      obtain ⟨a, ha⟩ := (translationMap_orbit ρ).mp hp
      exact ⟨a, P202.Topology.DeckGroup.determined _ _ (translationMap ρ)
        (translationCovering ρ) x ha⟩)

private def conjugationComparison (g : G) :
    groupFunctor (subgroupConjugation N g) ⋙ subgroupInclusion N ⟶
      subgroupInclusion N ⋙ rightTranslation (QuotientGroup.mk' N) (QuotientGroup.mk' N g) where
  app _ := ⟨g⁻¹, by
    change QuotientGroup.mk' N g⁻¹ * 1 = 1 * (QuotientGroup.mk' N g)⁻¹
    simp⟩
  naturality _ _ f := by
    apply Subtype.ext
    change g⁻¹ * (g * f.val * g⁻¹) = f.val * g⁻¹
    simp [mul_assoc]

private theorem integralHomology_homotopic {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) (i : ℤ) :
    (integralHomology i).map f = (integralHomology i).map g := by
  obtain ⟨H⟩ := h
  let H' : TopCat.Homotopy f g := H
  let K := H'.toSSet.toSimplicialObjectHomotopy.whiskerRight
    (P202Specs.SingularChains.finsuppFunctor ℤ ℤ)
  let L : Homotopy (P202Specs.SingularChains.chainMap ℤ ℤ f)
      (P202Specs.SingularChains.chainMap ℤ ℤ g) := K.toChainHomotopy
  exact (L.extend (P202Specs.SingularChains.degreeEmbedding 0)).homologyMap_eq i

theorem quotientDeckConjugation : GroupClassifyingSpec.quotientDeckConjugation.{u} := by
  intro G _ N _ κ hκ
  let ρ := QuotientGroup.mk' N
  let Φ := quotientDeckEquiv N
  refine ⟨translationMap_point ρ, Φ, fun _ => rfl, ?_, ?_⟩
  · intro g
    apply Subtype.ext
    change (classifyingSpace.map (rightTranslation ρ (ρ g)).toCatHom) (translationPoint ρ) = _
    exact (classifyingMap_vertex (rightTranslation ρ (ρ g)) ⟨1⟩).trans (by
      change classifyingVertex (⟨1 * (ρ g)⁻¹⟩ : Translation ρ) = _
      rw [one_mul]
      exact (translation_monodromy ρ κ hκ g).symm)
  · intro g i
    change (integralHomology i).map
      (classifyingSpace.map (subgroupInclusion N).toCatHom) ≫
      (integralHomology i).map
        (classifyingSpace.map (rightTranslation ρ (ρ g)).toCatHom) =
      (integralHomology i).map
        (classifyingSpace.map (groupFunctor (subgroupConjugation N g)).toCatHom) ≫
      (integralHomology i).map (classifyingSpace.map (subgroupInclusion N).toCatHom)
    simp only [← CategoryTheory.Functor.map_comp]
    exact (integralHomology_homotopic (classifyingNatTrans (conjugationComparison N g)) i).symm

end Conjugation


section PointedSubgroupModel

open CartesianMonoidalCategory MonoidalCategory

open private productInverse productInverseCurried productInverse_projection productInverse_endpoint
  intervalVertex_zero intervalVertex_one realizationMap_const classifyingMap classifyingMap_comp
  classifyingMap_id natTransSimplicialCylinder natTransSimplicialCylinder_zero
  natTransSimplicialCylinder_one natTransCylinderFunctor from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem pointedCylinderHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y}
    (a : X _⦋0⦌) (h : X ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ h = f) (h₁ : SSet.ι₁ ≫ h = g)
    (hc : lift (SSet.const a) (𝟙 Δ[1]) ≫ h = SSet.const (f.app _ a)) :
    Nonempty ((realization.map f).hom.HomotopyRel (realization.map g).hom {vertex a}) := by
  let : LocallyCompactSpace (realization.obj (Δ[1] : SSet.{u})) :=
    (TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI).locallyCompactSpace_iff.mpr inferInstance
  have hcont : Continuous (productInverse (X := X) (Y := Δ[1])) :=
    ContinuousMap.continuous_uncurry_of_continuous (productInverseCurried X Δ[1])
  let H : C(I × realization.obj X, realization.obj Y) :=
    ⟨fun p => realization.map h
      (productInverse (p.2, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up p.1))),
      (realization.map h).hom.continuous.comp (hcont.comp (continuous_snd.prodMk
        (SSet.stdSimplex.toTopObjIsoI.inv.hom.continuous.comp
          (continuous_uliftUp.comp continuous_fst))))⟩
  refine ⟨{ toHomotopy := ⟨H, ?_, ?_⟩, prop' := ?_ }⟩
  · intro x
    change realization.map h (productInverse (x, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 0))) = _
    rw [← intervalVertex_zero, productInverse_endpoint]
    change realization.map h (realization.map SSet.ι₀ x) = _
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, h₀]
  · intro x
    change realization.map h (productInverse (x, SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 1))) = _
    rw [← intervalVertex_one, productInverse_endpoint]
    change realization.map h (realization.map SSet.ι₁ x) = _
    rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, h₁]
  · intro t x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    let y := SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t)
    let j : (Δ[1] : SSet.{u}) ⟶ X ⊗ Δ[1] := lift (SSet.const a) (𝟙 Δ[1])
    have hj : productInverse (vertex a, y) = realization.map j y := by
      refine (congrArg productInverse ?_).trans (productInverse_projection X Δ[1] _)
      change (vertex a, y) = (realization.map (fst X Δ[1]) (realization.map j y),
        realization.map (snd X Δ[1]) (realization.map j y))
      apply Prod.ext
      · change vertex a = realization.map (fst X Δ[1]) (realization.map j y)
        rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
        exact (realizationMap_const a y).symm
      · change y = realization.map (snd X Δ[1]) (realization.map j y)
        rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp]
        have he : j ≫ snd X Δ[1] = 𝟙 _ := rfl
        rw [he, CategoryTheory.Functor.map_id]
        rfl
    change realization.map h (productInverse (vertex a, y)) = realization.map f (vertex a)
    rw [hj, ← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, hc, realizationMap_const]
    exact (vertexNaturality f a).symm

variable {G : Type u} [Group G] (N : Subgroup G) [N.Normal]

private def cosetRepresentative (q : G ⧸ N) : G := by
  classical
  exact if q = 1 then 1 else (QuotientGroup.mk'_surjective N q).choose

private theorem cosetRepresentative_spec (q : G ⧸ N) :
    QuotientGroup.mk' N (cosetRepresentative N q) = q := by
  by_cases h : q = 1
  · subst q
    simp [cosetRepresentative]
  · simpa [cosetRepresentative, h] using (QuotientGroup.mk'_surjective N q).choose_spec

private theorem cosetRepresentative_one : cosetRepresentative N 1 = 1 := by
  simp [cosetRepresentative]

private def subgroupRetraction :
    Translation (QuotientGroup.mk' N) ⥤ GroupCategory N where
  obj _ := groupObject N
  map {a b} f := ⟨(cosetRepresentative N b.value)⁻¹ * f.val * cosetRepresentative N a.value,
    (QuotientGroup.eq_one_iff _).mp (by
      change QuotientGroup.mk' N ((cosetRepresentative N b.value)⁻¹ * f.val *
        cosetRepresentative N a.value) = 1
      rw [map_mul, map_mul, map_inv, cosetRepresentative_spec, cosetRepresentative_spec,
        mul_assoc, f.property, inv_mul_cancel])⟩
  map_id a := Subtype.ext (by
    change (cosetRepresentative N a.value)⁻¹ * 1 * cosetRepresentative N a.value = 1
    simp)
  map_comp {a b c} f g := Subtype.ext (by
    change (cosetRepresentative N c.value)⁻¹ * (g.val * f.val) * cosetRepresentative N a.value =
      ((cosetRepresentative N c.value)⁻¹ * g.val * cosetRepresentative N b.value) *
      ((cosetRepresentative N b.value)⁻¹ * f.val * cosetRepresentative N a.value)
    simp [mul_assoc])

private theorem inclusion_retraction : subgroupInclusion N ⋙ subgroupRetraction N = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) ?_
  intro a b f
  refine ((group_transport_label _ _ f).trans ?_).symm
  apply Subtype.ext
  change f.val = (cosetRepresentative N 1)⁻¹ * f.val * cosetRepresentative N 1
  rw [cosetRepresentative_one, inv_one, one_mul, mul_one]

private def retractionComparison :
    subgroupRetraction N ⋙ subgroupInclusion N ⟶ 𝟭 (Translation (QuotientGroup.mk' N)) where
  app a := ⟨cosetRepresentative N a.value, by
    change QuotientGroup.mk' N (cosetRepresentative N a.value) * 1 = a.value
    rw [mul_one, cosetRepresentative_spec]⟩
  naturality {a b} f := by
    apply Subtype.ext
    change cosetRepresentative N b.value *
        ((cosetRepresentative N b.value)⁻¹ * f.val * cosetRepresentative N a.value) =
      f.val * cosetRepresentative N a.value
    rw [← mul_assoc, mul_inv_cancel_left]

private theorem retractionCylinder_obj (i : Fin 2) :
    (natTransCylinderFunctor (retractionComparison N)).obj
      (i, (⟨1⟩ : Translation (QuotientGroup.mk' N))) = ⟨1⟩ := by
  fin_cases i <;> rfl

private theorem retractionCylinder_label {i j : Fin 2} (f : i ⟶ j) :
    ((natTransCylinderFunctor (retractionComparison N)).map
      (CategoryTheory.Prod.mkHom f (𝟙 (⟨1⟩ : Translation (QuotientGroup.mk' N))))).val = 1 := by
  fin_cases i <;> fin_cases j
  · have h : f = 𝟙 (0 : Fin 2) := Subsingleton.elim _ _
    rw [h]
    let a : Fin 2 × Translation (QuotientGroup.mk' N) := (0, ⟨1⟩)
    change ((natTransCylinderFunctor (retractionComparison N)).map (𝟙 a)).val = 1
    rw [CategoryTheory.Functor.map_id]
    rfl
  · show (1 : G) * cosetRepresentative N 1 = 1
    simp [cosetRepresentative_one]
  · exact (by decide : ¬ ((1 : Fin 2) ≤ 0)) (leOfHom f) |>.elim
  · show (1 : G) * 1 = 1
    simp

set_option maxHeartbeats 500000 in
private theorem retractionCylinder_fixed :
    lift (SSet.const (nerveEquiv.symm (⟨1⟩ : Translation (QuotientGroup.mk' N))))
      (𝟙 Δ[1]) ≫ natTransSimplicialCylinder (retractionComparison N) =
    SSet.const (nerveEquiv.symm (⟨1⟩ : Translation (QuotientGroup.mk' N))) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  let A := (SSet.stdSimplex.objEquiv x).toOrderHom.monotone.functor
  let B := (CategoryTheory.Functor.const (Fin (n + 1))).obj
    (⟨1⟩ : Translation (QuotientGroup.mk' N))
  change (A.prod' B) ⋙ natTransCylinderFunctor (retractionComparison N) = B
  refine CategoryTheory.Functor.ext (fun i => retractionCylinder_obj N (A.obj i)) ?_
  intro i j f
  apply Subtype.ext
  refine (retractionCylinder_label N (A.map f)).trans ?_
  exact (translation_transport_label _ _ (B.map f)).symm

set_option maxHeartbeats 500000 in
theorem subgroupModel : GroupClassifyingSpec.subgroupModel.{u} := by
  intro G _ N _
  let ρ := QuotientGroup.mk' N
  let B := subgroupInclusion N
  let R := subgroupRetraction N
  let e : BasedMap (bgPoint N) (translationPoint ρ) :=
    ⟨classifyingMap B, classifyingMap_vertex B (groupObject N)⟩
  let d : BasedMap (translationPoint ρ) (bgPoint N) :=
    ⟨classifyingMap R, classifyingMap_vertex R ⟨1⟩⟩
  refine ⟨⟨e, d, ?_, ?_⟩, rfl⟩
  · have h : (d.comp e).map = ContinuousMap.id _ :=
      (classifyingMap_comp B R).symm.trans
        ((congrArg classifyingMap (inclusion_retraction N)).trans classifyingMap_id)
    exact (ContinuousMap.HomotopyRel.refl _ _).cast h.symm rfl
  · let X : SSet.{u} := nerve (Translation ρ)
    let α : R ⋙ B ⟶ 𝟭 (Translation ρ) := retractionComparison N
    let a : X _⦋0⦌ := nerveEquiv.symm (⟨1⟩ : Translation ρ)
    let h : X ⊗ Δ[1] ⟶ X := natTransSimplicialCylinder α
    let f : X ⟶ X := nerveMap (R ⋙ B)
    let g : X ⟶ X := nerveMap (𝟭 (Translation ρ))
    have h₀ : SSet.ι₀ ≫ h = f := natTransSimplicialCylinder_zero α
    have h₁ : SSet.ι₁ ≫ h = g := natTransSimplicialCylinder_one α
    have hc : lift (SSet.const a) (𝟙 Δ[1]) ≫ h = SSet.const (f.app _ a) := by
      change lift (SSet.const a) (𝟙 Δ[1]) ≫ natTransSimplicialCylinder (retractionComparison N) =
        SSet.const (f.app _ a)
      rw [retractionCylinder_fixed N]
      congr 1
      exact (nerveMap_app_mk₀ (R ⋙ B) ⟨1⟩).symm
    let H := (pointedCylinderHomotopy (X := X) (Y := X) (f := f) (g := g) a h h₀ h₁ hc).some
    have hRB : (realization.map f).hom = (e.comp d).map := classifyingMap_comp R B
    have hId : (realization.map g).hom = ContinuousMap.id (TranslationSpace ρ) := classifyingMap_id
    exact H.cast hRB hId

end PointedSubgroupModel


theorem pullbackDeckComparison : GroupClassifyingSpec.pullbackDeckComparison.{u,v,w} := by
  intro G _ N _ κ hκ Y E _ _ y e f p hp ρ h hpnt hover g d hd
  let z₀ := translationPoint ρ
  let s := translationDeck ρ (ρ g)
  let q := pullbackProjection f.map p.map
  let b : (⟨1⟩ : Translation ρ) ⟶ (⟨(ρ g)⁻¹⟩ : Translation ρ) := ⟨g⁻¹, by simp⟩
  obtain ⟨a, ha, hκg⟩ := hκ g⁻¹
  have hclass : sourcePiOne κ g = loopClass a := congrArg MulOpposite.op hκg
  let L := (pullbackLift f.map p.map).comp
    ((⟨h, h.continuous⟩ : C(QuotientModel N, CoverPullback f.map p.map)).comp
      (realizedArrowPath b).toContinuousMap)
  let a' : Path y y := (a.map f.map.continuous).cast f.point.symm f.point.symm
  have hproj (t : I) : p.map (L t) = a' t := by
    have hlt : p.map (L t) = f.map (q (h (realizedArrowPath b t))) :=
      (h (realizedArrowPath b t)).property
    have hbase : translationMap ρ (realizedArrowPath b t) = a t :=
      (realizedArrowPath_natural (translationProjection ρ) b t).trans (ha t).symm
    rw [hlt, hover, hbase]
    rfl
  have hL0 : L 0 = e := by
    change (pullbackLift f.map p.map) (h (realizedArrowPath b 0)) = e
    rw [(realizedArrowPath b).source, ← show z₀ = classifyingVertex (⟨1⟩ : Translation ρ) from rfl,
      hpnt]
    rfl
  have hL1 : L 1 = d.val e := by
    refine (P202.Topology.monodromyEndpointFormula _ _ p.map hp y ⟨e, p.point⟩
      a' L hproj hL0).symm.trans ?_
    have hes : f.induced (sourcePiOne κ g) = loopClass a' :=
      (congrArg f.induced hclass).trans (P202.Topology.inducedFormula _ _ _ _ f a)
    exact congrArg Subtype.val ((congrArg (fiberAction p.map y ⟨e, p.point⟩) hes).symm.trans hd.symm)
  have hs : s.val z₀ = realizedArrowPath b 1 := by
    change (classifyingSpace.map (rightTranslation ρ (ρ g)).toCatHom) z₀ = _
    exact (classifyingMap_vertex (rightTranslation ρ (ρ g)) ⟨1⟩).trans (by
      rw [(realizedArrowPath b).target]
      change classifyingVertex (⟨1 * (ρ g)⁻¹⟩ : Translation ρ) = _
      rw [one_mul])
  have hsproj (x : QuotientModel N) : translationMap ρ (s.val x) = translationMap ρ x :=
    congrFun s.property x
  have hq (z : QuotientModel N) : q (h z) = translationMap ρ z := hover z
  have hpnt' : h z₀ = pullbackPoint f p := hpnt
  let k : deck q :=
    ⟨h.symm.trans (s.val.trans h), by
      funext z
      change q (h (s.val (h.symm z))) = q z
      rw [hq, hsproj, ← hq, h.apply_symm_apply]⟩
  have hk : k.val (pullbackPoint f p) = (pullbackDeck f.map p.map d).val (pullbackPoint f p) := by
    change h (s.val (h.symm (pullbackPoint f p))) = _
    rw [← hpnt', h.symm_apply_apply]
    apply Subtype.ext
    apply Prod.ext
    · change q (h (s.val z₀)) = q (h z₀)
      rw [hq, hsproj, ← hq]
    · change (pullbackLift f.map p.map) (h (s.val z₀)) = d.val (h z₀).val.2
      rw [hs, hpnt']
      exact hL1
  let : PathConnectedSpace (QuotientModel N) := quotientModelPathConnected N
  let : PathConnectedSpace (CoverPullback f.map p.map) := h.surjective.pathConnectedSpace h.continuous
  have hEq : k = pullbackDeck f.map p.map d :=
    P202.Topology.DeckGroup.determined _ _ q (coverPullback f.map p.map hp) (pullbackPoint f p) hk
  intro z
  have he := congrArg (fun m : deck q => m.val (h z)) hEq
  change h (s.val (h.symm (h z))) = _ at he
  rwa [h.symm_apply_apply] at he

end KTheoryFoundations.Topology
