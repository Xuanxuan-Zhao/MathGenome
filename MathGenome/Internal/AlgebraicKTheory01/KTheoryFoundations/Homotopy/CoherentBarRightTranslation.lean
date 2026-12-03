import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.CoherentBarRightTranslation
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SingularPathPullback
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! Right translation of the regular Segal bar, with its label fixed by a path. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Convexity
open CartesianMonoidalCategory MonoidalCategory
open scoped Simplicial Topology unitInterval

universe u

namespace KTheoryFoundations.CoherentBarRightTranslation

open ReducedBarSpec
open CoherentBarRightTranslationSpec
open DerivedBarSegalComparisonSpec (kRealization moduleChart)
open TopologyModelSpec (IsWeakEquivalence kification)
open KTheoryFoundations.Topology (whiteheadCompatibility)
open P202.Topology (weakHomotopyEquivalence_of_deformation)
open Topology.RelativeCubeLifting (weakEquivalence_iff_hasRelativeCubeLifting)

open private appendLastVertex includeBeforeLast_natural from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBar
open private mergeLast finalEdge ordinaryProjection singularProjection from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.CoherentBarRightTranslation
open private coarsen from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullback
open private first paths intoKification continuous_kification_of_interval point_ext
  continuous_kification_of_small_compact from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PathPullback
open private realizedWeakEquivalence_of_compIso realizedComp_weakEquivalence realizedIso_weakEquivalence
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar
open private weakEquivalence_comp moduleChart_weakEquivalence weakEquivalence_iso
  kRealizationProduct realizationIso weakEquivalence_kRealization
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison

open private weakEquivalence_of_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar
open P202Specs.Topology (UnitCube CubeBoundary)

set_option backward.isDefEq.respectTransparency false

abbrev translationRows := @CoherentBarRightTranslationSpec.translationRows
abbrev translationProjection := @CoherentBarRightTranslationSpec.translationProjection
abbrev translationInput := @CoherentBarRightTranslationSpec.translationInput
abbrev translationOutput := @CoherentBarRightTranslationSpec.translationOutput
abbrev translationAugmentation := @CoherentBarRightTranslationSpec.translationAugmentation
abbrev translationSpineChart := @CoherentBarRightTranslationSpec.translationSpineChart

theorem over : CoherentBarRightTranslationSpec.translationOver.{u} := by
  intro X b
  unfold CoherentBarRightTranslationSpec.translationAugmentation
    CoherentBarRightTranslationSpec.translationOutput CoherentBarRightTranslationSpec.translationInput
  simp only [Category.assoc]
  apply congrArg (fun f ↦ translationProjection X b ≫ f)
  simpa only [Functor.whiskerRight_comp, BarModuleDiagram.realizedAugmentation] using
    (congrArg (fun f ↦ Functor.whiskerRight f kRealization) (rightTranslation_over X)).symm

private theorem restrict_initial_edge {n : ℕ} (i : Fin (n + 1)) :
    SimplexCategory.mkOfSucc i ≫ includeBeforeLast ⦋n + 1⦌ =
      SimplexCategory.mkOfSucc i.castSucc := by
  apply SimplexCategory.Hom.ext_one_left
  · apply Fin.ext
    rfl
  · apply Fin.ext
    rfl

private theorem twoTrailingChart_comp (X : ReducedSimplicialBar.{u}) (n : ℕ) :
    lift ((rightTranslationInput X).app (op ⦋n⦌))
      ((rightTranslationLabel X).app (op ⦋n⦌)) ≫
        (segalMap X (n + 1) ▷ X.rows.obj (op ⦋1⦌)) =
      segalMap X (n + 2) ≫ (splitFinalBarEdge X (n + 1)).hom := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro x
  apply Prod.ext
  · funext i
    change ((X.rows.map (includeBeforeLast ⦋n + 1⦌).op ≫
      X.rows.map (SimplexCategory.mkOfSucc i).op).app m) x =
        (X.rows.map (SimplexCategory.mkOfSucc i.castSucc).op).app m x
    rw [← Functor.map_comp, ← op_comp, restrict_initial_edge]
    rfl
  · rfl

private theorem kProdMap_weakEquivalence {A B C D : TopCat.{u}} (f : A ⟶ B) (g : C ⟶ D)
    (hf : IsWeakEquivalence f.hom) (hg : IsWeakEquivalence g.hom) :
    IsWeakEquivalence (kProdMap f g).hom := by
  apply (weakEquivalence_iff_hasRelativeCubeLifting _).2
  intro n a b hab
  let a' : C(↥(CubeBoundary n), A × C) := ⟨a, (coarsen (TopCat.of (A × C))).comp a.continuous⟩
  let b' : C(UnitCube n, B × D) := ⟨b, (coarsen (TopCat.of (B × D))).comp b.continuous⟩
  let a₁ : C(↥(CubeBoundary n), A) := ⟨fun x ↦ (a' x).1, continuous_fst.comp a'.continuous⟩
  let a₂ : C(↥(CubeBoundary n), C) := ⟨fun x ↦ (a' x).2, continuous_snd.comp a'.continuous⟩
  let b₁ : C(UnitCube n, B) := ⟨fun x ↦ (b' x).1, continuous_fst.comp b'.continuous⟩
  let b₂ : C(UnitCube n, D) := ⟨fun x ↦ (b' x).2, continuous_snd.comp b'.continuous⟩
  obtain ⟨w₁, hw₁, ⟨H₁⟩⟩ := (weakEquivalence_iff_hasRelativeCubeLifting _).1 hf n a₁ b₁
    (fun x ↦ congrArg Prod.fst (hab x))
  obtain ⟨w₂, hw₂, ⟨H₂⟩⟩ := (weakEquivalence_iff_hasRelativeCubeLifting _).1 hg n a₂ b₂
    (fun x ↦ congrArg Prod.snd (hab x))
  let w : C(UnitCube n, kProd A C) :=
    @ContinuousMap.mk _ _ _ (kProd A C).str (w₁.prodMk w₂)
      (continuous_kification_of_small_compact (Y := TopCat.of (A × C)) (w₁.prodMk w₂))
  refine ⟨w, fun x ↦ Prod.ext (hw₁ x) (hw₂ x), ⟨{ toHomotopy := ?_, prop' := ?_ }⟩⟩
  · exact
      { toContinuousMap := @ContinuousMap.mk _ _ _ (kProd B D).str
          (H₁.toContinuousMap.prodMk H₂.toContinuousMap)
          (continuous_kification_of_small_compact (Y := TopCat.of (B × D))
            (H₁.toContinuousMap.prodMk H₂.toContinuousMap))
        map_zero_left := fun x ↦ Prod.ext (H₁.apply_zero x) (H₂.apply_zero x)
        map_one_left := fun x ↦ Prod.ext (H₁.apply_one x) (H₂.apply_one x) }
  · intro t x hx
    exact Prod.ext (H₁.eq_fst t hx) (H₂.eq_fst t hx)

private theorem realizedTensor_weakEquivalence {A B C D : SSet.{u}} (f : A ⟶ B) (g : C ⟶ D)
    (hf : IsWeakEquivalence (SSet.toTop.map f).hom) (hg : IsWeakEquivalence (SSet.toTop.map g).hom) :
    IsWeakEquivalence (SSet.toTop.map (f ⊗ₘ g)).hom := by
  obtain ⟨e, he⟩ := kRealizationProduct A C
  obtain ⟨e', he'⟩ := kRealizationProduct B D
  have heq : kRealization.map (f ⊗ₘ g) ≫ e'.hom =
      e.hom ≫ kProdMap (kRealization.map f) (kRealization.map g) := by
    ext x
    simp only [TopCat.comp_app, he, he', kProdMap_apply]
    apply Prod.ext
    · simp only [← TopCat.comp_app, ← kRealization.map_comp]
      rw [tensorHom_fst]
    · simp only [← TopCat.comp_app, ← kRealization.map_comp]
      rw [tensorHom_snd]
  have hk : IsWeakEquivalence (kRealization.map (f ⊗ₘ g)).hom := by
    apply weakEquivalence_of_comp _ e'.hom.hom (weakEquivalence_iso e')
    change IsWeakEquivalence (kRealization.map (f ⊗ₘ g) ≫ e'.hom).hom
    rw [heq]
    exact weakEquivalence_comp _ _ (weakEquivalence_iso e)
      (kProdMap_weakEquivalence _ _ (weakEquivalence_kRealization hf) (weakEquivalence_kRealization hg))
  have ht : SSet.toTop.map (f ⊗ₘ g) = (realizationIso (A ⊗ C)).inv ≫
      kRealization.map (f ⊗ₘ g) ≫ (realizationIso (B ⊗ D)).hom := by
    ext x
    rfl
  rw [ht]
  exact weakEquivalence_comp _ _ (weakEquivalence_iso (realizationIso (A ⊗ C)).symm)
    (weakEquivalence_comp _ _ hk (weakEquivalence_iso (realizationIso (B ⊗ D))))

private theorem twoTrailingChart_weakEquivalence
    (X : ReducedSimplicialBar.{u}) (hX : IsSegal X) (n : ℕ) :
    IsWeakEquivalence (moduleChart ((rightTranslationInput X).app (op ⦋n⦌))
      ((rightTranslationLabel X).app (op ⦋n⦌))).hom := by
  apply moduleChart_weakEquivalence
  let a := lift ((rightTranslationInput X).app (op ⦋n⦌)) ((rightTranslationLabel X).app (op ⦋n⦌))
  let b := segalMap X (n + 1) ▷ X.rows.obj (op ⦋1⦌)
  have hb : IsWeakEquivalence (SSet.toTop.map b).hom := by
    change IsWeakEquivalence (SSet.toTop.map (segalMap X (n + 1) ▷ X.rows.obj (op ⦋1⦌))).hom
    rw [← tensorHom_id]
    exact realizedTensor_weakEquivalence _ _ (hX (n + 1)) (realizedIso_weakEquivalence _)
  apply weakEquivalence_of_comp _ (SSet.toTop.map b).hom hb
  rw [← TopCat.hom_comp, ← Functor.map_comp]
  change IsWeakEquivalence (SSet.toTop.map (a ≫ b)).hom
  rw [twoTrailingChart_comp]
  exact realizedComp_weakEquivalence _ _ (hX (n + 2)) (realizedIso_weakEquivalence _)

private def secondProjection (R M : TopCat.{u}) : kProd R M ⟶ M :=
  @TopCat.ofHom _ _ (kProd R M).str M.str
    ⟨Prod.snd, continuous_snd.comp (coarsen (TopCat.of (R × M)))⟩

private def productFiberProjection {R M : TopCat.{u}} (b : M) :
    PathPullbackSpec.space (secondProjection R M) (pointMap b) ⟶ R :=
  let D := PathPullbackSpec.space (secondProjection R M) (pointMap b)
  @TopCat.ofHom D R D.str R.str
    ((PathPullbackSpec.fst R M).hom.comp (first (secondProjection R M) (pointMap b)))

private theorem productFiberProjection_weakEquivalence {R M : TopCat.{u}}
    [CompactlyGeneratedSpace R] (b : M) :
    IsWeakEquivalence (productFiberProjection (R := R) b).hom := by
  let f := secondProjection R M
  let g := pointMap b
  let D := PathPullbackSpec.space f g
  let : CompactlyGeneratedSpace D := Topology.compactlyGeneratedKification _
  let r := (productFiberProjection (R := R) b).hom
  let a : C(R, kProd R M) :=
    intoKification (Y := TopCat.of (R × M)) ⟨fun x ↦ (x, b), continuous_id.prodMk continuous_const⟩
  let j : C(R, D) := intoKification (Y := PathPullbackSpec.subspace f g)
    ⟨fun x ↦ ⟨(a x, PUnit.unit, ContinuousMap.const I b), rfl, rfl⟩,
      (a.continuous.prodMk continuous_const).subtype_mk _⟩
  apply (whiteheadCompatibility _).2
  apply weakHomotopyEquivalence_of_deformation r j (fun _ ↦ rfl)
  let tail : C(D × I, C(I, M)) :=
    (⟨fun q : (D × I) × I ↦ paths f g q.1.1 (σ (σ q.1.2 * σ q.2)),
      ContinuousEval.continuous_eval.comp
        ((paths f g).continuous.comp (continuous_fst.comp continuous_fst) |>.prodMk
          (unitInterval.continuous_symm.comp
            ((unitInterval.continuous_symm.comp (continuous_snd.comp continuous_fst)).mul
              (unitInterval.continuous_symm.comp continuous_snd))))⟩ :
      C((D × I) × I, M)).curry
  let pairRaw : C(D × I, R × M) :=
    ⟨fun q ↦ (r q.1, tail q 0), (r.continuous.comp continuous_fst).prodMk
      ((continuous_eval_const 0).comp tail.continuous)⟩
  let pair : C(D × I, kProd R M) :=
    @ContinuousMap.mk _ _ _ (kProd R M).str pairRaw
      (continuous_kification_of_interval (Y := TopCat.of (R × M)) pairRaw)
  let homRaw : C(D × I, PathPullbackSpec.subspace f g) :=
    ⟨fun q ↦ ⟨(pair q, PUnit.unit, tail q), rfl, by
        change q.1.val.2.2 (σ (σ q.2 * σ 1)) = b
        rw [unitInterval.symm_one, mul_zero, unitInterval.symm_zero]
        exact q.1.property.2⟩,
      (pair.continuous.prodMk (continuous_const.prodMk tail.continuous)).subtype_mk _⟩
  refine
    { toContinuousMap := @ContinuousMap.mk _ _ _ D.str
        (fun q ↦ homRaw (q.2, q.1))
        ((continuous_kification_of_interval (Y := PathPullbackSpec.subspace f g) homRaw).comp
          continuous_swap)
      map_zero_left := ?_
      map_one_left := ?_ }
  · intro x
    refine point_ext (Prod.ext rfl ?_) (Subsingleton.elim _ _) (fun t ↦ ?_)
    · change x.val.2.2 (σ (σ 0 * σ 0)) = x.val.1.2
      rw [unitInterval.symm_zero, one_mul, unitInterval.symm_one]
      exact x.property.1
    · change x.val.2.2 (σ (σ 0 * σ t)) = x.val.2.2 t
      rw [unitInterval.symm_zero, one_mul, unitInterval.symm_symm]
  · intro x
    refine point_ext (Prod.ext rfl ?_) rfl (fun t ↦ ?_)
    · change x.val.2.2 (σ (σ 1 * σ 0)) = b
      rw [unitInterval.symm_one, zero_mul, unitInterval.symm_zero]
      exact x.property.2
    · change x.val.2.2 (σ (σ 1 * σ t)) = b
      rw [unitInterval.symm_one, zero_mul, unitInterval.symm_zero]
      exact x.property.2

private theorem input_weakEquivalence_at (X : ReducedSimplicialBar.{u}) (hX : IsSegal X)
    (b : monoidSpace X) (n : ℕ) :
    IsWeakEquivalence ((translationInput X b).app (op ⦋n⦌)).hom := by
  let R := (regularCoherentLeftModule X).realizedRows.obj (op ⦋n⦌)
  let M := monoidSpace X
  let c : _ ⟶ kProd R M := moduleChart
    ((rightTranslationInput X).app (op ⦋n⦌)) ((rightTranslationLabel X).app (op ⦋n⦌))
  let φ := PathPullbackSpec.map (f := translationLabel X (op ⦋n⦌)) (g := pointMap b)
    (f' := secondProjection R M) (g' := pointMap b) c (𝟙 _) (𝟙 _) (by
      rw [Category.comp_id]
      ext p
      rfl) (by simp)
  have hid (A : TopCat.{u}) : IsWeakEquivalence (𝟙 A : A ⟶ A).hom :=
    weakEquivalence_iso (Iso.refl A)
  have hw : IsWeakEquivalence φ.hom := by
    apply (weakEquivalence_iff_hasRelativeCubeLifting _).2
    apply Topology.PathPullback.map_hasRelativeCubeLifting
    · exact (weakEquivalence_iff_hasRelativeCubeLifting _).1 (twoTrailingChart_weakEquivalence X hX n)
    · exact (weakEquivalence_iff_hasRelativeCubeLifting _).1 (hid _)
    · exact (weakEquivalence_iff_hasRelativeCubeLifting _).1 (hid _)
  let : CompactlyGeneratedSpace R := Topology.compactlyGeneratedKification _
  have heq : (translationInput X b).app (op ⦋n⦌) = φ ≫ productFiberProjection (R := R) b := by
    ext x
    rfl
  rw [heq]
  exact weakEquivalence_comp φ (productFiberProjection (R := R) b)
    hw (productFiberProjection_weakEquivalence b)

theorem input_weakEquivalence :
    CoherentBarRightTranslationSpec.translationInputWeakEquivalence.{u} := by
  intro X hX b n
  change IsWeakEquivalence ((translationInput X b).app (op n.unop)).hom
  cases n.unop
  exact input_weakEquivalence_at X hX b _

theorem isSegal : CoherentBarRightTranslationSpec.translationSegal.{u} := by
  intro X hX b n
  let R := regularCoherentLeftModule X
  let a := R.augmentation.app (op ⦋n⦌) ≫ segalMap X n
  let v := R.vertex (Fin.last n)
  let c := moduleChart a v
  have hc : IsWeakEquivalence c.hom := by
    apply moduleChart_weakEquivalence
    have he : R.spineChart n = lift a v := by
      unfold BarModuleDiagram.spineChart BarModuleDiagram.chart
      rw [lift_whiskerRight]
      rfl
    rw [← he]
    exact Topology.regularCoherentLeftModule_segal X hX n
  let q := realizedBarPowerComparison X n
  let : IsIso q := Topology.realizedBarPowerComparison_isIso X n
  let Q := kProdMap q (𝟙 (kRealization.obj R.space))
  have hQ : IsWeakEquivalence Q.hom :=
    kProdMap_weakEquivalence _ _ (weakEquivalence_iso (asIso q)) (weakEquivalence_iso (Iso.refl _))
  let f := translationInput X b
  let g := kProdMap (𝟙 (realizedBarPower X n)) (f.app (op ⦋0⦌))
  have hg : IsWeakEquivalence g.hom :=
    kProdMap_weakEquivalence _ _ (weakEquivalence_iso (Iso.refl _))
      (input_weakEquivalence X hX b (op ⦋0⦌))
  apply weakEquivalence_of_comp _ g.hom hg
  change IsWeakEquivalence (translationSpineChart X b n ≫ g).hom
  have he : translationSpineChart X b n ≫ g = f.app (op ⦋n⦌) ≫ c ≫ Q := by
    ext x
    apply Prod.ext
    · change (realizedBarSegalMap X n) ((R.realizedAugmentation.app (op ⦋n⦌))
          (f.app (op ⦋n⦌) x)) = q (kRealization.map a (f.app (op ⦋n⦌) x))
      dsimp only [a, realizedBarSegalMap, BarModuleDiagram.realizedAugmentation,
        Functor.whiskerRight_app]
      rw [kRealization.map_comp]
      rfl
    · exact congrArg (fun h ↦ h x)
        (f.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op)
  rw [he]
  exact weakEquivalence_comp _ _ (input_weakEquivalence X hX b (op ⦋n⦌))
    (weakEquivalence_comp _ _ hc hQ)

theorem zero_faces : CoherentBarRightTranslationSpec.translationZeroFaces.{u} := by
  intro X b
  have h₂ : includeBeforeLast ⦋1⦌ = SimplexCategory.δ (2 : Fin 3) := by decide
  have h₁ : mergeLast ⦋0⦌ = SimplexCategory.δ (1 : Fin 3) := by decide
  have h₀ : finalEdge ⦋0⦌ = SimplexCategory.δ (0 : Fin 3) := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [← h₂]
    rfl
  · rw [← h₁]
    rfl
  · rw [← h₀]
    let F := paths (translationLabel X (op ⦋0⦌)) (pointMap b)
    exact ⟨{
      toContinuousMap := ⟨fun p ↦ F p.2 p.1, ContinuousEval.continuous_eval.comp
        ((F.continuous.comp continuous_snd).prodMk continuous_fst)⟩
      map_zero_left := fun p ↦ p.property.1
      map_one_left := fun p ↦ p.property.2 }⟩

abbrev simplicialTranslation := @CoherentBarRightTranslationSpec.simplicialTranslation
abbrev simplicialProjection := @CoherentBarRightTranslationSpec.simplicialProjection
abbrev simplicialInput := @CoherentBarRightTranslationSpec.simplicialInput
abbrev simplicialOutput := @CoherentBarRightTranslationSpec.simplicialOutput
abbrev simplicialComparison := @CoherentBarRightTranslationSpec.simplicialComparison

theorem simplicialComparison_projection :
    CoherentBarRightTranslationSpec.simplicialComparisonProjection.{u} := by
  intro X b
  ext n z : 2
  let S := (simplicialTranslation X b).rows.obj n
  let A := (rightTranslationRows X).obj n
  let P := (translationRows X b).obj n
  let p : P ⟶ SSet.toTop.obj A := (ordinaryProjection X b).app n
  let s : S ⟶ A := (simplicialProjection X b).app n
  let τ : S ⟶ TopCat.toSSet.obj P := (singularProjection X b).app n
  have h : s ≫ sSetTopAdj.unit.app A = τ ≫ TopCat.toSSet.map p :=
    congrArg (fun f ↦ f.app n) (pullback.condition
      (f := Functor.whiskerLeft (rightTranslationRows X) sSetTopAdj.unit)
      (g := Functor.whiskerRight (ordinaryProjection X b) TopCat.toSSet))
  have he : (SSet.toTop.map τ ≫ sSetTopAdj.counit.app P) ≫ p = SSet.toTop.map s := by
    have hn : SSet.toTop.map (TopCat.toSSet.map p) ≫ sSetTopAdj.counit.app (SSet.toTop.obj A) =
        sSetTopAdj.counit.app P ≫ p :=
      sSetTopAdj.counit.naturality p
    rw [Category.assoc, ← hn, ← Functor.map_comp_assoc,
      ← h, Functor.map_comp, Category.assoc, Adjunction.left_triangle_components, Category.comp_id]
  exact congrArg (fun f : SSet.toTop.obj S ⟶ SSet.toTop.obj A ↦ f z) he

theorem simplicial_zero_faces : CoherentBarRightTranslationSpec.simplicialZeroFaces.{u} := by
  intro X b
  have h₂ : includeBeforeLast ⦋1⦌ = SimplexCategory.δ (2 : Fin 3) := by decide
  have h₁ : mergeLast ⦋0⦌ = SimplexCategory.δ (1 : Fin 3) := by decide
  let n₀ := op ⦋0⦌
  let p := kRealization.map ((simplicialProjection X b).app n₀)
  refine ⟨?_, ?_, ?_⟩
  · rw [← h₂]
    exact kRealization.map_comp _ _
  · rw [← h₁]
    exact kRealization.map_comp _ _
  · obtain ⟨_, _, ⟨H⟩⟩ := zero_faces X b
    let c := (simplicialComparison X b).app n₀
    have h := congrArg (fun f ↦ f.app n₀) (simplicialComparison_projection X b)
    change c ≫ (translationProjection X b).app n₀ = p at h
    change Nonempty (ContinuousMap.Homotopy
      (p ≫ kRealization.map (X.rows.map (SimplexCategory.δ (0 : Fin 3)).op)).hom
      (ContinuousMap.const _ b))
    rw [← h, Category.assoc]
    exact ⟨H.compContinuousMap c.hom⟩

theorem simplicialInput_weakEquivalence_of_comparison
    (hcompare : CoherentBarRightTranslationSpec.simplicialComparisonWeakEquivalence.{u}) :
    CoherentBarRightTranslationSpec.simplicialInputWeakEquivalence.{u} := by
  intro X hX b n
  let a := (simplicialInput X b).map.app n
  have he : kRealization.map a =
      (simplicialComparison X b).app n ≫ (translationInput X b).app n := by
    have h := congrArg (fun f ↦ f.app n) (simplicialComparison_projection X b)
    change kRealization.map ((simplicialProjection X b).app n ≫ (rightTranslationInput X).app n) =
      (simplicialComparison X b).app n ≫
        (translationProjection X b).app n ≫ kRealization.map ((rightTranslationInput X).app n)
    change (simplicialComparison X b).app n ≫ (translationProjection X b).app n =
      kRealization.map ((simplicialProjection X b).app n) at h
    let l := kRealization.map ((rightTranslationInput X).app n)
    calc
      _ = kRealization.map ((simplicialProjection X b).app n) ≫ l := kRealization.map_comp _ _
      _ = ((simplicialComparison X b).app n ≫ (translationProjection X b).app n) ≫ l :=
        congrArg (fun f ↦ f ≫ l) h.symm
      _ = _ := Category.assoc _ _ _
  let A := (simplicialTranslation X b).rows.obj n
  let B := (regularCoherentLeftModule X).rows.obj n
  have ht : SSet.toTop.map a =
      (realizationIso A).inv ≫ kRealization.map a ≫ (realizationIso B).hom := by
    ext x
    rfl
  change IsWeakEquivalence (SSet.toTop.map a).hom
  rw [ht, he, Category.assoc]
  exact weakEquivalence_comp _ _ (weakEquivalence_iso (realizationIso A).symm)
    (weakEquivalence_comp _ _ (hcompare X hX b n)
      (weakEquivalence_comp _ _ (input_weakEquivalence X hX b n) (weakEquivalence_iso (realizationIso B))))

theorem simplicialSegal_of_input
    (hin : CoherentBarRightTranslationSpec.simplicialInputWeakEquivalence.{u}) :
    CoherentBarRightTranslationSpec.simplicialSegal.{u} := by
  intro X hX b n
  let P := simplicialTranslation X b
  let R := regularCoherentLeftModule X
  let f := simplicialInput X b
  let q := (𝟙 (segalTarget X n)) ⊗ₘ f.map.app (op ⦋0⦌)
  have hq : IsWeakEquivalence (SSet.toTop.map q).hom :=
    realizedTensor_weakEquivalence _ _ (realizedIso_weakEquivalence _) (hin X hX b (op ⦋0⦌))
  have he : P.spineChart n ≫ q = f.map.app (op ⦋n⦌) ≫ R.spineChart n := by
    dsimp only [q, BarModuleDiagram.spineChart, BarModuleDiagram.chart]
    simp only [lift_whiskerRight, lift_map, Category.comp_id]
    rw [comp_lift, ← Category.assoc]
    have ha := f.app_over (op ⦋n⦌)
    change f.map.app (op ⦋n⦌) ≫ R.augmentation.app (op ⦋n⦌) =
      P.augmentation.app (op ⦋n⦌) ≫ 𝟙 _ at ha
    simp only [Category.comp_id] at ha
    rw [ha]
    congr 1
    exact (f.app_vertex (BarSide.left.input ⦋n⦌)).symm
  apply weakEquivalence_of_comp _ (SSet.toTop.map q).hom hq
  rw [← TopCat.hom_comp, ← Functor.map_comp]
  change IsWeakEquivalence (SSet.toTop.map (P.spineChart n ≫ q)).hom
  rw [he]
  exact realizedComp_weakEquivalence _ _ (hin X hX b (op ⦋n⦌))
    (Topology.regularCoherentLeftModule_segal X hX n)

section ComparisonWithSingularPathPullback

open SingularPathPullbackSpec (adjointMap endingPaths endingPathsStart realizedPath)

private abbrev topologicalFiber {K Z : TopCat.{u}} (f : K ⟶ Z) (z : Z) :=
  TopCat.of (TopologyModelSpec.HomotopyFiber f.hom z)

variable {Y Y' Z : TopCat.{u}}

private abbrev basedPullback (f : Y ⟶ Z) (z : Z) := PathPullbackSpec.space f (pointMap z)

private def basedPullbackPath (f : Y ⟶ Z) (z : Z) :
    basedPullback f z ⟶ endingPaths z :=
  @TopCat.ofHom _ _ (basedPullback f z).str (endingPaths z).str
    ⟨fun p ↦ ⟨p.val.2.2, p.property.2⟩, (paths f (pointMap z)).continuous.subtype_mk _⟩

private abbrev basedPullbackSource (f : Y ⟶ Z) (z : Z) (e : Y ≅ Y') :
    basedPullback f z ⟶ Y' := @TopCat.ofHom _ _ (basedPullback f z).str Y.str
      (first f (pointMap z)) ≫ e.hom

private theorem basedPullback_comm (f : Y ⟶ Z) (z : Z) (e : Y ≅ Y') :
    basedPullbackSource f z e ≫ (e.inv ≫ f) =
      basedPullbackPath f z ≫ endingPathsStart z := by
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact TopCat.ext (fun x ↦ x.property.1.symm)

private def basedPullbackLift {U : TopCat.{u}} [CompactlyGeneratedSpace U]
    (f : Y ⟶ Z) (z : Z) (e : Y ≅ Y')
    (a : U ⟶ Y') (b : U ⟶ endingPaths z)
    (h : a ≫ e.inv ≫ f = b ≫ endingPathsStart z) :
    U ⟶ basedPullback f z := by
  let a' := a ≫ e.inv
  let raw : C(U, PathPullbackSpec.subspace f (pointMap z)) :=
    ⟨fun x ↦ ⟨(a' x, PUnit.unit, (b x).val),
        (congrArg (fun g ↦ g x) h).symm, (b x).property⟩,
      (a'.hom.continuous.prodMk (continuous_const.prodMk
        (continuous_subtype_val.comp b.hom.continuous))).subtype_mk _⟩
  exact @TopCat.ofHom _ _ U.str (basedPullback f z).str
    ⟨raw, continuous_into_kification raw.continuous⟩

private theorem basedPullbackLift_source {U : TopCat.{u}} [CompactlyGeneratedSpace U]
    (f : Y ⟶ Z) (z : Z) (e : Y ≅ Y')
    (a : U ⟶ Y') (b : U ⟶ endingPaths z)
    (h : a ≫ e.inv ≫ f = b ≫ endingPathsStart z) :
    basedPullbackLift f z e a b h ≫ basedPullbackSource f z e = a := by
  apply TopCat.ext
  intro x
  change e.hom (e.inv (a x)) = a x
  exact e.inv_hom_id_apply _

private theorem basedPullbackLift_path {U : TopCat.{u}} [CompactlyGeneratedSpace U]
    (f : Y ⟶ Z) (z : Z) (e : Y ≅ Y')
    (a : U ⟶ Y') (b : U ⟶ endingPaths z)
    (h : a ≫ e.inv ≫ f = b ≫ endingPathsStart z) :
    basedPullbackLift f z e a b h ≫ basedPullbackPath f z = b := by
  ext x
  rfl

private theorem basedPullback_hom_ext {U : TopCat.{u}}
    (f : Y ⟶ Z) (z : Z) (e : Y ≅ Y')
    (a b : U ⟶ basedPullback f z)
    (hy : a ≫ basedPullbackSource f z e = b ≫ basedPullbackSource f z e)
    (hp : a ≫ basedPullbackPath f z = b ≫ basedPullbackPath f z) : a = b := by
  apply TopCat.ext
  intro x
  have h₁ : (a x).val.1 = (b x).val.1 :=
    (TopCat.homeoOfIso e).injective (congrArg (fun g ↦ g x) hy)
  have h₂ : (a x).val.2.2 = (b x).val.2.2 :=
    congrArg (fun g ↦ (g x).val) hp
  exact Subtype.ext (Prod.ext h₁ (Prod.ext (Subsingleton.elim _ _) h₂))

private theorem singular_basedPullback_isPullback (f : Y ⟶ Z) (z : Z) (e : Y ≅ Y') :
    IsPullback (TopCat.toSSet.map (basedPullbackSource f z e))
      (TopCat.toSSet.map (basedPullbackPath f z))
      (TopCat.toSSet.map (e.inv ≫ f)) (TopCat.toSSet.map (endingPathsStart z)) := by
  let G := TopCat.toSSet.{u}
  let F := SSet.toTop.{u}
  let p := basedPullbackSource f z e
  let q := basedPullbackPath f z
  let k := e.inv ≫ f
  let v := endingPathsStart z
  have square : CommSq (G.map p) (G.map q) (G.map k) (G.map v) :=
    ⟨by rw [← G.map_comp, ← G.map_comp, basedPullback_comm]⟩
  let adj (U : SSet.{u}) (V : TopCat.{u}) := sSetTopAdj.homEquiv U V
  let topLift (s : PullbackCone (G.map k) (G.map v)) : F.obj s.pt ⟶ basedPullback f z := by
    let : CompactlyGeneratedSpace (F.obj s.pt) := Topology.compactlyGeneratedRealization s.pt
    refine basedPullbackLift f z e ((adj _ _).symm s.fst) ((adj _ _).symm s.snd) ?_
    apply (adj _ _).injective
    simpa only [adj, sSetTopAdj.homEquiv_naturality_right, Equiv.apply_symm_apply] using s.condition
  have hp (s : PullbackCone (G.map k) (G.map v)) :
      topLift s ≫ p = (adj _ _).symm s.fst := by
    apply basedPullbackLift_source
  have hq (s : PullbackCone (G.map k) (G.map v)) :
      topLift s ≫ q = (adj _ _).symm s.snd := by
    apply basedPullbackLift_path
  refine IsPullback.of_isLimit' square
    (PullbackCone.IsLimit.mk _ (fun s ↦ adj _ _ (topLift s)) ?_ ?_ ?_)
  · intro s
    change adj _ _ (topLift s) ≫ G.map p = s.fst
    rw [← sSetTopAdj.homEquiv_naturality_right, hp, Equiv.apply_symm_apply]
  · intro s
    change adj _ _ (topLift s) ≫ G.map q = s.snd
    rw [← sSetTopAdj.homEquiv_naturality_right, hq, Equiv.apply_symm_apply]
  · intro s m hm₁ hm₂
    apply (adj _ _).symm.injective
    rw [Equiv.symm_apply_apply]
    apply basedPullback_hom_ext f z e
    · rw [hp]
      exact (sSetTopAdj.homEquiv_naturality_right_symm m p).symm.trans
        (congrArg (adj _ _).symm hm₁)
    · rw [hq]
      exact (sSetTopAdj.homEquiv_naturality_right_symm m q).symm.trans
        (congrArg (adj _ _).symm hm₂)

private def ordinaryPathFiberIso (f : Y ⟶ Z) (z : Z) (e : Y ≅ Y') :
    PathPullbackSpec.subspace f (pointMap z) ≅ topologicalFiber (e.inv ≫ f) z :=
  TopCat.isoOfHomeo
    { toEquiv :=
        { toFun := fun p ↦ ⟨(e.hom p.val.1, p.val.2.2),
            p.property.1.trans (congrArg (fun x ↦ f x) (e.hom_inv_id_apply _)).symm,
            p.property.2⟩
          invFun := fun p ↦ ⟨(e.inv p.val.1, PUnit.unit, p.val.2), p.property.1, p.property.2⟩
          left_inv := fun p ↦ Subtype.ext (Prod.ext (e.hom_inv_id_apply p.val.1)
            (Prod.ext (Subsingleton.elim _ _) rfl))
          right_inv := fun p ↦ Subtype.ext (Prod.ext (e.inv_hom_id_apply p.val.1) rfl) }
      continuous_toFun := ((e.hom.hom.continuous.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)).comp continuous_subtype_val |>.subtype_mk _
      continuous_invFun := ((e.inv.hom.continuous.comp continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd)).comp continuous_subtype_val |>.subtype_mk _ }

private abbrev basedPullbackForget (f : Y ⟶ Z) (z : Z) (e : Y ≅ Y') :
    basedPullback f z ⟶ topologicalFiber (e.inv ≫ f) z :=
  kifyForget.app (PathPullbackSpec.subspace f (pointMap z)) ≫ (ordinaryPathFiberIso f z e).hom

private theorem coarsening_weakEquivalence (T : TopCat.{u}) :
    IsWeakEquivalence (kifyForget.app T).hom := by
  apply (weakEquivalence_iff_hasRelativeCubeLifting _).2
  intro n u v huv
  let w : C(UnitCube n, kification T) :=
    @ContinuousMap.mk _ _ _ (kification T).str v (continuous_kification_of_small_compact v)
  have hw : (kifyForget.app T).hom.comp w = v := by ext x; rfl
  exact ⟨w, fun x ↦ (huv x).symm, by rw [hw]; exact ⟨ContinuousMap.HomotopyRel.refl _ _⟩⟩

private theorem basedPullbackForget_weakEquivalence (f : Y ⟶ Z) (z : Z) (e : Y ≅ Y') :
    IsWeakEquivalence (basedPullbackForget f z e).hom :=
  weakEquivalence_comp _ _ (coarsening_weakEquivalence _)
    (weakEquivalence_iso (ordinaryPathFiberIso f z e))

private abbrev twiceShifted (X : ReducedSimplicialBar.{u}) (n : SimplexCategoryᵒᵖ) :=
  (rightTranslationRows X).obj n

private abbrev fixedLabelOrdinary (X : ReducedSimplicialBar.{u}) (n : SimplexCategoryᵒᵖ) :
    SSet.toTop.obj (twiceShifted X n) ⟶ monoidSpace X :=
  (realizationIso (twiceShifted X n)).inv ≫ translationLabel X n

private theorem ordinaryProjection_app_eq (X : ReducedSimplicialBar.{u}) (z : monoidSpace X)
    (n : SimplexCategoryᵒᵖ) :
    (ordinaryProjection X z).app n = basedPullbackSource (translationLabel X n) z
      (realizationIso (twiceShifted X n)) := by
  ext p
  rfl

private theorem translationRow_isPathPullback (X : ReducedSimplicialBar.{u}) (z : monoidSpace X)
    (n : SimplexCategoryᵒᵖ) :
    IsPullback ((simplicialProjection X z).app n)
      ((singularProjection X z).app n ≫ TopCat.toSSet.map (basedPullbackPath (translationLabel X n) z))
      (adjointMap (fixedLabelOrdinary X n)) (TopCat.toSSet.map (endingPathsStart z)) := by
  let A := twiceShifted X n
  let e := realizationIso A
  let f := translationLabel X n
  let F := Functor.whiskerLeft (rightTranslationRows X) sSetTopAdj.unit
  let G := Functor.whiskerRight (ordinaryProjection X z) TopCat.toSSet
  have h₁ : IsPullback ((simplicialProjection X z).app n) ((singularProjection X z).app n)
      (sSetTopAdj.unit.app A) (TopCat.toSSet.map ((ordinaryProjection X z).app n)) :=
    ((evaluation _ _).obj n).map_isPullback (IsPullback.of_hasPullback F G)
  have h₂ := singular_basedPullback_isPullback f z e
  rw [ordinaryProjection_app_eq] at h₁
  have h := (h₁.flip.paste_horiz h₂.flip).flip
  change IsPullback ((simplicialProjection X z).app n) _
    (sSetTopAdj.unit.app A ≫ TopCat.toSSet.map (fixedLabelOrdinary X n)) _ at h
  exact (show adjointMap (fixedLabelOrdinary X n) =
    sSetTopAdj.unit.app A ≫ TopCat.toSSet.map (fixedLabelOrdinary X n) from
    sSetTopAdj.homEquiv_unit _ _ _).symm ▸ h

/-- Each simplicial row realizes to its topological path pullback by the comparison
that preserves the realized simplex and evaluates the singular path. -/
theorem simplicialComparison_weakEquivalence :
    CoherentBarRightTranslationSpec.simplicialComparisonWeakEquivalence.{u} := by
  intro X _ z n
  let A := twiceShifted X n
  let S := (simplicialTranslation X z).rows.obj n
  let f := translationLabel X n
  let e := realizationIso A
  let f' := fixedLabelOrdinary X n
  let i := (translationRow_isPathPullback X z n).isoPullback
  let P := (translationRows X z).obj n
  let mapPath : P ⟶ endingPaths z := basedPullbackPath f z
  let compare := (simplicialComparison X z).app n
  let actual := TopCat.ofHom (SingularPathPullbackSpec.comparison f' z)
  let forget := basedPullbackForget f z e
  let j := (realizationIso S).hom
  have hEq : compare ≫ forget = j ≫ SSet.toTop.map i.hom ≫ actual := by
    apply TopCat.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · have he := congrArg (fun p ↦ p.app n) (simplicialComparison_projection X z)
      have hi : i.hom ≫ pullback.fst _ _ = (simplicialProjection X z).app n :=
        (translationRow_isPathPullback X z n).isoPullback_hom_fst
      have hi' := congrArg (fun u ↦ SSet.toTop.map u x) hi
      rw [SSet.toTop.map_comp, TopCat.comp_app] at hi'
      exact (congrArg (fun m ↦ m x) he).trans hi'.symm
    · have hi : i.hom ≫ pullback.snd _ _ =
          (singularProjection X z).app n ≫ TopCat.toSSet.map mapPath :=
        (translationRow_isPathPullback X z n).isoPullback_hom_snd
      have hi' : SSet.toTop.map i.hom ≫ realizedPath f' z =
          SSet.toTop.map ((singularProjection X z).app n) ≫ sSetTopAdj.counit.app P ≫ mapPath := by
        have hn := sSetTopAdj.counit.naturality mapPath
        change SSet.toTop.map (TopCat.toSSet.map mapPath) ≫ sSetTopAdj.counit.app (endingPaths z) =
          sSetTopAdj.counit.app P ≫ mapPath at hn
        rw [realizedPath, ← SSet.toTop.map_comp_assoc]
        change SSet.toTop.map (i.hom ≫ pullback.snd _ _) ≫ _ = _
        rw [hi, SSet.toTop.map_comp, Category.assoc, hn]
      exact (congrArg (fun g : SSet.toTop.obj S ⟶ endingPaths z ↦ (g x).val) hi').symm
  apply weakEquivalence_of_comp compare.hom forget.hom (basedPullbackForget_weakEquivalence f z e)
  change IsWeakEquivalence (compare ≫ forget).hom
  rw [hEq]
  exact weakEquivalence_comp _ _ (weakEquivalence_iso (realizationIso S))
    (weakEquivalence_comp _ _ (realizedIso_weakEquivalence i.hom)
      (Homotopy.SingularPathPullback.comparison_weakEquivalence f' z))

theorem simplicialInput_weakEquivalence :
    CoherentBarRightTranslationSpec.simplicialInputWeakEquivalence.{u} :=
  simplicialInput_weakEquivalence_of_comparison simplicialComparison_weakEquivalence

theorem simplicial_isSegal : CoherentBarRightTranslationSpec.simplicialSegal.{u} :=
  simplicialSegal_of_input simplicialInput_weakEquivalence

end ComparisonWithSingularPathPullback

section RealizationEqualizer

open private Barycentric Positive InteriorRepresentative interiorRealizationEquiv
  InteriorRepresentative.mk realizationChart realizationChart_naturality realizationChart_map
  positive_map_of_epi
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem map_barycentric_weights_strict {m n : SimplexCategory}
    (a b : m ⟶ n) (t : Barycentric m) (ht : Positive t)
    (h : t.map a = t.map b) : a = b := by
  classical
  have hsum (k : Fin (n.len + 1)) :
      ∑ j ∈ Finset.univ.filter (fun j ↦ a.toOrderHom j ≤ k), t.weights j =
        ∑ j ∈ Finset.univ.filter (fun j ↦ b.toOrderHom j ≤ k), t.weights j := by
    have hcum (c : m ⟶ n) :
        (t.map c).weights.sum (fun j r ↦ if j ≤ k then r else 0) =
          ∑ j ∈ Finset.univ.filter (fun j ↦ c.toOrderHom j ≤ k), t.weights j := by
      rw [StdSimplex.weights_map, Finsupp.sum_mapDomain_index]
      · rw [Finsupp.sum, Finset.sum_filter]
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro i _ hi
        have hi' := Finsupp.notMem_support_iff.mp hi
        simp [hi']
      · intro i
        split <;> rfl
      · intro i x y
        by_cases hi : i ≤ k <;> simp [hi]
    rw [← hcum a, ← hcum b, h]
  have hle (a b : m ⟶ n)
      (hs : ∀ k : Fin (n.len + 1),
        ∑ j ∈ Finset.univ.filter (fun j ↦ a.toOrderHom j ≤ k), t.weights j =
          ∑ j ∈ Finset.univ.filter (fun j ↦ b.toOrderHom j ≤ k), t.weights j)
      (i : Fin (m.len + 1)) : b.toOrderHom i ≤ a.toOrderHom i → a.toOrderHom i ≤ b.toOrderHom i := by
    intro hle
    by_contra! hlt
    let k := b.toOrderHom i
    have hsub : Finset.univ.filter (fun j ↦ a.toOrderHom j ≤ k) ⊆
        Finset.univ.filter (fun j ↦ b.toOrderHom j ≤ k) := by
      intro j hj
      have hja : a.toOrderHom j ≤ k := (Finset.mem_filter.mp hj).2
      have hji : j ≤ i := by
        by_contra! hij
        exact (not_le.mpr hlt) ((a.toOrderHom.monotone hij.le).trans hja)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.toOrderHom.monotone hji⟩
    have hiB : i ∈ Finset.univ.filter (fun j ↦ b.toOrderHom j ≤ k) := by simp [k]
    have hiA : i ∉ Finset.univ.filter (fun j ↦ a.toOrderHom j ≤ k) := by
      simp [k, not_le.mpr hlt]
    exact (ne_of_lt (Finset.sum_lt_sum_of_subset hsub hiB hiA (ht i)
      (fun j _ _ ↦ (ht j).le))) (hs k)
  ext i : 3
  rcases le_total (b.toOrderHom i) (a.toOrderHom i) with hi | hi
  · exact le_antisymm (hle a b hsum i hi) hi
  · exact le_antisymm hi (hle b a (fun k ↦ (hsum k).symm) i hi)

/-- An equality on the interior of a realized simplex is already an equality
of its image simplices. Flat parts of a simplex operator are determined by
the cumulative positive barycentric weights. -/
private theorem realized_positive_chart_eq {A B : SSet.{u}}
    (f g : A ⟶ B) {n : SimplexCategory} (x : A.obj (op n))
    (t : Barycentric n) (ht : Positive t)
    (h : Topology.realization.map f (realizationChart x t) =
      Topology.realization.map g (realizationChart x t)) :
    f.app (op n) x = g.app (op n) x := by
  obtain ⟨d, a, ha, y, hy⟩ := B.exists_nonDegenerate (f.app (op n) x)
  obtain ⟨e, b, hb, z, hz⟩ := B.exists_nonDegenerate (g.app (op n) x)
  rw [realizationChart_naturality, realizationChart_naturality, hy, hz,
    realizationChart_map, realizationChart_map] at h
  have hpq : InteriorRepresentative.mk d y (t.map a) (positive_map_of_epi a ht) =
      InteriorRepresentative.mk e z (t.map b) (positive_map_of_epi b ht) :=
    (interiorRealizationEquiv B).injective h
  have hdim : d = e := congrArg InteriorRepresentative.dim hpq
  subst e
  injection hpq with _ hyz hpts
  rw [hy, hz, map_barycentric_weights_strict a b t ht hpts, hyz]

/-- The subcomplex of simplices on which two maps agree. -/
def equalizerSubcomplex {A B : SSet.{u}} (f g : A ⟶ B) : A.Subcomplex where
  obj m := {x | f.app m x = g.app m x}
  map {m n} a x hx := by
    change f.app n (A.map a x) = g.app n (A.map a x)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, f.naturality,
      g.naturality, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact congrArg (B.map a) hx

/-- Realization identifies the simplicial equalizer with the actual
equalizer as a subspace. -/
theorem realization_equalizer_range {A B : SSet.{u}} (f g : A ⟶ B) :
    Set.range (Topology.realization.map (equalizerSubcomplex f g).ι) =
      {x | Topology.realization.map f x = Topology.realization.map g x} := by
  ext x
  constructor
  · rintro ⟨x, rfl⟩
    have he : (equalizerSubcomplex f g).ι ≫ f = (equalizerSubcomplex f g).ι ≫ g := by
      apply NatTrans.ext
      funext n
      exact ConcreteCategory.hom_ext _ _ (fun z ↦ z.property)
    change _ = _
    rw [← TopCat.comp_app, ← TopCat.comp_app, ← Functor.map_comp, ← Functor.map_comp, he]
  · intro h
    obtain ⟨⟨d, y, t, ht⟩, rfl⟩ := (interiorRealizationEquiv A).surjective x
    have hc := realized_positive_chart_eq f g y.val t ht h
    refine ⟨realizationChart (X := ↑(equalizerSubcomplex f g)) ⟨y.val, hc⟩ t, ?_⟩
    rw [realizationChart_naturality]
    rfl

/-- Realization of the pointwise simplicial pullback as the closed subspace
of pairs in the compactly generated realized product with equal images. -/
theorem realization_pullback_subspace {A B C : SSet.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    ∃ e : kRealization.obj (↑(equalizerSubcomplex
          (fst A B ≫ f) (snd A B ≫ g)) : SSet) ≃ₜ
        {p : kProd (kRealization.obj A) (kRealization.obj B) //
          kRealization.map f p.1 = kRealization.map g p.2},
      ∀ z, (e z).val =
        (kRealization.map ((equalizerSubcomplex (fst A B ≫ f) (snd A B ≫ g)).ι ≫ fst A B) z,
         kRealization.map ((equalizerSubcomplex (fst A B ≫ f) (snd A B ≫ g)).ι ≫ snd A B) z) := by
  let E := equalizerSubcomplex (fst A B ≫ f) (snd A B ≫ g)
  obtain ⟨e, he⟩ := kRealizationProduct A B
  let u : kRealization.obj (↑E : SSet) ⟶ kProd (kRealization.obj A) (kRealization.obj B) :=
    (realizationIso (↑E : SSet)).hom ≫ SSet.toTop.map E.ι ≫ (realizationIso (A ⊗ B)).inv ≫ e.hom
  have h₁ : _root_.Topology.IsEmbedding u := by
    change _root_.Topology.IsEmbedding ((TopCat.homeoOfIso e) ∘
      (TopCat.homeoOfIso (realizationIso (A ⊗ B)).symm) ∘ (SSet.toTop.map E.ι) ∘
      (TopCat.homeoOfIso (realizationIso (↑E : SSet))))
    exact (TopCat.homeoOfIso e).isEmbedding.comp
      ((TopCat.homeoOfIso (realizationIso (A ⊗ B)).symm).isEmbedding.comp
        ((Topology.realizationSubcomplexClosedEmbedding E).isEmbedding.comp
          (TopCat.homeoOfIso (realizationIso (↑E : SSet))).isEmbedding))
  have h₂ : Set.range u = {p | kRealization.map f p.1 = kRealization.map g p.2} := by
    ext q
    obtain ⟨z, rfl⟩ := (TopCat.homeoOfIso e).surjective q
    change (∃ w, e.hom (kRealization.map E.ι w) = e.hom z) ↔ _
    have heInj : Function.Injective (e.hom : kRealization.obj (A ⊗ B) →
        kProd (kRealization.obj A) (kRealization.obj B)) := (TopCat.homeoOfIso e).injective
    simp only [heInj.eq_iff]
    change z ∈ Set.range (SSet.toTop.map E.ι) ↔ _
    rw [realization_equalizer_range]
    change (SSet.toTop.map (fst A B ≫ f) z = SSet.toTop.map (snd A B ≫ g) z) ↔
      kRealization.map f (e.hom z).1 = kRealization.map g (e.hom z).2
    rw [he, SSet.toTop.map_comp, SSet.toTop.map_comp]
    rfl
  let h : kRealization.obj (↑E : SSet) ≃ₜ Set.range u := h₁.toHomeomorph
  exact ⟨h.trans (Homeomorph.setCongr h₂), fun z ↦ by
    change e.hom (kRealization.map E.ι z) = _
    rw [he, kRealization.map_comp, kRealization.map_comp]
    rfl⟩

end RealizationEqualizer

end KTheoryFoundations.CoherentBarRightTranslation
