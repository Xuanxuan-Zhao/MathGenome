import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.BarTranslationHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentBarRightTranslation
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentBarModuleTelescope
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.PontryaginHomologyProducts
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory Opposite CartesianMonoidalCategory MonoidalCategory
open scoped Simplicial Topology DirectSum unitInterval

universe u

namespace KTheoryFoundations.BarTranslationHomology

set_option backward.isDefEq.respectTransparency false

open ReducedBarSpec
open CoherentBarRightTranslationSpec (simplicialProjection simplicialTranslation simplicialInput simplicialOutput)
open CoherentBarModuleTelescopeSpec (zeroSpace zeroMap firstFiber fiberVertex)
open PontryaginHomologySpec
open DerivedBarSegalComparisonSpec (kRealization)
open TopologyModelSpec (integralHomology fiberProjection)
open P202Specs.AlexanderWhitney (productSpace)

open private Hmap_comp_apply homologyMap_eq_of_homotopic regrade_Hmap of_regrade
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.PontryaginHomologyProducts

private abbrev firstEdge (X : ReducedSimplicialBar.{u}) : row X 2 ⟶ monoidSpace X :=
  kRealization.map (X.rows.map (SimplexCategory.δ (2 : Fin 3)).op)

private abbrev secondEdge (X : ReducedSimplicialBar.{u}) : row X 2 ⟶ monoidSpace X :=
  kRealization.map (X.rows.map (SimplexCategory.δ (0 : Fin 3)).op)

private theorem productInput_apply (X : ReducedSimplicialBar.{u}) (x : row X 2) :
    productInput X x = (firstEdge X x, secondEdge X x) := by
  have h₀ : SimplexCategory.mkOfSucc (0 : Fin 2) = SimplexCategory.δ (2 : Fin 3) := by decide
  have h₁ : SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ (0 : Fin 3) := by decide
  change (kRealization.map (X.rows.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op) x,
    kRealization.map (X.rows.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op) x) = _
  rw [h₀, h₁]
  rfl

theorem rightTranslation : BarTranslationHomologySpec.rightTranslation.{u} := by
  intro X _ r hr
  let : DirectSum.GRing (H (monoidSpace X)) := r
  intro m n a
  let p : zeroSpace (simplicialTranslation X m) ⟶ row X 2 :=
    kRealization.map ((simplicialProjection X m).app (op ⦋0⦌))
  obtain ⟨hin, hout, ⟨h⟩⟩ := CoherentBarRightTranslation.simplicial_zero_faces X m
  change zeroMap (simplicialInput X m) = p ≫ firstEdge X at hin
  change zeroMap (simplicialOutput X m) = p ≫ productOutput X at hout
  have hs : (p ≫ productInput X).hom.Homotopic
      ((p ≫ firstEdge X) ≫ sliceRight m).hom := by
    refine ⟨{
      toContinuousMap := ⟨fun z ↦ ((p ≫ firstEdge X) z.2, h z),
        ((p ≫ firstEdge X).hom.continuous.comp continuous_snd).prodMk h.continuous⟩
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro z
      change ((firstEdge X) (p z), h (0, z)) = productInput X (p z)
      rw [productInput_apply]
      exact Prod.ext rfl (h.apply_zero z)
    · intro z
      exact Prod.ext rfl (h.apply_one z)
  have hc : Hmap (productInput X) n (Hmap p n a) =
      cross n 0 (Hmap (zeroMap (simplicialInput X m)) n a) (pointClass _ m) := by
    rw [← Hmap_comp_apply, homologyMap_eq_of_homotopic hs, Hmap_comp_apply,
      PontryaginHomology.crossPointRight, hin]
    rfl
  obtain ⟨_, _, hmul⟩ := hr.2 n 0 (Hmap (zeroMap (simplicialInput X m)) n a) (pointClass _ m)
  rw [DirectSum.of_mul_of, hmul _ hc, hout, Hmap_comp_apply]
  rfl

private abbrev regularAugmentation (X : ReducedSimplicialBar.{u}) :
    X.rows.obj (op ⦋2⦌) ⟶ X.rows.obj (op ⦋1⦌) :=
  (regularCoherentLeftModule X).augmentation.app (op ⦋1⦌)

private theorem regularAugmentation_eq (X : ReducedSimplicialBar.{u}) :
    kRealization.map (regularAugmentation X) = firstEdge X := by
  apply congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ ↦ kRealization.map (X.rows.map f.op))
  exact SimplexCategory.Hom.ext_one_left _ _ rfl rfl

private def regularFiberProjection (X : ReducedSimplicialBar.{u}) (m : monoidSpace X) :
    firstFiber (regularCoherentLeftModule X) m ⟶ row X 2 :=
  @TopCat.ofHom _ _ (firstFiber (regularCoherentLeftModule X) m).str (row X 2).str
    (fiberProjection (kRealization.map (regularAugmentation X)).hom m)

private theorem regularInput_eq (X : ReducedSimplicialBar.{u}) (m : monoidSpace X) :
    fiberVertex (regularCoherentLeftModule X) m 1 = regularFiberProjection X m ≫ secondEdge X := by
  have h : appendLastMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) =
      SimplexCategory.δ (0 : Fin 3) := by decide
  change regularFiberProjection X m ≫ kRealization.map (X.rows.map
      (appendLastMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2))).op) = _
  rw [h]

private theorem regularOutput_eq (X : ReducedSimplicialBar.{u}) (m : monoidSpace X) :
    fiberVertex (regularCoherentLeftModule X) m 0 = regularFiberProjection X m ≫ productOutput X := by
  have h : appendLastMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) =
      SimplexCategory.δ (1 : Fin 3) := by decide
  change regularFiberProjection X m ≫ kRealization.map (X.rows.map
      (appendLastMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))).op) = _
  rw [h]
  rfl

private theorem regrade_symm_cancel {A : TopCat.{u}} {j k : ℕ} (h : j = k) (a : H A k) :
    regrade h (regrade h.symm a) = a := by
  subst k
  rfl

private theorem regrade_injective {A : TopCat.{u}} {j k : ℕ} (h : j = k) :
    Function.Injective (regrade (A := A) h) := by
  subst k
  exact fun _ _ e ↦ e

theorem regularOutput : BarTranslationHomologySpec.regularOutput.{u} := by
  intro X _ r hr
  let : DirectSum.GRing (H (monoidSpace X)) := r
  intro m n a
  let p := regularFiberProjection X m
  let i := fiberVertex (regularCoherentLeftModule X) m 1
  have hs : (p ≫ productInput X).hom.Homotopic (i ≫ sliceLeft m).hom := by
    let eval : C(I × firstFiber (regularCoherentLeftModule X) m, monoidSpace X) :=
      ⟨fun z ↦ z.2.val.2 z.1, ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)⟩
    refine ⟨{
      toContinuousMap := ⟨fun z ↦ (eval z, i z.2),
        eval.continuous.prodMk (i.hom.continuous.comp continuous_snd)⟩
      map_zero_left := ?_
      map_one_left := fun z ↦ Prod.ext z.property.2 rfl }⟩
    intro z
    rw [TopCat.hom_comp]
    change (z.val.2 0, i z) = productInput X (p z)
    rw [productInput_apply, z.property.1]
    apply Prod.ext
    · exact CategoryTheory.congr_fun (regularAugmentation_eq X) (p z)
    · exact CategoryTheory.congr_fun (regularInput_eq X m) z
  let b := regrade (Nat.zero_add n).symm (Hmap p n a)
  have hb : regrade (Nat.zero_add n) b = Hmap p n a := regrade_symm_cancel _ _
  have hc : Hmap (productInput X) (0 + n) b =
      cross 0 n (pointClass _ m) (Hmap i n a) := by
    apply regrade_injective (Nat.zero_add n)
    rw [regrade_Hmap, hb, ← Hmap_comp_apply, homologyMap_eq_of_homotopic hs,
      Hmap_comp_apply, PontryaginHomology.crossPointLeft]
    rfl
  obtain ⟨_, _, hmul⟩ := hr.2 0 n (pointClass _ m) (Hmap i n a)
  change _ = DirectSum.of _ 0 (pointClass _ m) * DirectSum.of _ n (Hmap i n a)
  rw [DirectSum.of_mul_of, hmul b hc, ← of_regrade (Nat.zero_add n),
    regrade_Hmap, hb, regularOutput_eq, Hmap_comp_apply]
  rfl


open TopologyModelSpec (compactlyGeneratedProduct)
open private coarsen from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullback
open private continuous_kification_of_small_compact from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.PathPullback
open private fiberSpace fixedBaseFiberMap realizedFiberHomologyIso
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentBarModuleTelescope
open private kRealizationProduct from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.DerivedBarSegalComparison
open private realizedComp_weakEquivalence realizedIso_weakEquivalence
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar

private theorem homologyIso_of_simplexLift {A B : TopCat.{u}} (f : A ⟶ B)
    (hinj : Function.Injective f)
    (hlift : ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] (s : C(T, B)),
      ∃ t : C(T, A), f.hom.comp t = s) (k : ℤ) :
    IsIso ((integralHomology k).map f) := by
  have h (i : SimplexCategoryᵒᵖ) : IsIso ((TopCat.toSSet.map f).app i) := by
    apply (CategoryTheory.isIso_iff_bijective _).2
    have hf (x : (TopCat.toSSet.obj A).obj i) :
        B.toSSetObjEquiv i ((TopCat.toSSet.map f).app i x) = f.hom.comp (A.toSSetObjEquiv i x) := rfl
    constructor
    · intro x y eq
      apply (A.toSSetObjEquiv i).injective
      ext z
      apply hinj
      exact DFunLike.congr_fun ((hf x).symm.trans ((congrArg (B.toSSetObjEquiv i) eq).trans (hf y))) z
    · intro s
      let : T2Space (Convexity.StdSimplex ℝ (Fin (i.unop.len + 1))) :=
        (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
      obtain ⟨t, ht⟩ := hlift _ (B.toSSetObjEquiv i s)
      refine ⟨(A.toSSetObjEquiv i).symm t, (B.toSSetObjEquiv i).injective ?_⟩
      rw [hf, Equiv.apply_symm_apply, ht]
  have : IsIso (TopCat.toSSet.map f) := NatIso.isIso_of_isIso_app _
  unfold integralHomology P202Specs.SingularChains.homologyFunctor
    P202Specs.SingularChains.ordinaryFunctor P202Specs.SingularChains.chainFunctor
  simp only [Functor.comp_map]
  infer_instance

private abbrev ordinaryFirst (A B : TopCat.{u}) : productSpace A B ⟶ A :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

private def ordinaryFiberSecond {A B : TopCat.{u}} (m : A) :
    fiberSpace (ordinaryFirst A B) m ⟶ B :=
  TopCat.ofHom ⟨fun x ↦ x.val.1.2, continuous_snd.comp (continuous_fst.comp continuous_subtype_val)⟩

/-- Shrinking a path toward its endpoint retracts the fiber of a product
projection onto the section given by constant paths. -/
private theorem ordinaryFiberSecond_homologyIso {A B : TopCat.{u}} (m : A) (k : ℤ) :
    IsIso ((integralHomology k).map (ordinaryFiberSecond (B := B) m)) := by
  let D := fiberSpace (ordinaryFirst A B) m
  let r := ordinaryFiberSecond (B := B) m
  let s : B ⟶ D := TopCat.ofHom
    ⟨fun b ↦ ⟨((m, b), ContinuousMap.const I m), rfl, rfl⟩,
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).subtype_mk _⟩
  have hrs : s ≫ r = 𝟙 B := by ext b : 1; rfl
  let tail : C(I × D, C(I, A)) :=
    (⟨fun z : (I × D) × I ↦ z.1.2.val.2 (σ (σ z.1.1 * σ z.2)),
      ContinuousEval.continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
          (unitInterval.continuous_symm.comp
            ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).mul
              (unitInterval.continuous_symm.comp continuous_snd))))⟩ :
      C((I × D) × I, A)).curry
  have htail (t : I) (x : D) (v : I) : tail (t, x) v = x.val.2 (σ (σ t * σ v)) := rfl
  have h : TopCat.Homotopy (𝟙 D) (r ≫ s) := by
    refine {
      toContinuousMap := ⟨fun z ↦ ⟨((tail z 0, z.2.val.1.2), tail z), rfl, ?_⟩,
        ((((continuous_eval_const 0).comp tail.continuous).prodMk
          (r.hom.continuous.comp continuous_snd)).prodMk tail.continuous).subtype_mk _⟩
      map_zero_left := ?_
      map_one_left := ?_ }
    · rcases z with ⟨t, x⟩
      rw [htail, unitInterval.symm_one, mul_zero, unitInterval.symm_zero, x.property.2]
    · intro x
      apply Subtype.ext
      refine Prod.ext (Prod.ext ?_ rfl) (ContinuousMap.ext fun v ↦ ?_)
      · change tail (0, x) 0 = x.val.1.1
        rw [htail, unitInterval.symm_zero, one_mul, unitInterval.symm_one]
        exact x.property.1
      · change tail (0, x) v = x.val.2 v
        rw [htail, unitInterval.symm_zero, one_mul, unitInterval.symm_symm]
    · intro x
      apply Subtype.ext
      refine Prod.ext (Prod.ext ?_ rfl) (ContinuousMap.ext fun v ↦ ?_)
      · change tail (1, x) 0 = m
        rw [htail, unitInterval.symm_one, zero_mul, unitInterval.symm_zero, x.property.2]
      · change tail (1, x) v = m
        rw [htail, unitInterval.symm_one, zero_mul, unitInterval.symm_zero, x.property.2]
  exact (P202.PrismHomotopy.homologyIso ℤ ℤ r s h.symm (hrs ▸ ContinuousMap.Homotopy.refl _) k).1

private def forgetProductFiber {A B : TopCat.{u}} (m : A) :
    fiberSpace (PathPullbackSpec.fst A B) m ⟶ fiberSpace (ordinaryFirst A B) m :=
  @TopCat.ofHom _ _ (fiberSpace (PathPullbackSpec.fst A B) m).str
    (fiberSpace (ordinaryFirst A B) m).str ⟨fun x ↦ ⟨x.val, x.property⟩,
    (((coarsen (productSpace A B)).comp continuous_fst).prodMk continuous_snd).comp
      continuous_subtype_val |>.subtype_mk _⟩

private theorem forgetProductFiber_homologyIso {A B : TopCat.{u}} (m : A) (k : ℤ) :
    IsIso ((integralHomology k).map (forgetProductFiber (B := B) m)) := by
  apply homologyIso_of_simplexLift
  · intro x y h
    exact Subtype.ext (congrArg Subtype.val h)
  · intro T _ _ _ s
    let p : C(T, productSpace A B) := ⟨fun t ↦ (s t).val.1,
      continuous_fst.comp (continuous_subtype_val.comp s.continuous)⟩
    let v : C(T, compactlyGeneratedProduct A B) :=
      @ContinuousMap.mk _ _ _ (compactlyGeneratedProduct A B).str p
        (continuous_kification_of_small_compact p)
    let t : C(T, fiberSpace (PathPullbackSpec.fst A B) m) :=
      ⟨fun z ↦ ⟨(v z, (s z).val.2), (s z).property⟩,
        (v.continuous.prodMk (continuous_snd.comp (continuous_subtype_val.comp s.continuous))).subtype_mk _⟩
    exact ⟨t, ContinuousMap.ext fun z ↦ rfl⟩

private def binaryPowerIso (X : ReducedSimplicialBar.{u}) :
    segalTarget X 2 ≅ X.rows.obj (op ⦋1⦌) ⊗ X.rows.obj (op ⦋1⦌) :=
  NatIso.ofComponents (fun _ ↦
    { hom := ↾fun x ↦ (x 0, x 1)
      inv := ↾fun p ↦ Fin.cases p.1 (fun _ ↦ p.2)
      hom_inv_id := by
        apply ConcreteCategory.hom_ext
        intro x
        funext i
        fin_cases i <;> rfl
      inv_hom_id := rfl }) (by intro i j f; rfl)

theorem regularInputIso : BarTranslationHomologySpec.regularInputIso.{u} := by
  intro X hX m k
  let A := X.rows.obj (op ⦋1⦌)
  let q := fst A A
  let p := regularAugmentation X
  let v := X.rows.map (SimplexCategory.δ (0 : Fin 3)).op
  let c : X.rows.obj (op ⦋2⦌) ⟶ A ⊗ A := lift p v
  have hp : c ≫ q = p := lift_fst _ _
  have hv : c ≫ snd A A = v := lift_snd _ _
  have hc : c = segalMap X 2 ≫ (binaryPowerIso X).hom := by
    have h₀ : SimplexCategory.mkOfSucc (0 : Fin 2) = includeBeforeLast ⦋1⦌ :=
      SimplexCategory.Hom.ext_one_left _ _ rfl rfl
    have h₁ : SimplexCategory.mkOfSucc (1 : Fin 2) = SimplexCategory.δ (0 : Fin 3) := by decide
    apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro x
    change ((p.app i) x, (v.app i) x) =
      ((X.rows.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op).app i x,
        (X.rows.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op).app i x)
    rw [h₀, h₁]
    rfl
  have hw : TopologyModelSpec.IsWeakEquivalence (SSet.toTop.map c).hom := by
    rw [hc]
    exact realizedComp_weakEquivalence _ _ (hX 2) (realizedIso_weakEquivalence _)
  have hcp : kRealization.map c ≫ kRealization.map q = kRealization.map p := by
    rw [← kRealization.map_comp, hp]
  let F := fixedBaseFiberMap (kRealization.map c) hcp m
  have : IsIso ((integralHomology k).map F) := realizedFiberHomologyIso c hp hw k m
  obtain ⟨e, he⟩ := kRealizationProduct A A
  have hπ : e.hom ≫ PathPullbackSpec.fst (monoidSpace X) (monoidSpace X) = kRealization.map q := by
    ext x : 1
    exact congrArg Prod.fst (he x)
  let E := fixedBaseFiberMap e.hom hπ m
  have : IsIso E := by
    have hπinv : e.inv ≫ kRealization.map q = PathPullbackSpec.fst (monoidSpace X) (monoidSpace X) := by
      rw [← hπ, Iso.inv_hom_id_assoc]
    let G := fixedBaseFiberMap e.inv hπinv m
    refine ⟨⟨G, ?_, ?_⟩⟩
    · ext x : 1
      exact Subtype.ext (Prod.ext
        (CategoryTheory.congr_fun e.hom_inv_id x.val.1)
        (by
          change (ContinuousMap.id _).comp ((ContinuousMap.id _).comp x.val.2) = x.val.2
          rw [ContinuousMap.id_comp, ContinuousMap.id_comp]))
    · ext x : 1
      exact Subtype.ext (Prod.ext
        (CategoryTheory.congr_fun e.inv_hom_id x.val.1)
        (by
          change (ContinuousMap.id _).comp ((ContinuousMap.id _).comp x.val.2) = x.val.2
          rw [ContinuousMap.id_comp, ContinuousMap.id_comp]))
  have := forgetProductFiber_homologyIso (B := monoidSpace X) m k
  have := ordinaryFiberSecond_homologyIso (B := monoidSpace X) m k
  have heq : fiberVertex (regularCoherentLeftModule X) m 1 =
      F ≫ E ≫ forgetProductFiber m ≫ ordinaryFiberSecond m := by
    rw [regularInput_eq]
    ext x : 1
    change kRealization.map v x.val.1 = (e.hom (kRealization.map c x.val.1)).2
    rw [he]
    change kRealization.map v x.val.1 = (kRealization.map c ≫ kRealization.map (snd A A)) x.val.1
    rw [← kRealization.map_comp, hv]
  rw [heq]
  simp only [Functor.map_comp]
  infer_instance

end KTheoryFoundations.BarTranslationHomology
