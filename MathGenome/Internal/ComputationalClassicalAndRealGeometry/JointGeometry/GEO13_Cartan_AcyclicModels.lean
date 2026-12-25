import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cartan_AcyclicModels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan_FourTensor
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointGeometry.HigherDiagonals.Specs (F₂)
open JointGeometry.Cartan.FourTensor.Specs
open JointGeometry.Cartan.FourTensor
  (fourTensorSwap_square fourTensorSwap_boundary
    fourTensorMap_comp fourTensorMap_id fourTensorMap_boundary fourTensorMap_swap)
open P202Specs.SingularChains (Chains Simplex augmentedShifted reducedComplex degreeEmbedding)
open P202Specs.AlexanderWhitney (productSpace productMap postSimplex firstProjection
  secondProjection leftBoundary rightBoundary)
open P202.CupProduct.DiagonalModels (model evaluation)
open scoped TensorProduct

universe w

set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
set_option linter.dupNamespace false

namespace JointGeometry.Cartan.AcyclicModels

open private chainQuasiIsoOfProjective reducedSingularZero reducedSingularProjective
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

/- The zero endomorphism of the acyclic augmented complex is a quasi-isomorphism.
Projectivity turns it into a homotopy equivalence, giving a contraction. -/
set_option backward.isDefEq.respectTransparency false in
private def augmentedContraction (X : TopCat.{w}) [ContractibleSpace X] :
    Homotopy (𝟙 (augmentedShifted F₂ F₂ X)) 0 := Classical.choice (by
  let K := reducedComplex F₂ F₂ X
  have : Nonempty X := ⟨(id_nullhomotopic X).choose⟩
  have : QuasiIso (0 : K ⟶ K) := (quasiIso_iff _).mpr (fun j =>
    (quasiIsoAt_iff_isIso_homologyMap (0 : K ⟶ K) j).mpr
      ((P202.PrismHomotopy.contractible F₂ F₂ X j).isIso
        (P202.PrismHomotopy.contractible F₂ F₂ X j) _))
  have : ∀ j, Projective (K.X j) := reducedSingularProjective F₂ X
  obtain ⟨e, he⟩ := chainQuasiIsoOfProjective (0 : K ⟶ K)
    (reducedSingularZero F₂ X) (reducedSingularZero F₂ X)
  have h := e.homotopyHomInvId
  rw [he, zero_comp] at h
  have h' : Homotopy
      (extendMap (0 : augmentedShifted F₂ F₂ X ⟶ _) (degreeEmbedding (-1)))
      (extendMap (𝟙 (augmentedShifted F₂ F₂ X)) (degreeEmbedding (-1))) := by
    rw [extendMap_zero, extendMap_id]
    exact h
  exact ⟨h'.ofExtend.symm⟩)

private def liftChain (X : TopCat.{w}) [ContractibleSpace X] (n : ℕ) :
    Chains F₂ X n →ₗ[F₂] Chains F₂ X (n+1) :=
  ((augmentedContraction X).hom (n+1) (n+2)).hom

private def vertexProjection (X : TopCat.{w}) [ContractibleSpace X] (n : ℕ) :
    Chains F₂ X n →ₗ[F₂] Chains F₂ X n :=
  match n with
  | 0 => ((augmentedContraction X).hom 0 1).hom.comp
      (P202Specs.SingularChains.augmentation F₂ F₂ X).hom
  | _+1 => 0

private theorem vertexProjection_succ (X : TopCat.{w}) [ContractibleSpace X] (n : ℕ) :
    vertexProjection X (n+1) = 0 := rfl

private theorem liftChain_zero (X : TopCat.{w}) [ContractibleSpace X] :
    (chainD X 0).comp (liftChain X 0) + vertexProjection X 0 = LinearMap.id := by
  have h := (augmentedContraction X).comm 1
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 1 0 by rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 2 1 by rfl)] at h
  simp only [HomologicalComplex.zero_f_apply, add_zero] at h
  exact (congrArg ModuleCat.Hom.hom (h.trans (add_comm _ _))).symm

private theorem liftChain_succ (X : TopCat.{w}) [ContractibleSpace X] (n : ℕ) :
    (chainD X (n+1)).comp (liftChain X (n+1)) +
      (liftChain X n).comp (chainD X n) = LinearMap.id := by
  have h := (augmentedContraction X).comm (n+2)
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) by rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+3) (n+2) by rfl)] at h
  simp only [HomologicalComplex.zero_f_apply, add_zero] at h
  exact (congrArg ModuleCat.Hom.hom (h.trans (add_comm _ _))).symm

set_option backward.isDefEq.respectTransparency false in
private theorem projection_boundary (X : TopCat.{w}) [ContractibleSpace X] (n : ℕ) :
    (vertexProjection X n).comp (chainD X n) = 0 := by
  cases n with
  | zero =>
    have h := congrArg ModuleCat.Hom.hom
      (P202Specs.SingularChains.augmentation_boundary F₂ F₂ X)
    change (P202Specs.SingularChains.augmentation F₂ F₂ X).hom.comp (chainD X 0) = 0 at h
    rw [vertexProjection, LinearMap.comp_assoc, h, LinearMap.comp_zero]
  | succ n => exact LinearMap.zero_comp _

private theorem boundary_projection (X : TopCat.{w}) [ContractibleSpace X] (n : ℕ) :
    (chainD X n).comp (vertexProjection X (n+1)) = 0 :=
  LinearMap.comp_zero _

/-- The universal pair of identity simplices in the two model factors. -/
private def universalProductSimplex (n : ℕ) : Simplex (productSpace (model.{w} n) (model n)) n :=
  ⟨TopCat.ofHom ⟨fun t => (t,t), continuous_id.prodMk continuous_id⟩⟩

private theorem productMap_post_universal {X Y : TopCat.{w}} {n : ℕ}
    (s : Simplex (productSpace X Y) n) :
    postSimplex (productMap (evaluation (postSimplex (firstProjection X Y) n s))
      (evaluation (postSimplex (secondProjection X Y) n s))) n (universalProductSimplex n) = s := by
  apply ULift.ext
  apply TopCat.hom_ext
  ext x
  rfl

private def fourTensorExtend {n m : ℕ} (z : FourTensor (model.{w} n) (model n) m)
    (X Y : TopCat.{w}) : Chains F₂ (productSpace X Y) n →ₗ[F₂] FourTensor X Y m :=
  Finsupp.llift (FourTensor X Y m) F₂ F₂ (Simplex (productSpace X Y) n)
    (fun s => fourTensorMap (evaluation (postSimplex (firstProjection X Y) n s))
      (evaluation (postSimplex (secondProjection X Y) n s)) m z)

private theorem fourTensorExtend_single {n m : ℕ} (z : FourTensor (model.{w} n) (model n) m)
    (X Y : TopCat.{w}) (s : Simplex (productSpace X Y) n) :
    fourTensorExtend z X Y (Finsupp.single s 1) =
      fourTensorMap (evaluation (postSimplex (firstProjection X Y) n s))
        (evaluation (postSimplex (secondProjection X Y) n s)) m z := by
  simp [fourTensorExtend, Finsupp.llift_apply, Finsupp.lift_apply]

private theorem fourTensorExtend_at_model {n m : ℕ}
    (z : FourTensor (model.{w} n) (model n) m) :
    fourTensorExtend z (model n) (model n) (Finsupp.single (universalProductSimplex n) 1) = z := by
  rw [fourTensorExtend_single]
  exact fourTensorMap_id _ _ _ _

private abbrev ProductOperation (n m : ℕ) :=
  ∀ X Y : TopCat.{w}, Chains F₂ (productSpace X Y) n →ₗ[F₂] FourTensor X Y m

private def OperationNatural {n m : ℕ} (F : ProductOperation.{w} n m) : Prop :=
  ∀ {X Y X' Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y')
    (z : Chains F₂ (productSpace X Y) n),
    fourTensorMap f g m (F X Y z) = F X' Y' (chainF (productMap f g) n z)

private theorem fourTensorExtend_natural {n m : ℕ}
    (z : FourTensor (model.{w} n) (model n) m) :
    OperationNatural (fourTensorExtend z) := by
  intro X Y X' Y' f g x
  apply LinearMap.congr_fun (f := (fourTensorMap f g m).comp (fourTensorExtend z X Y))
    (g := (fourTensorExtend z X' Y').comp (chainF (productMap f g) n)) _ x
  apply (Finsupp.basisSingleOne : Module.Basis _ F₂ (Chains F₂ (productSpace X Y) n)).ext
  intro s
  simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply, fourTensorExtend_single]
  rw [show chainF (productMap f g) n (Finsupp.single s 1) =
      Finsupp.single (postSimplex (productMap f g) n s) 1 from
    P202.SingularChains.chainMap_single F₂ F₂ (productMap f g) n s 1]
  rw [fourTensorExtend_single, fourTensorMap_comp]
  have hf : evaluation (postSimplex (firstProjection X' Y') n (postSimplex (productMap f g) n s)) =
      evaluation (postSimplex (firstProjection X Y) n s) ≫ f := by
    rw [P202.AlexanderWhitney.post_comp,
      show productMap f g ≫ firstProjection X' Y' = firstProjection X Y ≫ f from rfl,
      ← P202.AlexanderWhitney.post_comp, P202.CupProduct.DiagonalModels.evaluation_post]
  have hg : evaluation (postSimplex (secondProjection X' Y') n (postSimplex (productMap f g) n s)) =
      evaluation (postSimplex (secondProjection X Y) n s) ≫ g := by
    rw [P202.AlexanderWhitney.post_comp,
      show productMap f g ≫ secondProjection X' Y' = secondProjection X Y ≫ g from rfl,
      ← P202.AlexanderWhitney.post_comp, P202.CupProduct.DiagonalModels.evaluation_post]
  rw [hf, hg]

private theorem productOperation_ext {n m : ℕ} {F G : ProductOperation.{w} n m}
    (hF : OperationNatural F) (hG : OperationNatural G)
    (h : F (model n) (model n) (Finsupp.single (universalProductSimplex n) 1) =
      G (model n) (model n) (Finsupp.single (universalProductSimplex n) 1)) :
    F = G := by
  funext X Y
  apply (Finsupp.basisSingleOne : Module.Basis _ F₂ (Chains F₂ (productSpace X Y) n)).ext
  intro s
  let f := evaluation (postSimplex (firstProjection X Y) n s)
  let g := evaluation (postSimplex (secondProjection X Y) n s)
  let x := Finsupp.single (universalProductSimplex.{w} n) (1 : F₂)
  have hs : chainF (productMap f g) n x = Finsupp.single s 1 := by
    exact (P202.SingularChains.chainMap_single F₂ F₂ (productMap f g) n _ _).trans
      (congrArg (fun t => Finsupp.single t 1) (productMap_post_universal s))
  have hh := congrArg (fourTensorMap f g m) h
  rw [hF f g x, hG f g x, hs] at hh
  exact hh



private inductive Axis where
  | x₁ | x₂ | y₁ | y₂

private abbrev mapFour {A B C D A' B' C' D' : Type w}
    [AddCommGroup A] [Module F₂ A] [AddCommGroup B] [Module F₂ B]
    [AddCommGroup C] [Module F₂ C] [AddCommGroup D] [Module F₂ D]
    [AddCommGroup A'] [Module F₂ A'] [AddCommGroup B'] [Module F₂ B']
    [AddCommGroup C'] [Module F₂ C'] [AddCommGroup D'] [Module F₂ D']
    (a : A →ₗ[F₂] A') (b : B →ₗ[F₂] B') (c : C →ₗ[F₂] C') (d : D →ₗ[F₂] D') :=
  TensorProduct.map (TensorProduct.map a b) (TensorProduct.map c d)

private def projectAxis (axis : Axis) (X Y : TopCat.{w})
    [ContractibleSpace X] [ContractibleSpace Y] (n : ℕ)
    (z : FourTensor X Y n) : FourTensor X Y n :=
  fun k => match axis with
  | .x₁ => mapFour (vertexProjection X k.x₁) LinearMap.id LinearMap.id LinearMap.id (z k)
  | .x₂ => mapFour LinearMap.id (vertexProjection X k.x₂) LinearMap.id LinearMap.id (z k)
  | .y₁ => mapFour LinearMap.id LinearMap.id (vertexProjection Y k.y₁) LinearMap.id (z k)
  | .y₂ => mapFour LinearMap.id LinearMap.id LinearMap.id (vertexProjection Y k.y₂) (z k)

private def liftAxis (axis : Axis) (X Y : TopCat.{w})
    [ContractibleSpace X] [ContractibleSpace Y] (n : ℕ)
    (z : FourTensor X Y n) : FourTensor X Y (n+1) :=
  fun k => match axis, k with
  | .x₁, ⟨a+1,b,c,d,h⟩ =>
    mapFour (liftChain X a) LinearMap.id LinearMap.id LinearMap.id (z ⟨a,b,c,d,by omega⟩)
  | .x₂, ⟨a,b+1,c,d,h⟩ =>
    mapFour LinearMap.id (liftChain X b) LinearMap.id LinearMap.id (z ⟨a,b,c,d,by omega⟩)
  | .y₁, ⟨a,b,c+1,d,h⟩ =>
    mapFour LinearMap.id LinearMap.id (liftChain Y c) LinearMap.id (z ⟨a,b,c,d,by omega⟩)
  | .y₂, ⟨a,b,c,d+1,h⟩ =>
    mapFour LinearMap.id LinearMap.id LinearMap.id (liftChain Y d) (z ⟨a,b,c,d,by omega⟩)
  | _, _ => 0

open private leftBoundary_as_map rightBoundary_as_map tensorMap_comp two_smul_F₂
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan_FourTensor

private theorem projectAxis_boundary (axis : Axis) (X Y : TopCat.{w})
    [ContractibleSpace X] [ContractibleSpace Y] (n : ℕ) (z : FourTensor X Y (n+1)) :
    fourTensorBoundary X Y n (projectAxis axis X Y (n+1) z) =
      projectAxis axis X Y n (fourTensorBoundary X Y n z) := by
  funext k
  cases axis <;>
    simp only [fourTensorBoundary, projectAxis, mapFour, LinearMap.coe_mk, AddHom.coe_mk,
      leftBoundary_as_map, rightBoundary_as_map, LinearMap.rTensor_def, LinearMap.lTensor_def,
      map_add, TensorProduct.map_map, tensorMap_comp, LinearMap.comp_id, LinearMap.id_comp,
      projection_boundary, boundary_projection, TensorProduct.map_zero_left,
      TensorProduct.map_zero_right, LinearMap.zero_apply]


local macro "expand_axis" : tactic =>
  `(tactic|
    simp only [Pi.add_apply, fourTensorBoundary, liftAxis, projectAxis, mapFour,
      LinearMap.coe_mk, AddHom.coe_mk, leftBoundary_as_map, rightBoundary_as_map,
      LinearMap.rTensor_def, LinearMap.lTensor_def, TensorProduct.map_map, tensorMap_comp,
      LinearMap.comp_id, LinearMap.id_comp, map_zero, add_zero, zero_add, TensorProduct.map_id,
      map_add, vertexProjection_succ, TensorProduct.map_zero_left, TensorProduct.map_zero_right,
      LinearMap.zero_apply])

local macro "axis_zero" : tactic =>
  `(tactic|
    (expand_axis
     simp only [← LinearMap.add_apply, ← TensorProduct.map_add_left,
        ← TensorProduct.map_add_right, liftChain_zero, TensorProduct.map_id, LinearMap.id_apply]))

local macro "axis_succ" key:term : tactic =>
  `(tactic|
    (have hk := $key
     simp only [mapFour, TensorProduct.map_add_left, TensorProduct.map_add_right,
        LinearMap.add_apply, TensorProduct.map_id, LinearMap.id_apply] at hk
     expand_axis
     refine Eq.trans ?_ hk
     abel_nf
     simp only [two_smul_F₂, zero_add, add_zero]))

private theorem liftAxis_identity (axis : Axis) (X Y : TopCat.{w})
    [ContractibleSpace X] [ContractibleSpace Y] (n : ℕ) (z : FourTensor X Y (n+1)) :
    fourTensorBoundary X Y (n+1) (liftAxis axis X Y (n+1) z) +
      liftAxis axis X Y n (fourTensorBoundary X Y n z) +
      projectAxis axis X Y (n+1) z = z := by
  funext ⟨a,b,c,d,h⟩
  cases axis with
  | x₁ =>
    cases a with
    | zero => axis_zero
    | succ a =>
      axis_succ (congrArg (fun f => mapFour f LinearMap.id LinearMap.id LinearMap.id
        (z ⟨a+1,b,c,d,h⟩)) (liftChain_succ X a))
  | x₂ =>
    cases b with
    | zero => axis_zero
    | succ b =>
      axis_succ (congrArg (fun f => mapFour LinearMap.id f LinearMap.id LinearMap.id
        (z ⟨a,b+1,c,d,h⟩)) (liftChain_succ X b))
  | y₁ =>
    cases c with
    | zero => axis_zero
    | succ c =>
      axis_succ (congrArg (fun f => mapFour LinearMap.id LinearMap.id f LinearMap.id
        (z ⟨a,b,c+1,d,h⟩)) (liftChain_succ Y c))
  | y₂ =>
    cases d with
    | zero => axis_zero
    | succ d =>
      axis_succ (congrArg (fun f => mapFour LinearMap.id LinearMap.id LinearMap.id f
        (z ⟨a,b,c,d+1,h⟩)) (liftChain_succ Y d))

/-- The contraction with projections on the axes that have already been filled. -/
private theorem fourTensor_fills (X Y : TopCat.{w})
    [ContractibleSpace X] [ContractibleSpace Y] (n : ℕ)
    (z : FourTensor X Y (n+1)) (hz : fourTensorBoundary X Y n z = 0) :
    ∃ u : FourTensor X Y (n+2), fourTensorBoundary X Y (n+1) u = z := by
  let p := fun axis => projectAxis axis X Y (n+1)
  let h := fun axis => liftAxis axis X Y (n+1)
  let z₁ := p .x₁ z
  let z₂ := p .x₂ z₁
  let z₃ := p .y₁ z₂
  have next (axis) (t : FourTensor X Y (n+1)) (ht : fourTensorBoundary X Y n t = 0) :
      fourTensorBoundary X Y n (p axis t) = 0 := by
    rw [show p axis t = projectAxis axis X Y (n+1) t from rfl, projectAxis_boundary, ht]
    cases axis <;> funext k <;> simp [projectAxis, mapFour]
  have step (axis) (t : FourTensor X Y (n+1)) (ht : fourTensorBoundary X Y n t = 0) :
      fourTensorBoundary X Y (n+1) (h axis t) + p axis t = t := by
    have hh := liftAxis_identity axis X Y n t
    rw [ht] at hh
    have hh₀ : liftAxis axis X Y n (0 : FourTensor X Y n) = 0 := by
      funext ⟨a,b,c,d,hk⟩
      cases axis
      case' x₁ => cases a
      case' x₂ => cases b
      case' y₁ => cases c
      case' y₂ => cases d
      all_goals simp [liftAxis, mapFour]
    simpa only [hh₀, add_zero] using hh
  have h₁ := next .x₁ z hz
  have h₂ := next .x₂ z₁ h₁
  have h₃ := next .y₁ z₂ h₂
  have last : p .y₂ z₃ = 0 := by
    funext ⟨a,b,c,d,hk⟩
    simp only [z₃, z₂, z₁, p, projectAxis, mapFour, TensorProduct.map_map, tensorMap_comp,
      LinearMap.comp_id, LinearMap.id_comp]
    have hp : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 := by omega
    rcases hp with ha | hb | hc | hd
    · cases a <;> simp_all [vertexProjection]
    · cases b <;> simp_all [vertexProjection]
    · cases c <;> simp_all [vertexProjection]
    · cases d <;> simp_all [vertexProjection]
  refine ⟨h .x₁ z + (h .x₂ z₁ + (h .y₁ z₂ + h .y₂ z₃)), ?_⟩
  have hh := step .y₂ z₃ h₃
  rw [last, add_zero] at hh
  simp only [map_add]
  rw [hh, step .y₁ z₂ h₂, step .x₂ z₁ h₁, step .x₁ z hz]

private def regrade {X Y : TopCat.{w}} {p q : ℕ} (e : p = q) :
    FourTensor X Y p →ₗ[F₂] FourTensor X Y q :=
  e ▸ LinearMap.id

@[simp] private theorem regrade_rfl {X Y : TopCat.{w}} {p : ℕ} :
    regrade (X := X) (Y := Y) (rfl : p = p) = LinearMap.id := rfl

private theorem regrade_trans {X Y : TopCat.{w}} {p q r : ℕ}
    (e : p = q) (e' : q = r) (z : FourTensor X Y p) :
    regrade e' (regrade e z) = regrade (e.trans e') z := by
  cases e
  cases e'
  rfl

private theorem regrade_boundary {X Y : TopCat.{w}} {p q : ℕ} (e : p = q)
    (z : FourTensor X Y (p+1)) :
    fourTensorBoundary X Y q (regrade (congrArg (·+1) e) z) =
      regrade e (fourTensorBoundary X Y p z) := by cases e; rfl

private theorem regrade_map {X Y X' Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y')
    {p q : ℕ} (e : p = q) (z : FourTensor X Y p) :
    fourTensorMap f g q (regrade e z) = regrade e (fourTensorMap f g p z) := by
  cases e
  rfl

private theorem regrade_swap {X Y : TopCat.{w}} {p q : ℕ} (e : p = q)
    (z : FourTensor X Y p) :
    fourTensorSwap X Y q (regrade e z) = regrade e (fourTensorSwap X Y p z) := by
  cases e
  rfl

private theorem cast_operation_apply {X Y : TopCat.{w}} {n p q : ℕ} (e : p = q)
    (L : Chains F₂ (productSpace X Y) n →ₗ[F₂] FourTensor X Y p)
    (x : Chains F₂ (productSpace X Y) n) :
    cast (congrArg (fun k => Chains F₂ (productSpace X Y) n →ₗ[F₂] FourTensor X Y k) e) L x =
      regrade e (L x) := by cases e; rfl

private theorem differential_zero_apply {i : ℕ} (H : Family.{w} (i+1))
    (X Y : TopCat.{w}) (x : Chains F₂ (productSpace X Y) 0) :
    differential H X Y 0 x = fourTensorBoundary X Y (0+i) (H X Y 0 x) := rfl

private theorem differential_succ_apply {i : ℕ} (H : Family.{w} (i+1))
    (X Y : TopCat.{w}) (n : ℕ) (x : Chains F₂ (productSpace X Y) (n+1)) :
    differential H X Y (n+1) x = fourTensorBoundary X Y (n+1+i) (H X Y (n+1) x) +
      regrade (show n+i+1 = n+1+i by omega) (H X Y n (chainD (productSpace X Y) n x)) := by
  simp only [differential, LinearMap.add_apply, LinearMap.comp_apply]
  exact congrArg (_ + ·) (cast_operation_apply (by omega) (H X Y n) _)

/-- Build the homotopy in a fixed resolution degree, from low to high simplex degree. -/
private def chooseFiller {X Y : TopCat.{w}} {m : ℕ} (r : FourTensor X Y m) :
    FourTensor X Y (m+1) := by
  classical
  exact if h : ∃ u, fourTensorBoundary X Y m u = r then h.choose else 0

private theorem chooseFiller_boundary {X Y : TopCat.{w}} {m : ℕ}
    (r : FourTensor X Y m) (h : ∃ u, fourTensorBoundary X Y m u = r) :
    fourTensorBoundary X Y m (chooseFiller r) = r := by
  rw [chooseFiller, dite_eq_left h]
  exact h.choose_spec

private abbrev generator (n : ℕ) : Chains F₂ (productSpace (model.{w} n) (model n)) n :=
  Finsupp.single (universalProductSimplex n) 1

private def sourceTerm {n p q : ℕ} (e : p = q) (L : ProductOperation.{w} n p) :
    ProductOperation.{w} (n+1) q :=
  fun X Y => ((regrade e).comp (L X Y)).comp (chainD (productSpace X Y) n)

private theorem sourceTerm_natural {n p q : ℕ} (e : p = q) {L : ProductOperation.{w} n p}
    (h : OperationNatural L) : OperationNatural (sourceTerm e L) := by
  intro X Y X' Y' f g x
  simp only [sourceTerm, LinearMap.comp_apply, regrade_map]
  rw [h f g]
  have hc := congrArg ModuleCat.Hom.hom
    ((P202Specs.SingularChains.chainMap F₂ F₂ (productMap f g)).comm (n+1) n)
  exact congrArg (fun v => regrade e (L X' Y' v))
    ((LinearMap.congr_fun hc x).symm)

private def primitive {i : ℕ} (R : Family.{w} i) (n : ℕ) :
    ProductOperation.{w} n (n+i+1) :=
  match n with
  | 0 => fourTensorExtend (chooseFiller (R (model 0) (model 0) 0 (generator 0)))
  | n+1 =>
    let M := model.{w} (n+1)
    let r := R M M (n+1) (generator (n+1)) +
      sourceTerm (show n+i+1 = n+1+i by omega) (primitive R n) M M (generator (n+1))
    fourTensorExtend (chooseFiller r)

private theorem primitive_natural {i : ℕ} (R : Family.{w} i) (n : ℕ) :
    OperationNatural (primitive R n) := by
  cases n <;> exact fourTensorExtend_natural _

private theorem boundary_op_natural {n m : ℕ} {L : ProductOperation.{w} n (m+1)}
    (h : OperationNatural L) :
    OperationNatural (fun X Y => (fourTensorBoundary X Y m).comp (L X Y)) := by
  intro X Y X' Y' f g x
  simp only [LinearMap.comp_apply, ← fourTensorMap_boundary]
  exact congrArg (fourTensorBoundary X' Y' m) (h f g x)

private theorem add_op_natural {n m : ℕ} {L K : ProductOperation.{w} n m}
    (hL : OperationNatural L) (hK : OperationNatural K) :
    OperationNatural (fun X Y => L X Y + K X Y) := by
  intro X Y X' Y' f g x
  simp only [LinearMap.add_apply, map_add]
  rw [hL f g, hK f g]

private def BoundaryCompatible {i : ℕ} (R : Family.{w} i) : Prop :=
  ∀ X Y n x,
    fourTensorBoundary X Y (n+i)
      (regrade (show n+1+i = n+i+1 by omega) (R X Y (n+1) x)) =
    R X Y n (chainD (productSpace X Y) n x)

private def StartsWithCycle {i : ℕ} (R : Family.{w} i) : Prop :=
  match i with
  | 0 => R (model 0) (model 0) 0 (generator 0) = 0
  | j+1 => fourTensorBoundary (model 0) (model 0) (0+j)
      (R (model 0) (model 0) 0 (generator 0)) = 0

private def primitiveEquation {i : ℕ} (R : Family.{w} i) (n : ℕ) :
    ProductOperation.{w} n (n+i) :=
  match n with
  | 0 => fun X Y => R X Y 0
  | n+1 => fun X Y => R X Y (n+1) +
      sourceTerm (show n+i+1 = n+1+i by omega) (primitive R n) X Y

private theorem primitiveEquation_natural {i : ℕ} {R : Family.{w} i}
    (hR : ProductNatural R) (n : ℕ) : OperationNatural (primitiveEquation R n) := by
  cases n with
  | zero => exact fun f g x => hR f g 0 x
  | succ n =>
    exact add_op_natural (fun f g x => hR f g (n+1) x)
      (sourceTerm_natural _ (primitive_natural R n))

private theorem primitive_boundary {i : ℕ} {R : Family.{w} i}
    (hR : ProductNatural R) (hC : BoundaryCompatible R) (h₀ : StartsWithCycle R) (n : ℕ) :
    (fun X Y => (fourTensorBoundary X Y (n+i)).comp (primitive R n X Y)) =
      primitiveEquation R n := by
  induction n with
  | zero =>
    apply productOperation_ext (boundary_op_natural (primitive_natural R 0))
      (primitiveEquation_natural hR 0)
    let X := model.{w} 0
    change fourTensorBoundary X X (0+i)
      (fourTensorExtend (chooseFiller (R X X 0 (generator 0))) X X (generator 0)) =
      R X X 0 (generator 0)
    rw [fourTensorExtend_at_model]
    apply chooseFiller_boundary
    cases i with
    | zero => exact ⟨0, (map_zero _).trans h₀.symm⟩
    | succ j => exact fourTensor_fills X X (0+j) _ h₀
  | succ n ih =>
    apply productOperation_ext (boundary_op_natural (primitive_natural R (n+1)))
      (primitiveEquation_natural hR (n+1))
    let X := model.{w} (n+1)
    let x := generator.{w} (n+1)
    let e : n+i+1 = n+1+i := by omega
    let r := R X X (n+1) x + sourceTerm e (primitive R n) X X x
    change fourTensorBoundary X X (n+1+i)
      (fourTensorExtend (chooseFiller r) X X x) = r
    rw [fourTensorExtend_at_model]
    apply chooseFiller_boundary
    suffices ∃ u : FourTensor X X (n+i+2),
        fourTensorBoundary X X (n+i+1) u = regrade e.symm r by
      obtain ⟨u, hu⟩ := this
      refine ⟨regrade (congrArg (·+1) e) u, ?_⟩
      rw [regrade_boundary e, hu, regrade_trans]
      rfl
    apply fourTensor_fills
    let b := chainD (productSpace X X) n x
    have he := LinearMap.congr_fun (congrFun (congrFun ih X) X) b
    change fourTensorBoundary X X (n+i) (primitive R n X X b) =
      primitiveEquation R n X X b at he
    simp only [r, map_add, sourceTerm, LinearMap.comp_apply, regrade_trans]
    rw [hC, show regrade (e.trans e.symm) (primitive R n X X b) =
      primitive R n X X b from rfl, he]
    have hp : primitiveEquation R n X X b = R X X n b := by
      cases n with
      | zero => rfl
      | succ k =>
        have hb : chainD (productSpace X X) k b = 0 :=
          LinearMap.congr_fun
            (congrArg ModuleCat.Hom.hom
              ((P202Specs.SingularChains.complex F₂ F₂ (productSpace X X)).d_comp_d
                (k+2) (k+1) k)) x
        simp only [primitiveEquation, LinearMap.add_apply, sourceTerm, LinearMap.comp_apply,
          hb, map_zero, add_zero]
    rw [hp]
    exact ZModModule.add_self (R X X n b)

private theorem differential_primitive {i : ℕ} {R : Family.{w} i}
    (hR : ProductNatural R) (hC : BoundaryCompatible R) (h₀ : StartsWithCycle R) :
    differential (fun X Y n => primitive R n X Y) = R := by
  let H : Family.{w} (i+1) := fun X Y n => primitive R n X Y
  change differential H = R
  funext X Y n
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun (congrFun (congrFun (primitive_boundary hR hC h₀ n) X) Y) x
  change fourTensorBoundary X Y (n+i) (H X Y n x) = primitiveEquation R n X Y x at h
  cases n with
  | zero => exact h
  | succ n =>
    rw [differential_succ_apply, h]
    let t : FourTensor X Y (n+1+i) := regrade (by omega) (H X Y n (chainD (productSpace X Y) n x))
    change (R X Y (n+1) x + t) + t = _
    calc
      _ = R X Y (n+1) x + (t+t) := add_assoc _ _ _
      _ = _ := (congrArg (R X Y (n+1) x + ·) (ZModModule.add_self t)).trans (add_zero _)

private theorem norm_apply {i : ℕ} (R : Family.{w} i)
    (X Y : TopCat.{w}) (n : ℕ) (x : Chains F₂ (productSpace X Y) n) :
    norm R X Y n x = R X Y n x + fourTensorSwap X Y (n+i) (R X Y n x) := rfl

private theorem norm_natural {i : ℕ} {R : Family.{w} i} (h : ProductNatural R) :
    ProductNatural (norm R) := by
  intro X Y X' Y' f g n x
  simp only [norm_apply, map_add, fourTensorMap_swap, h f g]

private theorem family_add_natural {i : ℕ} {R S : Family.{w} i}
    (hR : ProductNatural R) (hS : ProductNatural S) : ProductNatural (R+S) :=
  fun f g n x => add_op_natural (fun f g x => hR f g n x) (fun f g x => hS f g n x) f g x

private theorem norm_add {i : ℕ} (R S : Family.{w} i) :
    norm (R+S) = norm R + norm S := by
  funext X Y n
  apply LinearMap.ext
  intro x
  simp only [norm_apply, Pi.add_apply, LinearMap.add_apply, map_add]
  abel

private theorem norm_square {i : ℕ} (R : Family.{w} i) : norm (norm R) = 0 := by
  funext X Y n
  apply LinearMap.ext
  intro x
  simp only [norm_apply, Pi.zero_apply, LinearMap.zero_apply, map_add,
    fourTensorSwap_square]
  abel_nf
  simp only [two_smul_F₂, add_zero]

private theorem differential_add {i : ℕ} (R S : Family.{w} (i+1)) :
    differential (R+S) = differential R + differential S := by
  funext X Y n
  apply LinearMap.ext
  intro x
  cases n with
  | zero => simp only [differential_zero_apply, Pi.add_apply, LinearMap.add_apply, map_add]
  | succ n =>
    simp only [differential_succ_apply, Pi.add_apply, LinearMap.add_apply, map_add]
    abel

private theorem differential_norm {i : ℕ} (R : Family.{w} (i+1)) :
    differential (norm R) = norm (differential R) := by
  funext X Y n
  apply LinearMap.ext
  intro x
  cases n with
  | zero =>
    simp only [differential_zero_apply, norm_apply, map_add]
    exact congrArg (_ + ·) (fourTensorSwap_boundary X Y (0+i) (R X Y 0 x))
  | succ n =>
    simp only [differential_succ_apply, norm_apply, map_add, regrade_swap]
    have hs : fourTensorBoundary X Y (n+1+i)
        (fourTensorSwap X Y (n+1+(i+1)) (R X Y (n+1) x)) =
        fourTensorSwap X Y (n+1+i) (fourTensorBoundary X Y (n+1+i) (R X Y (n+1) x)) :=
      fourTensorSwap_boundary X Y (n+1+i) (R X Y (n+1) x)
    rw [hs]
    abel

private theorem eq_of_add_eq_zero {V : Type*} [AddCommGroup V] [Module F₂ V]
    {a b : V} (h : a+b = 0) : a = b := by
  calc
    a = a + (b+b) := by rw [ZModModule.add_self, add_zero]
    _ = b := by rw [← add_assoc, h, zero_add]

private theorem boundaryCompatible_of_closed {i : ℕ} {R : Family.{w} (i+1)}
    (h : differential R = 0) : BoundaryCompatible R := by
  intro X Y n x
  have hh := LinearMap.congr_fun (congrFun (congrFun (congrFun h X) Y) (n+1)) x
  simp only [differential_succ_apply, Pi.zero_apply, LinearMap.zero_apply] at hh
  have e : n+1+i = n+(i+1) := by omega
  let a : FourTensor X Y (n+1+i) := fourTensorBoundary X Y (n+1+i) (R X Y (n+1) x)
  let b : FourTensor X Y (n+1+i) := regrade e.symm (R X Y n (chainD (productSpace X Y) n x))
  have hab : a = b := eq_of_add_eq_zero (show a+b=0 from hh)
  rw [regrade_boundary e]
  change regrade e a = _
  rw [hab]
  dsimp only [b]
  rw [regrade_trans]
  rfl

private theorem startsWithCycle_of_closed {i : ℕ} {R : Family.{w} (i+1)}
    (h : differential R = 0) : StartsWithCycle R :=
  LinearMap.congr_fun (congrFun (congrFun (congrFun h (model 0)) (model 0)) 0) (generator 0)

private theorem primitive_of_closed {i : ℕ} {R : Family.{w} (i+1)}
    (hR : ProductNatural R) (h : differential R = 0) :
    differential (fun X Y n => primitive R n X Y) = R :=
  differential_primitive hR (boundaryCompatible_of_closed h) (startsWithCycle_of_closed h)

private def comparisonHom (F G : ∀ i, Family.{w} i) (i : ℕ) : Family.{w} (i+1) :=
  match i with
  | 0 => fun X Y n => primitive (F 0 + G 0) n X Y
  | j+1 => fun X Y n => primitive (F (j+1) + G (j+1) + norm (comparisonHom F G j)) n X Y

private theorem comparisonHom_natural (F G : ∀ i, Family.{w} i) (i : ℕ) :
    ProductNatural (comparisonHom F G i) := by
  cases i with
  | zero => exact fun f g n x => primitive_natural (F 0 + G 0) n f g x
  | succ j => exact fun f g n x =>
    primitive_natural (F (j+1) + G (j+1) + norm (comparisonHom F G j)) n f g x

private theorem comparisonHom_base {F G : ∀ i, Family.{w} i}
    (hF : EquivariantFamily F) (hG : EquivariantFamily G)
    (hV : ∀ (X Y : TopCat.{w}) (s : Simplex (productSpace X Y) 0),
      F 0 X Y 0 (Finsupp.single s (1 : F₂)) = G 0 X Y 0 (Finsupp.single s (1 : F₂))) :
    differential (comparisonHom F G 0) = F 0 + G 0 := by
  apply differential_primitive (family_add_natural (hF.1 0) (hG.1 0))
  · intro X Y n x
    have hf := LinearMap.congr_fun (hF.2.1 X Y n) x
    have hg := LinearMap.congr_fun (hG.2.1 X Y n) x
    change fourTensorBoundary X Y n (F 0 X Y (n+1) x + G 0 X Y (n+1) x) =
      F 0 X Y n (chainD (productSpace X Y) n x) + G 0 X Y n (chainD (productSpace X Y) n x)
    exact (map_add _ _ _).trans (congrArg₂ (·+·) hf hg)
  · change F 0 (model 0) (model 0) 0 (generator 0) +
      G 0 (model 0) (model 0) 0 (generator 0) = 0
    rw [hV]
    exact ZModModule.add_self (G 0 (model 0) (model 0) 0 (generator 0))

private theorem family_add_self {i : ℕ} (R : Family.{w} i) : R + R = 0 := by
  funext X Y n
  apply LinearMap.ext
  intro x
  exact ZModModule.add_self (R X Y n x)

theorem comparison : Specs.Expected.comparison.{w} := by
  intro F G hF hG hV
  have base := comparisonHom_base hF hG hV
  have step (i : ℕ) :
      differential (comparisonHom F G (i+1)) =
        F (i+1) + G (i+1) + norm (comparisonHom F G i) := by
    induction i with
    | zero =>
      apply primitive_of_closed
        (family_add_natural (family_add_natural (hF.1 _) (hG.1 _))
          (norm_natural (comparisonHom_natural F G 0)))
      have hf : differential (F 1) = norm (F 0) := by funext X Y n; exact hF.2.2 0 X Y n
      have hg : differential (G 1) = norm (G 0) := by funext X Y n; exact hG.2.2 0 X Y n
      rw [differential_add, differential_add, differential_norm, hf, hg, base, norm_add]
      exact family_add_self _
    | succ i ih =>
      apply primitive_of_closed
        (family_add_natural (family_add_natural (hF.1 _) (hG.1 _))
          (norm_natural (comparisonHom_natural F G (i+1))))
      have hf : differential (F (i+2)) = norm (F (i+1)) := by
        funext X Y n
        exact hF.2.2 (i+1) X Y n
      have hg : differential (G (i+2)) = norm (G (i+1)) := by
        funext X Y n
        exact hG.2.2 (i+1) X Y n
      rw [differential_add, differential_add, differential_norm, hf, hg, ih, norm_add,
        norm_add, norm_square, add_zero]
      exact family_add_self _
  refine ⟨comparisonHom F G, comparisonHom_natural F G, ?_, ?_⟩
  · intro X Y n
    exact congrFun (congrFun (congrFun base X) Y) n
  · intro i X Y n
    have e := congrFun (congrFun (congrFun (step i) X) Y) n
    change differential (comparisonHom F G (i+1)) X Y n =
      F (i+1) X Y n + G (i+1) X Y n + norm (comparisonHom F G i) X Y n at e
    have hn := congrFun (congrFun (congrFun (family_add_self (norm (comparisonHom F G i))) X) Y) n
    change norm (comparisonHom F G i) X Y n + norm (comparisonHom F G i) X Y n = 0 at hn
    rw [e, add_assoc (F (i+1) X Y n + G (i+1) X Y n), hn, add_zero]

end JointGeometry.Cartan.AcyclicModels
