import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cartan_FourTensor
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option linter.dupNamespace false

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.DoldKan
open JointGeometry.HigherDiagonals.Specs
  (F₂ Operation Coherent C singular normalized inclusion projection totalBoundary
    totalMap freeChains normalizedMap)
open P202Specs.SingularChains (Chains chainMap)
open scoped TensorProduct

universe w

namespace JointGeometry.Cartan.FourTensor

open JointGeometry.Cartan.FourTensor.Specs

abbrev FourSplit := @Specs.FourSplit
abbrev FourTensor := @Specs.FourTensor
abbrev fourTensorBoundary := @Specs.fourTensorBoundary
abbrev fourTensorSwap := @Specs.fourTensorSwap
abbrev fourTensorMap := @Specs.fourTensorMap
abbrev singularHigherDiagonal := @Specs.singularHigherDiagonal
abbrev singularTensorInclusion := @Specs.singularTensorInclusion
abbrev singularTensorMap := @Specs.singularTensorMap
abbrev diagonalViaProduct := @Specs.diagonalViaProduct
abbrev diagonalViaResolution := @Specs.diagonalViaResolution
abbrev EquivariantFamily := @Specs.EquivariantFamily
abbrev HomotopyEquations := @Specs.HomotopyEquations

private theorem leftBoundary_as_map (X Y : TopCat.{w}) (p q : ℕ) :
    P202Specs.AlexanderWhitney.leftBoundary F₂ X Y p q =
      TensorProduct.map (chainD X p) (LinearMap.id : Chains F₂ Y q →ₗ[F₂] Chains F₂ Y q) := rfl

private theorem rightBoundary_as_map (X Y : TopCat.{w}) (p q : ℕ) :
    P202Specs.AlexanderWhitney.rightBoundary F₂ X Y p q =
      TensorProduct.map (LinearMap.id : Chains F₂ X p →ₗ[F₂] Chains F₂ X p) (chainD Y q) := rfl

private theorem ordinaryBoundary_comp_self (X : TopCat.{w}) (n : ℕ) :
    (chainD X n).comp (chainD X (n+1)) = 0 :=
  congrArg ModuleCat.Hom.hom
    ((P202Specs.SingularChains.complex F₂ F₂ X).d_comp_d (n+2) (n+1) n)

private theorem swap_comp_swap (M N : Type w) [AddCommGroup M] [Module F₂ M]
    [AddCommGroup N] [Module F₂ N] :
    (TensorProduct.comm F₂ N M).toLinearMap.comp (TensorProduct.comm F₂ M N).toLinearMap =
      LinearMap.id := by
  ext x y
  simp

private theorem tensorMap_comp_swap {M N P Q : Type w} [AddCommGroup M] [Module F₂ M]
    [AddCommGroup N] [Module F₂ N] [AddCommGroup P] [Module F₂ P]
    [AddCommGroup Q] [Module F₂ Q] (f : M →ₗ[F₂] P) (g : N →ₗ[F₂] Q) :
    (TensorProduct.map f g).comp (TensorProduct.comm F₂ N M).toLinearMap =
      (TensorProduct.comm F₂ Q P).toLinearMap.comp (TensorProduct.map g f) := by
  ext x y
  simp

private theorem tensorMap_comp {A B C D E F : Type w}
    [AddCommGroup A] [Module F₂ A] [AddCommGroup B] [Module F₂ B]
    [AddCommGroup C] [Module F₂ C] [AddCommGroup D] [Module F₂ D]
    [AddCommGroup E] [Module F₂ E] [AddCommGroup F] [Module F₂ F]
    (f₂ : C →ₗ[F₂] E) (g₂ : D →ₗ[F₂] F) (f₁ : A →ₗ[F₂] C) (g₁ : B →ₗ[F₂] D) :
    (TensorProduct.map f₂ g₂).comp (TensorProduct.map f₁ g₁) =
      TensorProduct.map (f₂.comp f₁) (g₂.comp g₁) := by
  ext x y
  rfl

private theorem tensorMap_apply {A B C D E F : Type w}
    [AddCommGroup A] [Module F₂ A] [AddCommGroup B] [Module F₂ B]
    [AddCommGroup C] [Module F₂ C] [AddCommGroup D] [Module F₂ D]
    [AddCommGroup E] [Module F₂ E] [AddCommGroup F] [Module F₂ F]
    (f₂ : C →ₗ[F₂] E) (g₂ : D →ₗ[F₂] F) (f₁ : A →ₗ[F₂] C) (g₁ : B →ₗ[F₂] D)
    (x : A ⊗[F₂] B) :
    TensorProduct.map f₂ g₂ (TensorProduct.map f₁ g₁ x) =
      TensorProduct.map (f₂.comp f₁) (g₂.comp g₁) x :=
  LinearMap.congr_fun (tensorMap_comp f₂ g₂ f₁ g₁) x

private theorem two_smul_F₂ {V : Type*} [AddCommGroup V] [Module F₂ V] (v : V) :
    (2 : ℤ) • v = 0 := by rw [two_zsmul, ZModModule.add_self]

theorem fourTensorBoundary_square (X Y : TopCat.{w}) (n : ℕ) (z : FourTensor X Y (n+2)) :
    fourTensorBoundary X Y n (fourTensorBoundary X Y (n+1) z) = 0 := by
  funext k
  simp only [Specs.fourTensorBoundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
    leftBoundary_as_map, rightBoundary_as_map,
    LinearMap.rTensor_def, LinearMap.lTensor_def, map_add, TensorProduct.map_map, tensorMap_comp,
    LinearMap.comp_id, LinearMap.id_comp,
    ordinaryBoundary_comp_self, TensorProduct.map_zero_left, TensorProduct.map_zero_right,
    LinearMap.zero_apply, add_zero, zero_add]
  abel_nf
  simp [two_smul_F₂]

theorem fourTensorSwap_square (X Y : TopCat.{w}) (n : ℕ) (z : FourTensor X Y n) :
    fourTensorSwap X Y n (fourTensorSwap X Y n z) = z := by
  funext k
  cases k
  simp only [Specs.fourTensorSwap, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.map_map]
  simp only [swap_comp_swap, TensorProduct.map_id, LinearMap.id_apply]

theorem fourTensorSwap_boundary (X Y : TopCat.{w}) (n : ℕ) (z : FourTensor X Y (n+1)) :
    fourTensorBoundary X Y n (fourTensorSwap X Y (n+1) z) =
      fourTensorSwap X Y n (fourTensorBoundary X Y n z) := by
  funext k
  simp only [Specs.fourTensorBoundary, Specs.fourTensorSwap, LinearMap.coe_mk, AddHom.coe_mk,
    leftBoundary_as_map, rightBoundary_as_map,
    LinearMap.rTensor_def, LinearMap.lTensor_def, map_add, TensorProduct.map_map,
    LinearMap.comp_id, LinearMap.id_comp, tensorMap_comp_swap]
  abel

private theorem chainF_comp {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (chainF g n).comp (chainF f n) = chainF (f ≫ g) n := by
  exact congrArg (fun t => (t.f n).hom) (P202.SingularChains.chainMap_comp F₂ F₂ f g).symm

private theorem chainF_id (X : TopCat.{w}) (n : ℕ) :
    chainF (𝟙 X) n = LinearMap.id :=
  congrArg (fun t => ModuleCat.Hom.hom (t.f n)) (P202.SingularChains.chainMap_id F₂ F₂ X)

private theorem chainF_boundary {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    (chainD Y n).comp (chainF f (n+1)) = (chainF f n).comp (chainD X n) :=
  congrArg ModuleCat.Hom.hom ((chainMap F₂ F₂ f).comm (n+1) n)

theorem fourTensorMap_comp {X Y X' Y' X'' Y'' : TopCat.{w}}
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') (n : ℕ)
    (z : FourTensor X Y n) :
    fourTensorMap f' g' n (fourTensorMap f g n z) = fourTensorMap (f ≫ f') (g ≫ g') n z := by
  funext k
  simp only [Specs.fourTensorMap, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.map_map, tensorMap_comp, chainF_comp]

theorem fourTensorMap_id (X Y : TopCat.{w}) (n : ℕ) (z : FourTensor X Y n) :
    fourTensorMap (𝟙 X) (𝟙 Y) n z = z := by
  funext k
  simp only [Specs.fourTensorMap, LinearMap.coe_mk, AddHom.coe_mk, chainF_id, TensorProduct.map_id,
    LinearMap.id_apply]

theorem fourTensorMap_boundary {X Y X' Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ)
    (z : FourTensor X Y (n+1)) :
    fourTensorBoundary X' Y' n (fourTensorMap f g (n+1) z) =
      fourTensorMap f g n (fourTensorBoundary X Y n z) := by
  funext k
  simp only [Specs.fourTensorBoundary, Specs.fourTensorMap, LinearMap.coe_mk, AddHom.coe_mk,
    leftBoundary_as_map, rightBoundary_as_map, LinearMap.rTensor_def, LinearMap.lTensor_def,
    map_add, TensorProduct.map_map, tensorMap_comp, LinearMap.id_comp, LinearMap.comp_id, chainF_boundary]

theorem fourTensorMap_swap {X Y X' Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ)
    (z : FourTensor X Y n) :
    fourTensorMap f g n (fourTensorSwap X Y n z) =
      fourTensorSwap X' Y' n (fourTensorMap f g n z) := by
  funext k
  simp only [Specs.fourTensorMap, Specs.fourTensorSwap, LinearMap.coe_mk, AddHom.coe_mk,
    TensorProduct.map_map, tensorMap_comp_swap]

private theorem inclusion_boundary (X : TopCat.{w}) (n : ℕ) (x : C (singular X) (n+1)) :
    P202Specs.SingularChains.boundary F₂ F₂ X n ((inclusion (singular X)).f (n+1) x) =
      (inclusion (singular X)).f n ((normalized (singular X)).d (n+1) n x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((inclusion (singular X)).comm (n+1) n)) x

private theorem modTwoTensorSign {M : Type*} [AddCommGroup M] [Module F₂ M] (n : ℕ) (x : M) :
    (-1 : ℤ)^n • x = x := by
  have e : (-1 : F₂) = 1 := ZMod.neg_eq_self_mod_two 1
  rw [← Int.cast_smul_eq_zsmul F₂, Int.cast_pow, Int.cast_neg, Int.cast_one, e, one_pow, one_smul]

theorem singularTensorInclusion_boundary (X : TopCat.{w}) (n : ℕ) (z : NormalizedTotal (singular X) (n+1)) :
    P202Specs.AlexanderWhitney.totalBoundary F₂ X X n (singularTensorInclusion X (n+1) z) =
      singularTensorInclusion X n (totalBoundary (singular X) n z) := by
  let S := singular X
  let f (p : ℕ) : C S p →ₗ[F₂] Chains F₂ X p := ((inclusion S).f p).hom
  let d (p : ℕ) : C S (p+1) →ₗ[F₂] C S p := ((normalized S).d (p+1) p).hom
  let boundary (p : ℕ) : Chains F₂ X (p+1) →ₗ[F₂] Chains F₂ X p :=
    P202Specs.SingularChains.boundary F₂ F₂ X p
  have hl (p q : ℕ) (w : C S (p+1) ⊗[F₂] C S q) :
      (boundary p).rTensor (Chains F₂ X q) (TensorProduct.map (f (p+1)) (f q) w) =
        TensorProduct.map (f p) (f q) ((d p).rTensor (C S q) w) := by
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      exact congrArg (fun v => v ⊗ₜ[F₂] f q b) (inclusion_boundary X p a)
    | add u v hu hv => simp only [map_add, hu, hv]
  have hr (p q : ℕ) (w : C S p ⊗[F₂] C S (q+1)) :
      (boundary q).lTensor (Chains F₂ X p) (TensorProduct.map (f p) (f (q+1)) w) =
        TensorProduct.map (f p) (f q) ((d q).lTensor (C S p) w) := by
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      exact congrArg (fun v => f p a ⊗ₜ[F₂] v) (inclusion_boundary X q b)
    | add u v hu hv => simp only [map_add, hu, hv]
  funext j
  let p := j.val.1
  let q := j.val.2
  let u := z ⟨(p+1,q), by have := j.property; dsimp [p,q]; omega⟩
  let v := z ⟨(p,q+1), by have := j.property; dsimp [p,q]; omega⟩
  change (boundary p).rTensor (Chains F₂ X q) (TensorProduct.map (f (p+1)) (f q) u) +
        (-1 : ℤ)^p • (boundary q).lTensor (Chains F₂ X p) (TensorProduct.map (f p) (f (q+1)) v) =
    TensorProduct.map (f p) (f q) ((d p).rTensor (C S q) u + (d q).lTensor (C S p) v)
  rw [modTwoTensorSign, map_add, hl, hr]

theorem singularTensorInclusion_swap (X : TopCat.{w}) (n : ℕ) (z : NormalizedTotal (singular X) n) :
    singularTensorInclusion X n (JointGeometry.HigherDiagonals.Specs.swap (singular X) n z) =
      P202Specs.CupProduct.interchange F₂ X n (singularTensorInclusion X n z) := by
  funext j
  let a := j.val.1
  let b := j.val.2
  let f (p : ℕ) : C (singular X) p →ₗ[F₂] Chains F₂ X p := ((inclusion (singular X)).f p).hom
  let w : C (singular X) b ⊗[F₂] C (singular X) a :=
    z ⟨(b,a), by have := j.property; dsimp [a,b]; omega⟩
  change TensorProduct.map (f a) (f b) (TensorProduct.comm F₂ _ _ w) =
    (-1 : ℤ)^(a*b) • TensorProduct.comm F₂ _ _ (TensorProduct.map (f b) (f a) w)
  rw [modTwoTensorSign]
  induction w using TensorProduct.inductionOn with
  | tmul v u => simp
  | add u v hu hv => simp only [map_add, hu, hv]

/-- Moore projection on singular chains respects the ordinary boundary. -/
theorem projection_boundary (X : TopCat.{w}) (n : ℕ) (x : Chains F₂ X (n+1)) :
    (normalized (singular X)).d (n+1) n ((projection (singular X)).f (n+1) x) =
      (projection (singular X)).f n (P202Specs.SingularChains.boundary F₂ F₂ X n x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((projection (singular X)).comm (n+1) n)) x

private theorem inclusion_cast (X : TopCat.{w}) {p q : ℕ} (h : p = q)
    (w : NormalizedTotal (singular X) p) :
    singularTensorInclusion X q (cast (congrArg (NormalizedTotal (singular X)) h) w) =
      cast (congrArg (P202Specs.AlexanderWhitney.Total F₂ X X) h) (singularTensorInclusion X p w) := by
  subst q
  rfl

private theorem cast_apply {L : Type*} {V : ℕ → Type*} [AddCommMonoid L] [Module F₂ L]
    [∀ k, AddCommMonoid (V k)] [∀ k, Module F₂ (V k)]
    {p q : ℕ} (h : p = q) (g : L →ₗ[F₂] V p) (x : L) :
    (cast (congrArg (fun k => L →ₗ[F₂] V k) h) g) x = cast (congrArg V h) (g x) := by
  subst q
  rfl

theorem singularHigherDiagonal_equation (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    (X : TopCat.{w}) (n i : ℕ) (x : Chains F₂ X (n+1)) :
    P202Specs.AlexanderWhitney.totalBoundary F₂ X X (n+1+i)
      (singularHigherDiagonal D X (n+1) (i+1) x) +
        cast (congrArg (P202Specs.AlexanderWhitney.Total F₂ X X)
          (show n+(i+1) = n+1+i by omega))
          (singularHigherDiagonal D X n (i+1) (P202Specs.SingularChains.boundary F₂ F₂ X n x)) =
      singularHigherDiagonal D X (n+1) i x +
        P202Specs.CupProduct.interchange F₂ X (n+1+i) (singularHigherDiagonal D X (n+1) i x) := by
  let S := singular X
  let y := (projection S).f (n+1) x
  let e : n+(i+1) = n+1+i := by omega
  have hd := LinearMap.congr_fun (hD.2.2 i S (n+1)) y
  change totalBoundary S (n+1+i) (D (i+1) S (n+1) y) +
    (cast (congrArg (fun k => C S n →ₗ[F₂] NormalizedTotal S k) e) (D (i+1) S n))
      ((normalized S).d (n+1) n y) =
    D i S (n+1) y + JointGeometry.HigherDiagonals.Specs.swap S (n+1+i) (D i S (n+1) y) at hd
  rw [cast_apply (V := NormalizedTotal S) e, projection_boundary X n x] at hd
  have hh := congrArg (singularTensorInclusion X (n+1+i)) hd
  rw [map_add, map_add, ← singularTensorInclusion_boundary, inclusion_cast X e, singularTensorInclusion_swap] at hh
  exact hh


theorem singularHigherDiagonal_chain : Specs.Expected.singularHigherDiagonal_chain.{w} := by
  intro D hD X n x
  let S := singular X
  let y := (projection S).f (n+1) x
  have hd := LinearMap.congr_fun (hD.2.1 S n) y
  change totalBoundary S n (D 0 S (n+1) y) =
    D 0 S n ((normalized S).d (n+1) n y) at hd
  rw [projection_boundary X n x] at hd
  have hh := congrArg (singularTensorInclusion X n) hd
  rw [← singularTensorInclusion_boundary] at hh
  exact hh

theorem singularHigherDiagonal_equation_zero :
    Specs.Expected.singularHigherDiagonal_equation_zero.{w} := by
  intro D hD X i x
  let S := singular X
  let y := (projection S).f 0 x
  have hd := LinearMap.congr_fun (hD.2.2 i S 0) y
  change totalBoundary S (0+i) (D (i+1) S 0 y) =
    D i S 0 y + JointGeometry.HigherDiagonals.Specs.swap S (0+i) (D i S 0 y) at hd
  have hh := congrArg (singularTensorInclusion X (0+i)) hd
  rw [← singularTensorInclusion_boundary, map_add, singularTensorInclusion_swap] at hh
  exact hh

private theorem inclusion_natural {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    (chainF f n).comp ((inclusion (singular X)).f n).hom =
      ((inclusion (singular Y)).f n).hom.comp ((normalizedMap (TopCat.toSSet.map f)).f n).hom := by
  let F := P202Specs.SingularChains.finsuppFunctor F₂ F₂
  have eq := (inclusionOfMooreComplex _).naturality
    (Functor.whiskerRight (TopCat.toSSet.map f) F)
  exact congrArg (fun u => ModuleCat.Hom.hom (u.f n)) eq.symm

private theorem projection_natural {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    ((normalizedMap (TopCat.toSSet.map f)).f n).hom.comp ((projection (singular X)).f n).hom =
      ((projection (singular Y)).f n).hom.comp (chainF f n) := by
  let F := P202Specs.SingularChains.finsuppFunctor F₂ F₂
  have eq := PInftyToNormalizedMooreComplex_naturality (Functor.whiskerRight (TopCat.toSSet.map f) F)
  exact congrArg (fun u => ModuleCat.Hom.hom (u.f n)) eq.symm

private theorem singularTensorInclusion_natural {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (z : NormalizedTotal (singular X) n) :
    singularTensorMap f f n (singularTensorInclusion X n z) =
      singularTensorInclusion Y n (totalMap (TopCat.toSSet.map f) n z) := by
  let inclX (p : ℕ) : C (singular X) p →ₗ[F₂] Chains F₂ X p :=
    ((inclusion (singular X)).f p).hom
  let inclY (p : ℕ) : C (singular Y) p →ₗ[F₂] Chains F₂ Y p :=
    ((inclusion (singular Y)).f p).hom
  let normalizedF (p : ℕ) : C (singular X) p →ₗ[F₂] C (singular Y) p :=
    ((normalizedMap (TopCat.toSSet.map f)).f p).hom
  have hi (p : ℕ) : (chainF f p).comp (inclX p) = (inclY p).comp (normalizedF p) :=
    inclusion_natural f p
  funext k
  change TensorProduct.map (chainF f k.val.1) (chainF f k.val.2)
      (TensorProduct.map (inclX k.val.1) (inclX k.val.2) (z k)) =
    TensorProduct.map (inclY k.val.1) (inclY k.val.2)
      (TensorProduct.map (normalizedF k.val.1) (normalizedF k.val.2) (z k))
  simp only [tensorMap_apply, hi]

theorem singularHigherDiagonal_natural : Specs.Expected.singularHigherDiagonal_natural.{w} := by
  intro D hD X Y f n i x
  change singularTensorMap f f (n+i)
    (singularTensorInclusion X (n+i) (D i (singular X) n ((projection (singular X)).f n x))) =
    singularTensorInclusion Y (n+i) (D i (singular Y) n ((projection (singular Y)).f n (chainF f n x)))
  rw [singularTensorInclusion_natural, hD.1 i (TopCat.toSSet.map f)]
  exact congrArg (fun y => singularTensorInclusion Y (n+i) (D i (singular Y) n y))
    (LinearMap.congr_fun (projection_natural f n) x)

end JointGeometry.Cartan.FourTensor
