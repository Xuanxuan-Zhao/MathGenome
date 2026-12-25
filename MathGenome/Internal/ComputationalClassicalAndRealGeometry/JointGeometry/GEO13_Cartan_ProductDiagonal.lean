import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cartan_ProductDiagonal
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan_FourTensor
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.AlexanderWhitney
import Batteries.Tactic.OpenPrivate

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial TensorProduct
open JointGeometry.HigherDiagonals.Specs
  (F₂ Operation Coherent IsAlexanderWhitney singular chainClass front back
    inclusion projection freeChains)
open JointGeometry.Cartan.FourTensor.Specs
open P202Specs.SingularChains (Chains Simplex)
open P202Specs.AlexanderWhitney (productSpace productMap Diagonal Summand
  firstProjection secondProjection intervalInclusion postSimplex aw leftBoundary rightBoundary)

universe w

namespace JointGeometry.Cartan.ProductDiagonal

open private leftBoundary_as_map rightBoundary_as_map tensorMap_apply modTwoTensorSign
  cast_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan_FourTensor

private abbrev groupFour {A B C D : Type w}
    [AddCommGroup A] [Module F₂ A] [AddCommGroup B] [Module F₂ B]
    [AddCommGroup C] [Module F₂ C] [AddCommGroup D] [Module F₂ D] :=
  TensorProduct.tensorTensorTensorComm F₂ A B C D

private theorem map_groupFour {A B C D A' B' C' D' : Type w}
    [AddCommGroup A] [Module F₂ A] [AddCommGroup B] [Module F₂ B]
    [AddCommGroup C] [Module F₂ C] [AddCommGroup D] [Module F₂ D]
    [AddCommGroup A'] [Module F₂ A'] [AddCommGroup B'] [Module F₂ B']
    [AddCommGroup C'] [Module F₂ C'] [AddCommGroup D'] [Module F₂ D']
    (a : A →ₗ[F₂] A') (b : B →ₗ[F₂] B') (c : C →ₗ[F₂] C') (d : D →ₗ[F₂] D')
    (z : (A ⊗[F₂] B) ⊗[F₂] (C ⊗[F₂] D)) :
    TensorProduct.map (TensorProduct.map a c) (TensorProduct.map b d) (groupFour z) =
      groupFour (TensorProduct.map (TensorProduct.map a b) (TensorProduct.map c d) z) :=
  LinearMap.congr_fun (TensorProduct.tensorTensorTensorComm_comp_map F₂ a b c d).symm z

private theorem swap_groupFour {A B E F G H : Type w}
    [AddCommGroup A] [Module F₂ A] [AddCommGroup B] [Module F₂ B]
    [AddCommGroup E] [Module F₂ E] [AddCommGroup F] [Module F₂ F]
    [AddCommGroup G] [Module F₂ G] [AddCommGroup H] [Module F₂ H]
    (f : A →ₗ[F₂] E ⊗[F₂] F) (g : B →ₗ[F₂] G ⊗[F₂] H)
    (z : A ⊗[F₂] B) :
    TensorProduct.map (TensorProduct.comm F₂ E G).toLinearMap
      (TensorProduct.comm F₂ F H).toLinearMap (groupFour (TensorProduct.map f g z)) =
    groupFour (TensorProduct.map g f (TensorProduct.comm F₂ A B z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, TensorProduct.comm_tmul]
    generalize f x = u
    generalize g y = v
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul a b =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, h₁, h₂]
      | tmul c d => simp

private def productTensor (X Y : TopCat.{w}) (n : ℕ) :
    SingularTotal (productSpace X Y) (productSpace X Y) n →ₗ[F₂] FourTensor X Y n where
  toFun z k := groupFour (TensorProduct.map (awAt X Y k.x₁ k.y₁) (awAt X Y k.x₂ k.y₂)
    (z ⟨(k.x₁+k.y₁,k.x₂+k.y₂), by have := k.total; omega⟩))
  map_add' z z' := by funext k; simp only [Pi.add_apply, map_add]
  map_smul' r z := by funext k; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

private theorem diagonalViaProduct_apply (D : ∀ i, Operation.{w} i)
    (X Y : TopCat.{w}) (m i : ℕ) (x : Chains F₂ (productSpace X Y) m) :
    diagonalViaProduct D X Y m i x =
      productTensor X Y (m+i) (singularHigherDiagonal D (productSpace X Y) m i x) := rfl

private theorem awAt_natural {X Y X' Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y')
    (p q : ℕ) :
    (TensorProduct.map (chainF f p) (chainF g q)).comp (awAt X Y p q) =
      (awAt X' Y' p q).comp (chainF (productMap f g) (p+q)) := by
  apply LinearMap.ext
  intro x
  exact congrFun (LinearMap.congr_fun (P202.AlexanderWhitney.naturality F₂ f g (p+q)) x)
    ⟨(p,q),rfl⟩

private theorem productTensor_natural {X Y X' Y' : TopCat.{w}}
    (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ)
    (z : SingularTotal (productSpace X Y) (productSpace X Y) n) :
    fourTensorMap f g n (productTensor X Y n z) =
      productTensor X' Y' n (singularTensorMap (productMap f g) (productMap f g) n z) := by
  funext k
  simp only [fourTensorMap, productTensor, P202Specs.AlexanderWhitney.totalMap,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_groupFour]
  change _ = groupFour (TensorProduct.map (awAt X' Y' k.x₁ k.y₁) (awAt X' Y' k.x₂ k.y₂)
    (TensorProduct.map (chainF (productMap f g) _) (chainF (productMap f g) _) (z ⟨(k.x₁+k.y₁,k.x₂+k.y₂), by have := k.total; omega⟩)))
  simp only [tensorMap_apply, awAt_natural]

private theorem productTensor_swap (X Y : TopCat.{w}) (n : ℕ)
    (z : SingularTotal (productSpace X Y) (productSpace X Y) n) :
    fourTensorSwap X Y n (productTensor X Y n z) =
      productTensor X Y n (P202Specs.CupProduct.interchange F₂ (productSpace X Y) n z) := by
  funext k
  simp only [fourTensorSwap, productTensor, P202Specs.CupProduct.interchange,
    LinearMap.coe_mk, AddHom.coe_mk, modTwoTensorSign]
  exact swap_groupFour (E := Chains F₂ X k.x₂) (F := Chains F₂ Y k.y₂)
    (G := Chains F₂ X k.x₁) (H := Chains F₂ Y k.y₁)
    (awAt X Y k.x₂ k.y₂) (awAt X Y k.x₁ k.y₁)
    (z ⟨(k.x₂+k.y₂,k.x₁+k.y₁), by have := k.total; omega⟩)

private abbrev awComponentAt (X Y : TopCat.{w}) (n p q : ℕ) (h : p+q = n) :
    Chains F₂ (productSpace X Y) n →ₗ[F₂] Summand F₂ X Y p q :=
  (LinearMap.proj ⟨(p,q),h⟩).comp (aw F₂ X Y n)

private theorem awAt_boundary (X Y : TopCat.{w}) (p q : ℕ) :
    (leftBoundary F₂ X Y p q).comp (awComponentAt X Y (p+q+1) (p+1) q (by omega)) +
      (rightBoundary F₂ X Y p q).comp (awComponentAt X Y (p+q+1) p (q+1) (by omega)) =
      (awAt X Y p q).comp (chainD (productSpace X Y) (p+q)) := by
  apply LinearMap.ext
  intro x
  have h := congrFun
    (LinearMap.congr_fun (P202.AlexanderWhitney.chain_identity F₂ X Y (p+q)) x)
    ⟨(p,q),rfl⟩
  simp only [LinearMap.comp_apply, P202Specs.AlexanderWhitney.totalBoundary,
    LinearMap.coe_mk, AddHom.coe_mk, modTwoTensorSign] at h
  exact h

private theorem productTensor_component (X Y : TopCat.{w}) {n : ℕ}
    (z : SingularTotal (productSpace X Y) (productSpace X Y) n) (k : FourSplit n)
    (p q : ℕ) (hp : k.x₁+k.y₁ = p) (hq : k.x₂+k.y₂ = q) :
    productTensor X Y n z k =
      groupFour (TensorProduct.map (awComponentAt X Y p k.x₁ k.y₁ hp)
        (awComponentAt X Y q k.x₂ k.y₂ hq)
        (z ⟨(p,q), by have := k.total; omega⟩)) := by
  subst p
  subst q
  rfl

private theorem productTensor_boundary (X Y : TopCat.{w}) (n : ℕ)
    (z : SingularTotal (productSpace X Y) (productSpace X Y) (n+1)) :
    fourTensorBoundary X Y n (productTensor X Y (n+1) z) =
      productTensor X Y n (P202Specs.AlexanderWhitney.totalBoundary F₂
        (productSpace X Y) (productSpace X Y) n z) := by
  funext k
  rcases k with ⟨a,b,c,d,h⟩
  simp only [fourTensorBoundary, LinearMap.coe_mk, AddHom.coe_mk]
  rw [productTensor_component X Y z ⟨a+1,b,c,d,_⟩ (a+c+1) (b+d) (by dsimp; omega) rfl,
      productTensor_component X Y z ⟨a,b+1,c,d,_⟩ (a+c) (b+d+1) rfl (by dsimp; omega),
      productTensor_component X Y z ⟨a,b,c+1,d,_⟩ (a+c+1) (b+d) (by dsimp; omega) rfl,
      productTensor_component X Y z ⟨a,b,c,d+1,_⟩ (a+c) (b+d+1) rfl (by dsimp; omega)]
  change _ = groupFour (TensorProduct.map (awAt X Y a c) (awAt X Y b d) _)
  simp only [leftBoundary_as_map, rightBoundary_as_map, LinearMap.rTensor_def,
    LinearMap.lTensor_def, ← TensorProduct.map_id (R := F₂), map_groupFour,
    tensorMap_apply, P202Specs.AlexanderWhitney.totalBoundary,
    LinearMap.coe_mk, AddHom.coe_mk, modTwoTensorSign, map_add]
  simp only [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
  have hx := awAt_boundary X Y a c
  have hy := awAt_boundary X Y b d
  simp only [leftBoundary_as_map, rightBoundary_as_map] at hx hy
  rw [← hx, ← hy]
  simp only [TensorProduct.map_add_left, TensorProduct.map_add_right, LinearMap.add_apply, map_add, awAt, awComponentAt,
    JointGeometry.Homology.Specs.alexanderWhitney]
  abel


private theorem productTensor_cast (X Y : TopCat.{w}) {p q : ℕ} (h : p = q)
    (z : SingularTotal (productSpace X Y) (productSpace X Y) p) :
    productTensor X Y q (cast (congrArg (SingularTotal (productSpace X Y) (productSpace X Y)) h) z) =
      cast (congrArg (FourTensor X Y) h) (productTensor X Y p z) := by
  subst q
  rfl

set_option maxHeartbeats 500000 in
theorem diagonalViaProduct_equivariant : Specs.Expected.diagonalViaProduct_equivariant.{w} := by
  intro D hD
  refine ⟨?_, ?_, ?_⟩
  · intro i X Y X' Y' f g n x
    simp only [diagonalViaProduct_apply, productTensor_natural,
      FourTensor.singularHigherDiagonal_natural D hD]
  · intro X Y n
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, diagonalViaProduct_apply, productTensor_boundary,
      FourTensor.singularHigherDiagonal_chain D hD]
    rfl
  · intro i X Y n
    apply LinearMap.ext
    intro x
    cases n with
    | zero =>
      simp only [differential, FourTensor.Specs.norm, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.id_apply]
      have he := congrArg (productTensor X Y (0+i))
        (FourTensor.singularHigherDiagonal_equation_zero D hD (productSpace X Y) i x)
      simp only [← productTensor_boundary, map_add, ← productTensor_swap] at he
      exact he
    | succ n =>
      let h : n+(i+1) = n+1+i := by omega
      simp only [differential, FourTensor.Specs.norm, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.id_apply, cast_apply (V := FourTensor X Y) h]
      have he := congrArg (productTensor X Y (n+1+i))
        (FourTensor.singularHigherDiagonal_equation D hD (productSpace X Y) n i x)
      simp only [map_add, ← productTensor_boundary, ← productTensor_swap] at he
      have hc := productTensor_cast X Y h
        (singularHigherDiagonal D (productSpace X Y) n (i+1) (chainD (productSpace X Y) n x))
      erw [hc] at he
      exact he

private theorem include_chainClass_zero (X : TopCat.{w}) (s : Simplex X 0) :
    ((inclusion (singular X)).f 0).hom (chainClass (singular X) s) =
      (Finsupp.single s 1 : Chains F₂ X 0) := by
  have h := congrArg (fun f => f.f 0)
    (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap (freeChains (singular X)))
  rw [PInfty_f_0] at h
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (Finsupp.single s 1)

private theorem singularDiagonal_vertex (D : ∀ i, Operation.{w} i)
    (hD : IsAlexanderWhitney (D 0)) (X : TopCat.{w}) (s : Simplex X 0) :
    singularHigherDiagonal D X 0 0 (Finsupp.single s 1) ⟨(0,0),rfl⟩ =
      Finsupp.single s 1 ⊗ₜ[F₂] Finsupp.single s 1 := by
  let S := singular X
  have he : intervalInclusion 0 0 0 (by omega) = 𝟙 _ := by
    ext j
    simp [intervalInclusion]
  change TensorProduct.map ((inclusion S).f 0).hom ((inclusion S).f 0).hom
      (D 0 S 0 (chainClass S s) ⟨(0,0),rfl⟩) = _
  rw [hD S 0 s ⟨(0,0),rfl⟩]
  have hid : S.map (intervalInclusion 0 0 0 (by omega)).op s = s := by
    rw [he, op_id, S.map_id]
    rfl
  simp only [front, back, hid, TensorProduct.map_tmul]
  rw [include_chainClass_zero X s]

private theorem resolution_vertex_component (D : ∀ i, Operation.{w} i)
    (X Y : TopCat.{w}) (x : Chains F₂ (productSpace X Y) 0) :
    diagonalViaResolution D X Y 0 0 x ⟨0,0,0,0,rfl⟩ =
      TensorProduct.map
        ((LinearMap.proj ⟨(0,0),rfl⟩).comp (singularHigherDiagonal D X 0 0))
        ((LinearMap.proj ⟨(0,0),rfl⟩).comp (singularHigherDiagonal D Y 0 0))
        (awAt X Y 0 0 x) := by
  let r₀ : JointGeometry.Cartan.Specs.CartanIndex 0 := ⟨(0,0), by simp⟩
  change (∑ r ∈ (Finset.antidiagonal 0).attach, resolutionComponent D X Y 0 0
    ⟨0,0,0,0,rfl⟩ r) x = _
  rw [Finset.sum_eq_single r₀]
  · rfl
  · intro r _ hr
    exfalso
    apply hr
    apply Subtype.ext
    have h := Finset.mem_antidiagonal.mp r.property
    have ha : r.val.1 = 0 := by omega
    have hb : r.val.2 = 0 := by omega
    exact Prod.ext ha hb
  · simp only [Finset.mem_attach, not_true_eq_false, false_implies]

theorem diagonalViaProduct_vertex : Specs.Expected.diagonalViaProduct_vertex.{w} := by
  intro D hD X Y s
  funext k
  rcases k with ⟨a,b,c,d,h⟩
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  have hc : c = 0 := by omega
  have hd : d = 0 := by omega
  subst a b c d
  rw [resolution_vertex_component, diagonalViaProduct_apply]
  change groupFour (TensorProduct.map (awAt X Y 0 0) (awAt X Y 0 0)
    (singularHigherDiagonal D (productSpace X Y) 0 0 (Finsupp.single s 1) ⟨(0,0),rfl⟩)) = _
  have haw := P202.AlexanderWhitney.zero_endpoint F₂ X Y s
  change awAt X Y 0 0 (Finsupp.single s 1) = _ at haw
  simp only [singularDiagonal_vertex D hD, TensorProduct.map_tmul, haw,
    TensorProduct.tensorTensorTensorComm_tmul, LinearMap.comp_apply, LinearMap.proj_apply]

end JointGeometry.Cartan.ProductDiagonal
