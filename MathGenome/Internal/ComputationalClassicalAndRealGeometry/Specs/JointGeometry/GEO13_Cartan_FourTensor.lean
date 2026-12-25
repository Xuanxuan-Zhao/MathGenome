import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cartan

/-! Ordinary mod-two singular chain interfaces for the Cartan comparison. -/

noncomputable section

open CategoryTheory
open JointGeometry.HigherDiagonals.Specs
  (F₂ Operation Coherent C singular inclusion projection totalBoundary)
open JointGeometry.Cartan.Specs (CartanIndex)
open JointGeometry.Homology.Specs (alexanderWhitney)
open P202Specs.SingularChains (Chains chainMap boundary)
open P202Specs.AlexanderWhitney (productSpace productMap Summand Diagonal)
open scoped TensorProduct

universe w

set_option linter.dupNamespace false

namespace JointGeometry.Cartan.FourTensor.Specs

abbrev chainF {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    Chains F₂ X n →ₗ[F₂] Chains F₂ Y n := ((chainMap F₂ F₂ f).f n).hom

abbrev chainD (X : TopCat.{w}) (n : ℕ) : Chains F₂ X (n+1) →ₗ[F₂] Chains F₂ X n :=
  boundary F₂ F₂ X n

abbrev NormalizedTotal := JointGeometry.HigherDiagonals.Specs.Total
abbrev SingularTotal := P202Specs.AlexanderWhitney.Total F₂

/-- Include both Moore factors into the ordinary singular tensor complex. -/
def singularTensorInclusion (X : TopCat.{w}) (n : ℕ) :
    NormalizedTotal (singular X) n →ₗ[F₂] P202Specs.AlexanderWhitney.Total F₂ X X n where
  toFun z i := TensorProduct.map ((inclusion (singular X)).f i.val.1).hom
    ((inclusion (singular X)).f i.val.2).hom (z i)
  map_add' z y := by funext i; exact map_add _ _ _
  map_smul' r z := by
    funext i
    exact map_smul (TensorProduct.map ((inclusion (singular X)).f i.val.1).hom
      ((inclusion (singular X)).f i.val.2).hom) r (z i)

/-- Higher diagonal transported to ordinary chains on both source and target. -/
def singularHigherDiagonal (D : ∀ i, Operation.{w} i) (X : TopCat.{w}) (n i : ℕ) :
    Chains F₂ X n →ₗ[F₂] P202Specs.AlexanderWhitney.Total F₂ X X (n+i) :=
  (singularTensorInclusion X (n+i)).comp
    ((D i (singular X) n).comp ((projection (singular X)).f n).hom)

def awAt (X Y : TopCat.{w}) (p q : ℕ) :
    Chains F₂ (productSpace X Y) (p+q) →ₗ[F₂] Summand F₂ X Y p q :=
  (LinearMap.proj (R := F₂)
    (φ := fun i : Diagonal (p+q) => Summand F₂ X Y i.val.1 i.val.2)
    ⟨(p,q),rfl⟩).comp (alexanderWhitney F₂ X Y (p+q))

/-- The product-space higher diagonal followed by AW on each output.
The middle factors are interchanged to put the two copies of X together. -/
def productDiagonalComponent (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (m i a b c d : ℕ) (h : (a+c)+(b+d) = m+i) :
    Chains F₂ (productSpace X Y) m →ₗ[F₂]
      Summand F₂ X X a b ⊗[F₂] Summand F₂ Y Y c d :=
  (TensorProduct.tensorTensorTensorComm F₂ (Chains F₂ X a) (Chains F₂ Y c)
      (Chains F₂ X b) (Chains F₂ Y d)).toLinearMap.comp
    ((TensorProduct.map (awAt X Y a c) (awAt X Y b d)).comp
      ((LinearMap.proj (R := F₂)
        (φ := fun j : Diagonal (m+i) => Summand F₂ (productSpace X Y) (productSpace X Y) j.val.1 j.val.2)
        ⟨(a+c,b+d),h⟩).comp (singularHigherDiagonal D (productSpace X Y) m i)))

def twistedDiagonalAt (D : ∀ i, Operation.{w} i) (X : TopCat.{w})
    (n i a b : ℕ) (h : a+b = n+i) (twist : Bool) :
    Chains F₂ X n →ₗ[F₂] Summand F₂ X X a b :=
  (LinearMap.proj (R := F₂) (φ := fun j : Diagonal (n+i) => Summand F₂ X X j.val.1 j.val.2)
    ⟨(a,b),h⟩).comp
    (if twist then (P202Specs.CupProduct.interchange F₂ X (n+i)).comp (singularHigherDiagonal D X n i)
      else singularHigherDiagonal D X n i)

/-- A single contribution of the resolution diagonal with indices (r,s).
The second pair of outputs is swapped when r is odd. -/
def tensorResolutionComponent (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (p q r s a b c d : ℕ) (hX : a+b = p+r) (hY : c+d = q+s) :
    Chains F₂ (productSpace X Y) (p+q) →ₗ[F₂]
      Summand F₂ X X a b ⊗[F₂] Summand F₂ Y Y c d :=
  (TensorProduct.map (twistedDiagonalAt D X p r a b hX false)
    (twistedDiagonalAt D Y q s c d hY (r % 2 == 1))).comp (awAt X Y p q)

/-- Four singular degrees, in the order X, X, Y, Y. -/
structure FourSplit (n : ℕ) where
  x₁ : ℕ
  x₂ : ℕ
  y₁ : ℕ
  y₂ : ℕ
  total : (x₁+x₂)+(y₁+y₂) = n

abbrev FourTensor (X Y : TopCat.{w}) (n : ℕ) :=
  (k : FourSplit n) → Summand F₂ X X k.x₁ k.x₂ ⊗[F₂] Summand F₂ Y Y k.y₁ k.y₂

def diagonalViaProduct (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w}) (m i : ℕ) :
    Chains F₂ (productSpace X Y) m →ₗ[F₂] FourTensor X Y (m+i) where
  toFun x k := productDiagonalComponent D X Y m i k.x₁ k.x₂ k.y₁ k.y₂
    (by have := k.total; omega) x
  map_add' x y := by funext k; exact map_add _ _ _
  map_smul' r x := by
    funext k
    exact map_smul (productDiagonalComponent D X Y m i k.x₁ k.x₂ k.y₁ k.y₂
      (by have := k.total; omega)) r x

def chainRegrade (X : TopCat.{w}) {m n : ℕ} (h : m = n) :
    Chains F₂ X m →ₗ[F₂] Chains F₂ X n := h ▸ LinearMap.id

def resolutionComponent (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w}) (m i : ℕ)
    (k : FourSplit (m+i)) (r : CartanIndex i) :
    Chains F₂ (productSpace X Y) m →ₗ[F₂]
      Summand F₂ X X k.x₁ k.x₂ ⊗[F₂] Summand F₂ Y Y k.y₁ k.y₂ :=
  if hX : r.val.1 ≤ k.x₁+k.x₂ then
    if hY : r.val.2 ≤ k.y₁+k.y₂ then
      (tensorResolutionComponent D X Y (k.x₁+k.x₂-r.val.1) (k.y₁+k.y₂-r.val.2)
        r.val.1 r.val.2 k.x₁ k.x₂ k.y₁ k.y₂ (by omega) (by omega)).comp
        (chainRegrade (productSpace X Y) (by
          have hs := Finset.mem_antidiagonal.mp r.property
          have ht := k.total
          omega))
    else 0
  else 0

/-- The product diagonal obtained by AW on the source and the twisted
diagonal on the resolution. Negative source degrees contribute zero. -/
def diagonalViaResolution (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w}) (m i : ℕ) :
    Chains F₂ (productSpace X Y) m →ₗ[F₂] FourTensor X Y (m+i) where
  toFun x k := (Finset.sum (Finset.antidiagonal i).attach (resolutionComponent D X Y m i k)) x
  map_add' x y := by funext k; exact map_add _ _ _
  map_smul' r x := by
    funext k
    exact map_smul (Finset.sum (Finset.antidiagonal i).attach (resolutionComponent D X Y m i k)) r x

/-- The unsigned differential on the four tensor factors over F₂. -/
def fourTensorBoundary (X Y : TopCat.{w}) (n : ℕ) :
    FourTensor X Y (n+1) →ₗ[F₂] FourTensor X Y n where
  toFun z k :=
    ((P202Specs.AlexanderWhitney.leftBoundary F₂ X X k.x₁ k.x₂).rTensor
      (Summand F₂ Y Y k.y₁ k.y₂))
      (z ⟨k.x₁+1,k.x₂,k.y₁,k.y₂, by have := k.total; omega⟩) +
    ((P202Specs.AlexanderWhitney.rightBoundary F₂ X X k.x₁ k.x₂).rTensor
      (Summand F₂ Y Y k.y₁ k.y₂))
      (z ⟨k.x₁,k.x₂+1,k.y₁,k.y₂, by have := k.total; omega⟩) +
    ((P202Specs.AlexanderWhitney.leftBoundary F₂ Y Y k.y₁ k.y₂).lTensor
      (Summand F₂ X X k.x₁ k.x₂))
      (z ⟨k.x₁,k.x₂,k.y₁+1,k.y₂, by have := k.total; omega⟩) +
    ((P202Specs.AlexanderWhitney.rightBoundary F₂ Y Y k.y₁ k.y₂).lTensor
      (Summand F₂ X X k.x₁ k.x₂))
      (z ⟨k.x₁,k.x₂,k.y₁,k.y₂+1, by have := k.total; omega⟩)
  map_add' z w := by
    funext k
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' r z := by
    funext k
    simp only [Pi.smul_apply, map_smul, smul_add, RingHom.id_apply]

/-- The diagonal action on the two pairs of chains. -/
def fourTensorSwap (X Y : TopCat.{w}) (n : ℕ) :
    FourTensor X Y n →ₗ[F₂] FourTensor X Y n where
  toFun z k :=
    TensorProduct.map (TensorProduct.comm F₂ (Chains F₂ X k.x₂) (Chains F₂ X k.x₁)).toLinearMap
      (TensorProduct.comm F₂ (Chains F₂ Y k.y₂) (Chains F₂ Y k.y₁)).toLinearMap
      (z ⟨k.x₂,k.x₁,k.y₂,k.y₁, by have := k.total; omega⟩)
  map_add' z w := by funext k; exact map_add _ _ _
  map_smul' r z := by
    funext k
    exact map_smul (TensorProduct.map
      (TensorProduct.comm F₂ (Chains F₂ X k.x₂) (Chains F₂ X k.x₁)).toLinearMap
      (TensorProduct.comm F₂ (Chains F₂ Y k.y₂) (Chains F₂ Y k.y₁)).toLinearMap) r _

/-- Apply one space map to each occurrence of X and another to each occurrence of Y. -/
def fourTensorMap {X Y X' Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ) :
    FourTensor X Y n →ₗ[F₂] FourTensor X' Y' n where
  toFun z k :=
    TensorProduct.map (TensorProduct.map (chainF f k.x₁) (chainF f k.x₂))
      (TensorProduct.map (chainF g k.y₁) (chainF g k.y₂)) (z k)
  map_add' z y := by funext k; exact map_add _ _ _
  map_smul' r z := by
    funext k
    exact map_smul (TensorProduct.map (TensorProduct.map (chainF f k.x₁) (chainF f k.x₂))
      (TensorProduct.map (chainF g k.y₁) (chainF g k.y₂))) r _

/-- Independent postcomposition in both factors of the ordinary singular tensor. -/
abbrev singularTensorMap := @P202Specs.AlexanderWhitney.totalMap F₂ _

abbrev Family (i : ℕ) :=
  ∀ (X Y : TopCat.{w}) (n : ℕ), Chains F₂ (productSpace X Y) n →ₗ[F₂] FourTensor X Y (n+i)

def ProductNatural {i : ℕ} (F : Family.{w} i) : Prop :=
  ∀ {X Y X' Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ)
    (x : Chains F₂ (productSpace X Y) n),
    fourTensorMap f g (n+i) (F X Y n x) = F X' Y' n (chainF (productMap f g) n x)

/-- The degree-lowering differential on families, including its degree-zero source case. -/
def differential {i : ℕ} (F : Family.{w} (i+1)) : Family.{w} i :=
  fun X Y n => match n with
  | 0 => (fourTensorBoundary X Y (0+i)).comp (F X Y 0)
  | n+1 => (fourTensorBoundary X Y (n+1+i)).comp (F X Y (n+1)) +
      (cast (congrArg (fun k => Chains F₂ (productSpace X Y) n →ₗ[F₂] FourTensor X Y k)
        (show n+(i+1) = n+1+i by omega)) (F X Y n)).comp (chainD (productSpace X Y) n)

def norm {i : ℕ} (F : Family.{w} i) : Family.{w} i :=
  fun X Y n => (LinearMap.id + fourTensorSwap X Y (n+i)).comp (F X Y n)

/-- Generator equations for an equivariant map out of the free swap resolution. -/
def EquivariantFamily (F : ∀ i, Family.{w} i) : Prop :=
  (∀ i, ProductNatural (F i)) ∧
  (∀ X Y n, (fourTensorBoundary X Y n).comp (F 0 X Y (n+1)) =
    (F 0 X Y n).comp (chainD (productSpace X Y) n)) ∧
  (∀ i X Y n, differential (F (i+1)) X Y n = norm (F i) X Y n)

/-- Generator equations of a natural equivariant homotopy from F to G. In characteristic
two the difference of the two maps is written as their sum. -/
def HomotopyEquations (F G : ∀ i, Family.{w} i) (H : ∀ i, Family.{w} (i+1)) : Prop :=
  (∀ i, ProductNatural (H i)) ∧
  (∀ X Y n, differential (H 0) X Y n = F 0 X Y n + G 0 X Y n) ∧
  (∀ i X Y n, differential (H (i+1)) X Y n + norm (H i) X Y n =
    F (i+1) X Y n + G (i+1) X Y n)

namespace Expected

def fourTensorBoundary_square : Prop :=
  ∀ (X Y : TopCat.{w}) (n : ℕ) (z : FourTensor X Y (n+2)),
    fourTensorBoundary X Y n (fourTensorBoundary X Y (n+1) z) = 0

def fourTensorSwap_square : Prop :=
  ∀ (X Y : TopCat.{w}) (n : ℕ) (z : FourTensor X Y n),
    fourTensorSwap X Y n (fourTensorSwap X Y n z) = z

def fourTensorSwap_boundary : Prop :=
  ∀ (X Y : TopCat.{w}) (n : ℕ) (z : FourTensor X Y (n+1)),
    fourTensorBoundary X Y n (fourTensorSwap X Y (n+1) z) =
      fourTensorSwap X Y n (fourTensorBoundary X Y n z)

def fourTensorMap_comp : Prop :=
  ∀ {X Y X' Y' X'' Y'' : TopCat.{w}}
    (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') (n : ℕ)
    (z : FourTensor X Y n),
    fourTensorMap f' g' n (fourTensorMap f g n z) = fourTensorMap (f ≫ f') (g ≫ g') n z

def fourTensorMap_id : Prop :=
  ∀ (X Y : TopCat.{w}) (n : ℕ) (z : FourTensor X Y n),
    fourTensorMap (𝟙 X) (𝟙 Y) n z = z

def fourTensorMap_boundary : Prop :=
  ∀ {X Y X' Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ)
    (z : FourTensor X Y (n+1)),
    fourTensorBoundary X' Y' n (fourTensorMap f g (n+1) z) =
      fourTensorMap f g n (fourTensorBoundary X Y n z)

def fourTensorMap_swap : Prop :=
  ∀ {X Y X' Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y') (n : ℕ)
    (z : FourTensor X Y n),
    fourTensorMap f g n (fourTensorSwap X Y n z) =
      fourTensorSwap X' Y' n (fourTensorMap f g n z)

def singularTensorInclusion_boundary : Prop :=
  ∀ (X : TopCat.{w}) (n : ℕ) (z : NormalizedTotal (singular X) (n+1)),
    P202Specs.AlexanderWhitney.totalBoundary F₂ X X n (singularTensorInclusion X (n+1) z) =
      singularTensorInclusion X n (totalBoundary (singular X) n z)

def singularTensorInclusion_swap : Prop :=
  ∀ (X : TopCat.{w}) (n : ℕ) (z : NormalizedTotal (singular X) n),
    singularTensorInclusion X n (JointGeometry.HigherDiagonals.Specs.swap (singular X) n z) =
      P202Specs.CupProduct.interchange F₂ X n (singularTensorInclusion X n z)

def singularHigherDiagonal_equation : Prop :=
  ∀ (D : ∀ i, Operation.{w} i) (_hD : Coherent D)
    (X : TopCat.{w}) (n i : ℕ) (x : Chains F₂ X (n+1)),
    P202Specs.AlexanderWhitney.totalBoundary F₂ X X (n+1+i)
      (singularHigherDiagonal D X (n+1) (i+1) x) +
        cast (congrArg (P202Specs.AlexanderWhitney.Total F₂ X X)
          (show n+(i+1) = n+1+i by omega))
          (singularHigherDiagonal D X n (i+1) (P202Specs.SingularChains.boundary F₂ F₂ X n x)) =
      singularHigherDiagonal D X (n+1) i x +
        P202Specs.CupProduct.interchange F₂ X (n+1+i) (singularHigherDiagonal D X (n+1) i x)

def FourSplit_type :=
  ℕ → Type

abbrev FourSplit_value : FourSplit_type := FourSplit

def FourTensor_type :=
  TopCat.{w} → TopCat.{w} → ℕ → Type w

def fourTensorBoundary_type :=
  ∀ (X Y : TopCat.{w}) (n : ℕ), FourTensor X Y (n+1) →ₗ[F₂] FourTensor X Y n

def fourTensorSwap_type :=
  ∀ (X Y : TopCat.{w}) (n : ℕ), FourTensor X Y n →ₗ[F₂] FourTensor X Y n

def fourTensorMap_type :=
  ∀ {X Y X' Y' : TopCat.{w}} (_f : X ⟶ X') (_g : Y ⟶ Y') (n : ℕ), FourTensor X Y n →ₗ[F₂] FourTensor X' Y' n

def singularHigherDiagonal_type :=
  ∀ (_D : ∀ i, Operation.{w} i) (X : TopCat.{w}) (n i : ℕ), Chains F₂ X n →ₗ[F₂] SingularTotal X X (n+i)

def singularTensorInclusion_type :=
  ∀ (X : TopCat.{w}) (n : ℕ), NormalizedTotal (singular X) n →ₗ[F₂] SingularTotal X X n

def singularTensorMap_type :=
  ∀ {X X' Y Y' : TopCat.{w}} (_f : X ⟶ X') (_g : Y ⟶ Y') (n : ℕ), SingularTotal X Y n →ₗ[F₂] SingularTotal X' Y' n

def diagonalViaProduct_type :=
  ∀ (_D : ∀ i, Operation.{w} i) (X Y : TopCat.{w}) (n i : ℕ), Chains F₂ (productSpace X Y) n →ₗ[F₂] FourTensor X Y (n+i)

def diagonalViaResolution_type :=
  ∀ (_D : ∀ i, Operation.{w} i) (X Y : TopCat.{w}) (n i : ℕ), Chains F₂ (productSpace X Y) n →ₗ[F₂] FourTensor X Y (n+i)

def EquivariantFamily_type :=
  (∀ i, Family.{w} i) → Prop

def HomotopyEquations_type :=
  (∀ i, Family.{w} i) → (∀ i, Family.{w} i) → (∀ i, Family.{w} (i+1)) → Prop

def singularHigherDiagonal_chain : Prop :=
  ∀ (D : ∀ i, Operation.{w} i) (_hD : Coherent D) (X : TopCat.{w}) (n : ℕ)
    (x : Chains F₂ X (n+1)),
    P202Specs.AlexanderWhitney.totalBoundary F₂ X X n (singularHigherDiagonal D X (n+1) 0 x) =
      singularHigherDiagonal D X n 0 (chainD X n x)

def singularHigherDiagonal_equation_zero : Prop :=
  ∀ (D : ∀ i, Operation.{w} i) (_hD : Coherent D) (X : TopCat.{w}) (i : ℕ)
    (x : Chains F₂ X 0),
    P202Specs.AlexanderWhitney.totalBoundary F₂ X X (0+i) (singularHigherDiagonal D X 0 (i+1) x) =
      singularHigherDiagonal D X 0 i x +
        P202Specs.CupProduct.interchange F₂ X (0+i) (singularHigherDiagonal D X 0 i x)

def singularHigherDiagonal_natural : Prop :=
  ∀ (D : ∀ i, Operation.{w} i) (_hD : Coherent D) {X Y : TopCat.{w}} (f : X ⟶ Y)
    (n i : ℕ) (x : Chains F₂ X n),
    singularTensorMap f f (n+i) (singularHigherDiagonal D X n i x) =
      singularHigherDiagonal D Y n i (chainF f n x)

end Expected
end JointGeometry.Cartan.FourTensor.Specs
