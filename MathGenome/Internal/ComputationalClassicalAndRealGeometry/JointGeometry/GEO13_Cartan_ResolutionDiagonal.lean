import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cartan_ResolutionDiagonal
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan_FourTensor
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.NatAntidiagonal
noncomputable section

open CategoryTheory
open JointGeometry.HigherDiagonals.Specs (F₂ Operation Coherent)
open JointGeometry.Cartan.FourTensor.Specs
open JointGeometry.Cartan.Specs (CartanIndex)
open P202Specs.SingularChains (Chains)
open P202Specs.AlexanderWhitney (productSpace productMap Summand Diagonal aw totalMap
  totalBoundary leftBoundary rightBoundary)
open P202Specs.CupProduct (interchange)
open scoped TensorProduct

universe w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

namespace JointGeometry.Cartan.ResolutionDiagonal

private theorem twisted_natural (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    {X Y : TopCat.{w}} (f : X ⟶ Y) (n i a b : ℕ) (h : a+b = n+i) (t : Bool)
    (x : Chains F₂ X n) :
    TensorProduct.map (chainF f a) (chainF f b) (twistedDiagonalAt D X n i a b h t x) =
      twistedDiagonalAt D Y n i a b h t (chainF f n x) := by
  have hn := JointGeometry.Cartan.FourTensor.singularHigherDiagonal_natural D hD f n i x
  cases t
  · exact congrFun hn (⟨(a,b),h⟩ : Diagonal (n+i))
  · have hs := LinearMap.congr_fun
      (P202.CupProduct.interchange_natural F₂ f (n+i)) (singularHigherDiagonal D X n i x)
    change singularTensorMap f f (n+i) (interchange F₂ X (n+i)
      (singularHigherDiagonal D X n i x)) =
      interchange F₂ Y (n+i) (singularTensorMap f f (n+i) (singularHigherDiagonal D X n i x)) at hs
    rw [hn] at hs
    exact congrFun hs (⟨(a,b),h⟩ : Diagonal (n+i))

private theorem awAt_natural {X X' Y Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y')
    (p q : ℕ) (x : Chains F₂ (productSpace X Y) (p+q)) :
    TensorProduct.map (chainF f p) (chainF g q) (awAt X Y p q x) =
      awAt X' Y' p q (chainF (productMap f g) (p+q) x) := by
  exact congrFun (LinearMap.congr_fun (P202.AlexanderWhitney.naturality F₂ f g (p+q)) x)
    (⟨(p,q),rfl⟩ : Diagonal (p+q))

private theorem tensorResolutionComponent_natural (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    {X X' Y Y' : TopCat.{w}} (f : X ⟶ X') (g : Y ⟶ Y') (p q r s a b c d : ℕ)
    (hX : a+b = p+r) (hY : c+d = q+s) (x : Chains F₂ (productSpace X Y) (p+q)) :
    TensorProduct.map (TensorProduct.map (chainF f a) (chainF f b))
      (TensorProduct.map (chainF g c) (chainF g d))
      (tensorResolutionComponent D X Y p q r s a b c d hX hY x) =
      tensorResolutionComponent D X' Y' p q r s a b c d hX hY
        (chainF (productMap f g) (p+q) x) := by
  simp only [tensorResolutionComponent, LinearMap.comp_apply, ← awAt_natural]
  generalize awAt X Y p q x = z
  induction z using TensorProduct.inductionOn with
  | tmul u v => simp only [TensorProduct.map_tmul, twisted_natural D hD]
  | add u v hu hv => simp only [map_add, hu, hv]

private theorem chainRegrade_natural {X Y : TopCat.{w}} (f : X ⟶ Y)
    {m n : ℕ} (h : m = n) (x : Chains F₂ X m) :
    chainF f n (chainRegrade X h x) = chainRegrade Y h (chainF f m x) := by
  subst n
  rfl

theorem natural (D : ∀ i, Operation.{w} i) (hD : Coherent D) (i : ℕ) :
    ProductNatural (fun X Y m => diagonalViaResolution D X Y m i) := by
  intro X Y X' Y' f g m x
  funext k
  simp only [fourTensorMap, diagonalViaResolution, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  unfold resolutionComponent
  split_ifs
  · simp only [LinearMap.comp_apply, tensorResolutionComponent_natural D hD, chainRegrade_natural]
  all_goals simp


open private modTwoTensorSign from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan_FourTensor

private theorem totalBoundary_at (X Y : TopCat.{w}) (n p q : ℕ) (h : p+q = n)
    (z : SingularTotal X Y (n+1)) :
    totalBoundary F₂ X Y n z ⟨(p,q),h⟩ =
      leftBoundary F₂ X Y p q (z ⟨(p+1,q),by omega⟩) +
      rightBoundary F₂ X Y p q (z ⟨(p,q+1),by omega⟩) := by
  simp only [totalBoundary, LinearMap.coe_mk, AddHom.coe_mk, modTwoTensorSign]

private theorem awAt_regrade (X Y : TopCat.{w}) {m p q : ℕ} (h : p+q = m)
    (x : Chains F₂ (productSpace X Y) m) :
    awAt X Y p q (chainRegrade (productSpace X Y) h.symm x) =
      aw F₂ X Y m x ⟨(p,q),h⟩ := by
  subst m
  rfl

private def twist (X : TopCat.{w}) (n : ℕ) (t : Bool) :
    Module.End F₂ (SingularTotal X X n) :=
  if t then interchange F₂ X n else LinearMap.id

private theorem twist_add_interchange (X : TopCat.{w}) (n : ℕ) (t : Bool)
    (z : SingularTotal X X n) :
    twist X n t (z + interchange F₂ X n z) =
      twist X n t z + twist X n (!t) z := by
  cases t
  · rfl
  · simp only [twist, Bool.not_true, Bool.false_eq_true, ↓reduceIte, LinearMap.id_apply, map_add]
    exact congrArg (_ + ·) (LinearMap.congr_fun (P202.CupProduct.interchange_squared F₂ X n) z)

private theorem twist_boundary (X : TopCat.{w}) (n : ℕ) (t : Bool)
    (z : SingularTotal X X (n+1)) :
    totalBoundary F₂ X X n (twist X (n+1) t z) =
      twist X n t (totalBoundary F₂ X X n z) := by
  cases t
  · rfl
  · exact LinearMap.congr_fun (P202.CupProduct.interchange_boundary F₂ X n) z

private theorem twist_at (D : ∀ i, Operation.{w} i) (X : TopCat.{w}) (n i a b : ℕ)
    (h : a+b = n+i) (t : Bool) (x : Chains F₂ X n) :
    twist X (n+i) t (singularHigherDiagonal D X n i x) ⟨(a,b),h⟩ =
      twistedDiagonalAt D X n i a b h t x := by
  cases t <;> rfl

private theorem totalRegrade_at (X Y : TopCat.{w}) {n n' : ℕ} (h : n = n')
    (z : SingularTotal X Y n) (a b : ℕ) (hab : a+b = n') :
    (cast (congrArg (SingularTotal X Y) h) z) ⟨(a,b),hab⟩ =
      z ⟨(a,b),hab.trans h.symm⟩ := by
  subst n'
  rfl

private theorem twist_totalRegrade (X : TopCat.{w}) {n n' : ℕ} (h : n = n')
    (z : SingularTotal X X n) (t : Bool) :
    twist X n' t (cast (congrArg (SingularTotal X X) h) z) =
      cast (congrArg (SingularTotal X X) h) (twist X n t z) := by
  subst n'
  rfl

private theorem twisted_boundary_succ (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    (X : TopCat.{w}) (a b p r : ℕ) (h : a+b = p+1+r) (t : Bool)
    (x : Chains F₂ X (p+1)) :
    (leftBoundary F₂ X X a b
        (twistedDiagonalAt D X (p+1) (r+1) (a+1) b (by omega) t x) +
      rightBoundary F₂ X X a b
        (twistedDiagonalAt D X (p+1) (r+1) a (b+1) (by omega) t x)) +
      twistedDiagonalAt D X p (r+1) a b (by omega) t (chainD X p x) =
    twistedDiagonalAt D X (p+1) r a b h t x +
      twistedDiagonalAt D X (p+1) r a b h (!t) x := by
  have eq := JointGeometry.Cartan.FourTensor.singularHigherDiagonal_equation D hD X p r x
  have eq' := congrArg (twist X (p+1+r) t) eq
  rw [map_add, ← twist_boundary, twist_totalRegrade X (show p+(r+1) = p+1+r by omega), twist_add_interchange] at eq'
  have ev := congrFun eq' (⟨(a,b),h⟩ : Diagonal (p+1+r))
  simp only [Pi.add_apply, totalBoundary_at] at ev
  rw [totalRegrade_at X X (show p+(r+1) = p+1+r by omega)] at ev
  cases t <;> exact ev

private theorem twisted_boundary_zero (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    (X : TopCat.{w}) (a b r : ℕ) (h : a+b = r) (t : Bool) (x : Chains F₂ X 0) :
    leftBoundary F₂ X X a b (twistedDiagonalAt D X 0 (r+1) (a+1) b (by omega) t x) +
      rightBoundary F₂ X X a b (twistedDiagonalAt D X 0 (r+1) a (b+1) (by omega) t x) =
    twistedDiagonalAt D X 0 r a b (by omega) t x +
      twistedDiagonalAt D X 0 r a b (by omega) (!t) x := by
  have eq := JointGeometry.Cartan.FourTensor.singularHigherDiagonal_equation_zero D hD X r x
  have eq' := congrArg (twist X (0+r) t) eq
  rw [← twist_boundary, twist_add_interchange] at eq'
  have ev := congrFun eq' (⟨(a,b),by omega⟩ : Diagonal (0+r))
  simp only [Pi.add_apply, totalBoundary_at] at ev
  cases t <;> exact ev

private theorem twistedDiagonals_swap (D : ∀ i, Operation.{w} i) (X : TopCat.{w})
    (n i a b : ℕ) (h : a+b = n+i) (t : Bool) (x : Chains F₂ X n) :
    TensorProduct.comm F₂ (Chains F₂ X b) (Chains F₂ X a)
      (twistedDiagonalAt D X n i b a (by omega) t x) =
    twistedDiagonalAt D X n i a b h (!t) x := by
  let z := twist X (n+i) t (singularHigherDiagonal D X n i x)
  have hval : interchange F₂ X (n+i) z ⟨(a,b),h⟩ =
      TensorProduct.comm F₂ (Chains F₂ X b) (Chains F₂ X a)
        (z ⟨(b,a),by omega⟩) := modTwoTensorSign _ _
  rw [← twist_at, ← hval, ← twist_at]
  cases t
  · rfl
  · exact congrFun (LinearMap.congr_fun (P202.CupProduct.interchange_squared F₂ X (n+i))
      (singularHigherDiagonal D X n i x)) (⟨(a,b),h⟩ : Diagonal (n+i))


section Axis

variable {U V : Type*} [AddCommGroup U] [Module F₂ U] [AddCommGroup V] [Module F₂ V]

/-- A diagonal in one coordinate, with the neighboring factor mapped by g.
Each coordinate reads a single source component, or vanishes below degree zero. -/
private def axis (D : ∀ i, Operation.{w} i) (X : TopCat.{w})
    (g : U →ₗ[F₂] V) (a b r : ℕ) (t : Bool)
    (z : ∀ p, Chains F₂ X p ⊗[F₂] U) : Summand F₂ X X a b ⊗[F₂] V :=
  if h : r ≤ a+b then TensorProduct.map
    (twistedDiagonalAt D X (a+b-r) r a b (by omega) t) g (z (a+b-r)) else 0

private theorem axis_of_degree (D : ∀ i, Operation.{w} i) (X : TopCat.{w})
    (g : U →ₗ[F₂] V) (a b r : ℕ) (t : Bool)
    (z : ∀ p, Chains F₂ X p ⊗[F₂] U) {p : ℕ} (h : a+b = p+r) :
    axis D X g a b r t z =
      TensorProduct.map (twistedDiagonalAt D X p r a b h t) g (z p) := by
  have e : a+b-r = p := by omega
  subst p
  simp only [axis, dite_eq_left (show r ≤ a+b by omega)]

private theorem axis_succ (D : ∀ i, Operation.{w} i) (hD : Coherent D) (X : TopCat.{w})
    (g : U →ₗ[F₂] V) (a b r : ℕ) (t : Bool)
    (z : ∀ p, Chains F₂ X p ⊗[F₂] U) :
    ((leftBoundary F₂ X X a b).rTensor V) (axis D X g (a+1) b (r+1) t z) +
      ((rightBoundary F₂ X X a b).rTensor V) (axis D X g a (b+1) (r+1) t z) +
      axis D X g a b (r+1) t (fun p => ((chainD X p).rTensor U) (z (p+1))) =
    axis D X g a b r t z + axis D X g a b r (!t) z := by
  by_cases hr : r ≤ a+b
  · generalize he : a+b-r = p
    have hp : a+b = p+r := by omega
    rw [axis_of_degree D X g (a+1) b (r+1) t z (p := p) (by omega),
      axis_of_degree D X g a (b+1) (r+1) t z (p := p) (by omega),
      axis_of_degree D X g a b r t z hp, axis_of_degree D X g a b r (!t) z hp]
    cases p with
    | zero =>
      have hz : a+b = r := by omega
      simp only [axis, dite_eq_right (show ¬ r+1 ≤ a+b by omega), add_zero]
      generalize z 0 = v
      induction v using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, ← TensorProduct.add_tmul]
        rw [twisted_boundary_zero D hD X a b r hz]
      | add u v hu hv =>
        simp only [map_add] at *
        rw [add_add_add_comm, hu, hv, add_add_add_comm]
    | succ p =>
      rw [axis_of_degree D X g a b (r+1) t _ (p := p) (by omega)]

      generalize z (p+1) = v
      induction v using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, ← TensorProduct.add_tmul]
        rw [twisted_boundary_succ D hD X a b p r hp]
      | add u v hu hv =>
        simp only [map_add] at *
        convert congrArg₂ (· + ·) hu hv using 1 <;> abel
  · simp only [axis, dite_eq_right hr,
      dite_eq_right (show ¬ r+1 ≤ a+1+b by omega), dite_eq_right (show ¬ r+1 ≤ a+(b+1) by omega),
      dite_eq_right (show ¬ r+1 ≤ a+b by omega), map_zero, add_zero]

private theorem twisted_chain (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    (X : TopCat.{w}) (a b : ℕ) (t : Bool) (x : Chains F₂ X (a+b+1)) :
    leftBoundary F₂ X X a b
        (twistedDiagonalAt D X (a+b+1) 0 (a+1) b (by omega) t x) +
      rightBoundary F₂ X X a b
        (twistedDiagonalAt D X (a+b+1) 0 a (b+1) (by omega) t x) =
      twistedDiagonalAt D X (a+b) 0 a b rfl t (chainD X (a+b) x) := by
  have eq := JointGeometry.Cartan.FourTensor.singularHigherDiagonal_chain D hD X (a+b) x
  have eq' := congrArg (twist X (a+b) t) eq
  rw [← twist_boundary] at eq'
  have ev := congrFun eq' (⟨(a,b),rfl⟩ : Diagonal (a+b))
  rw [totalBoundary_at] at ev
  cases t <;> exact ev

private theorem axis_zero (D : ∀ i, Operation.{w} i) (hD : Coherent D) (X : TopCat.{w})
    (g : U →ₗ[F₂] V) (a b : ℕ) (t : Bool) (z : ∀ p, Chains F₂ X p ⊗[F₂] U) :
    ((leftBoundary F₂ X X a b).rTensor V) (axis D X g (a+1) b 0 t z) +
      ((rightBoundary F₂ X X a b).rTensor V) (axis D X g a (b+1) 0 t z) +
      axis D X g a b 0 t (fun p => ((chainD X p).rTensor U) (z (p+1))) = 0 := by
  rw [axis_of_degree D X g (a+1) b 0 t z (p := a+b+1) (by omega),
    axis_of_degree D X g a (b+1) 0 t z (p := a+b+1) (by omega),
    axis_of_degree D X g a b 0 t _ (p := a+b) rfl]

  generalize z (a+b+1) = v
  induction v using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, ← TensorProduct.add_tmul]
    rw [twisted_chain D hD X a b t, ZModModule.add_self, TensorProduct.zero_tmul]
  | add u v hu hv =>
    simp only [map_add] at *
    convert congrArg₂ (· + ·) hu hv using 1 <;> abel

end Axis


private abbrev Grid (X Y : TopCat.{w}) := ∀ p q, Summand F₂ X Y p q

private def gridTerm (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (a b c d r s : ℕ) (t u : Bool) (z : Grid X Y) :
    Summand F₂ X X a b ⊗[F₂] Summand F₂ Y Y c d :=
  if h : s ≤ c+d then
    axis D X (twistedDiagonalAt D Y (c+d-s) s c d (by omega) u) a b r t
      (fun p => z p (c+d-s))
  else 0

private def gridD₁ {X Y : TopCat.{w}} (z : Grid X Y) : Grid X Y :=
  fun p q => leftBoundary F₂ X Y p q (z (p+1) q)

private def gridD₂ {X Y : TopCat.{w}} (z : Grid X Y) : Grid X Y :=
  fun p q => rightBoundary F₂ X Y p q (z p (q+1))

private def leftResidual (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (a b c d r s : ℕ) (t u : Bool) (z : Grid X Y) :
    Summand F₂ X X a b ⊗[F₂] Summand F₂ Y Y c d :=
  ((leftBoundary F₂ X X a b).rTensor (Summand F₂ Y Y c d))
      (gridTerm D X Y (a+1) b c d r s t u z) +
    ((rightBoundary F₂ X X a b).rTensor (Summand F₂ Y Y c d))
      (gridTerm D X Y a (b+1) c d r s t u z) +
    gridTerm D X Y a b c d r s t u (gridD₁ z)

private def rightResidual (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (a b c d r s : ℕ) (t u : Bool) (z : Grid X Y) :
    Summand F₂ X X a b ⊗[F₂] Summand F₂ Y Y c d :=
  ((leftBoundary F₂ Y Y c d).lTensor (Summand F₂ X X a b))
      (gridTerm D X Y a b (c+1) d r s t u z) +
    ((rightBoundary F₂ Y Y c d).lTensor (Summand F₂ X X a b))
      (gridTerm D X Y a b c (d+1) r s t u z) +
    gridTerm D X Y a b c d r s t u (gridD₂ z)

private theorem leftResidual_succ (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    (X Y : TopCat.{w}) (a b c d r s : ℕ) (t u : Bool) (z : Grid X Y) :
    leftResidual D X Y a b c d (r+1) s t u z =
      gridTerm D X Y a b c d r s t u z + gridTerm D X Y a b c d r s (!t) u z := by
  by_cases hs : s ≤ c+d
  · simp only [leftResidual, gridTerm, dite_eq_left hs, gridD₁, leftBoundary]
    exact axis_succ D hD X _ a b r t _
  · simp [leftResidual, gridTerm, hs]

private theorem leftResidual_zero (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    (X Y : TopCat.{w}) (a b c d s : ℕ) (t u : Bool) (z : Grid X Y) :
    leftResidual D X Y a b c d 0 s t u z = 0 := by
  by_cases hs : s ≤ c+d
  · simp only [leftResidual, gridTerm, dite_eq_left hs, gridD₁, leftBoundary]
    exact axis_zero D hD X _ a b t _
  · simp [leftResidual, gridTerm, hs]

private def flipGrid {X Y : TopCat.{w}} (z : Grid X Y) : Grid Y X :=
  fun q p => TensorProduct.comm F₂ _ _ (z p q)

private theorem gridTerm_flip (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (a b c d r s : ℕ) (t u : Bool) (z : Grid X Y) :
    TensorProduct.comm F₂ _ _ (gridTerm D X Y a b c d r s t u z) =
      gridTerm D Y X c d a b s r u t (flipGrid z) := by
  by_cases hr : r ≤ a+b <;> by_cases hs : s ≤ c+d <;>
    simp [gridTerm, axis, hr, hs, flipGrid, TensorProduct.map_comm]

private theorem flipGrid_boundary {X Y : TopCat.{w}} (z : Grid X Y) :
    flipGrid (gridD₂ z) = gridD₁ (flipGrid z) := by
  funext q p
  exact (LinearMap.rTensor_comm (chainD Y q) (z p (q+1))).symm

private theorem rightResidual_flip (D : ∀ i, Operation.{w} i)
    (X Y : TopCat.{w}) (a b c d r s : ℕ) (t u : Bool) (z : Grid X Y) :
    TensorProduct.comm F₂ _ _ (rightResidual D X Y a b c d r s t u z) =
      leftResidual D Y X c d a b s r u t (flipGrid z) := by
  simp only [rightResidual, leftResidual, map_add, ← LinearMap.rTensor_comm,
    gridTerm_flip, flipGrid_boundary]

private theorem rightResidual_succ (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    (X Y : TopCat.{w}) (a b c d r s : ℕ) (t u : Bool) (z : Grid X Y) :
    rightResidual D X Y a b c d r (s+1) t u z =
      gridTerm D X Y a b c d r s t u z + gridTerm D X Y a b c d r s t (!u) z := by
  apply (TensorProduct.comm F₂ _ _).injective
  simp only [rightResidual_flip, leftResidual_succ D hD, map_add, gridTerm_flip]

private theorem rightResidual_zero (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    (X Y : TopCat.{w}) (a b c d r : ℕ) (t u : Bool) (z : Grid X Y) :
    rightResidual D X Y a b c d r 0 t u z = 0 := by
  apply (TensorProduct.comm F₂ _ _).injective
  simp only [rightResidual_flip, leftResidual_zero D hD, map_zero]


private def parity (r : ℕ) : Bool := r % 2 == 1

private theorem parity_succ (r : ℕ) : parity (r+1) = !parity r := by
  unfold parity
  by_cases h : r % 2 = 1
  · have h' : (r+1) % 2 = 0 := by omega
    simp [h, h']
  · have h₀ : r % 2 = 0 := by omega
    have h₁ : (r+1) % 2 = 1 := by omega
    simp [h₀, h₁]

private theorem gridTerm_add (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (a b c d r s : ℕ) (t u : Bool) (z z' : Grid X Y) :
    gridTerm D X Y a b c d r s t u (fun p q => z p q + z' p q) =
      gridTerm D X Y a b c d r s t u z + gridTerm D X Y a b c d r s t u z' := by
  by_cases hr : r ≤ a+b <;> by_cases hs : s ≤ c+d <;>
    simp [gridTerm, axis, hr, hs, map_add]

private def gridDiagonal (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (a b c d i : ℕ) (t : Bool) (z : Grid X Y) :
    Summand F₂ X X a b ⊗[F₂] Summand F₂ Y Y c d :=
  ∑ j ∈ Finset.antidiagonal i, gridTerm D X Y a b c d j.1 j.2 t
    (if t then !parity j.1 else parity j.1) z

private theorem grid_residual_sum (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    (X Y : TopCat.{w}) (a b c d i : ℕ) (z : Grid X Y) :
    (∑ j ∈ Finset.antidiagonal (i+1), leftResidual D X Y a b c d j.1 j.2 false (parity j.1) z) +
      (∑ j ∈ Finset.antidiagonal (i+1), rightResidual D X Y a b c d j.1 j.2 false (parity j.1) z) =
    gridDiagonal D X Y a b c d i false z + gridDiagonal D X Y a b c d i true z := by
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [leftResidual_zero D hD, rightResidual_zero D hD, zero_add,
    leftResidual_succ D hD, rightResidual_succ D hD, parity_succ, Bool.not_false,
    ← Finset.sum_add_distrib, gridDiagonal, Bool.false_eq_true, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro j _
  let x := gridTerm D X Y a b c d j.1 j.2 false (!parity j.1) z
  let y := gridTerm D X Y a b c d j.1 j.2 false (parity j.1) z
  let t := gridTerm D X Y a b c d j.1 j.2 true (!parity j.1) z
  change (x+t)+(y+x) = y+t
  rw [show (x+t)+(y+x) = (y+t)+(x+x) by abel, ZModModule.add_self x, add_zero]

private theorem grid_boundary_sum (D : ∀ i, Operation.{w} i)
    (X Y : TopCat.{w}) (a b c d i : ℕ) (z : Grid X Y) :
    (((leftBoundary F₂ X X a b).rTensor (Summand F₂ Y Y c d))
      (gridDiagonal D X Y (a+1) b c d i false z) +
    ((rightBoundary F₂ X X a b).rTensor (Summand F₂ Y Y c d))
      (gridDiagonal D X Y a (b+1) c d i false z) +
    ((leftBoundary F₂ Y Y c d).lTensor (Summand F₂ X X a b))
      (gridDiagonal D X Y a b (c+1) d i false z) +
    ((rightBoundary F₂ Y Y c d).lTensor (Summand F₂ X X a b))
      (gridDiagonal D X Y a b c (d+1) i false z)) +
    gridDiagonal D X Y a b c d i false (fun p q => gridD₁ z p q + gridD₂ z p q) =
    (∑ j ∈ Finset.antidiagonal i, leftResidual D X Y a b c d j.1 j.2 false (parity j.1) z) +
      (∑ j ∈ Finset.antidiagonal i, rightResidual D X Y a b c d j.1 j.2 false (parity j.1) z) := by
  unfold gridDiagonal leftResidual rightResidual
  simp only [map_sum, ← Finset.sum_add_distrib, Bool.false_eq_true, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro j _
  rw [gridTerm_add]
  abel


private theorem grid_differential (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    (X Y : TopCat.{w}) (a b c d i : ℕ) (z : Grid X Y) :
    (((leftBoundary F₂ X X a b).rTensor (Summand F₂ Y Y c d))
      (gridDiagonal D X Y (a+1) b c d (i+1) false z) +
    ((rightBoundary F₂ X X a b).rTensor (Summand F₂ Y Y c d))
      (gridDiagonal D X Y a (b+1) c d (i+1) false z) +
    ((leftBoundary F₂ Y Y c d).lTensor (Summand F₂ X X a b))
      (gridDiagonal D X Y a b (c+1) d (i+1) false z) +
    ((rightBoundary F₂ Y Y c d).lTensor (Summand F₂ X X a b))
      (gridDiagonal D X Y a b c (d+1) (i+1) false z)) +
    gridDiagonal D X Y a b c d (i+1) false (fun p q => gridD₁ z p q + gridD₂ z p q) =
    gridDiagonal D X Y a b c d i false z + gridDiagonal D X Y a b c d i true z := by
  rw [grid_boundary_sum, grid_residual_sum D hD]

/-- Extend a homogeneous tensor by zero in all other bidegrees. -/
private def embed {X Y : TopCat.{w}} {n : ℕ} (z : SingularTotal X Y n) : Grid X Y :=
  fun p q => if h : p+q = n then z ⟨(p,q),h⟩ else 0

private theorem embed_boundary {X Y : TopCat.{w}} {n : ℕ} (z : SingularTotal X Y (n+1)) :
    embed (totalBoundary F₂ X Y n z) = fun p q =>
      gridD₁ (embed z) p q + gridD₂ (embed z) p q := by
  funext p q
  by_cases h : p+q = n
  · simp only [embed, gridD₁, gridD₂, dite_eq_left h, totalBoundary_at,
      dite_eq_left (show p+1+q = n+1 by omega), dite_eq_left (show p+(q+1) = n+1 by omega)]
  · simp only [embed, gridD₁, gridD₂, dite_eq_right h,
      dite_eq_right (show p+1+q ≠ n+1 by omega), dite_eq_right (show p+(q+1) ≠ n+1 by omega),
      map_zero, add_zero]

private theorem embed_boundary_zero {X Y : TopCat.{w}} (z : SingularTotal X Y 0) :
    (fun p q => gridD₁ (embed z) p q + gridD₂ (embed z) p q) = (0 : Grid X Y) := by
  funext p q
  simp only [gridD₁, gridD₂, embed, dite_eq_right (show p+1+q ≠ 0 by omega),
    dite_eq_right (show p+(q+1) ≠ 0 by omega), map_zero, add_zero, Pi.zero_apply]

private theorem gridDiagonal_zero (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (a b c d i : ℕ) (t : Bool) :
    gridDiagonal D X Y a b c d i t 0 = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hr : j.1 ≤ a+b <;> by_cases hs : j.2 ≤ c+d <;> simp [gridTerm, axis, hr, hs]

private theorem resolution_as_grid (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (m i : ℕ) (k : FourSplit (m+i)) (x : Chains F₂ (productSpace X Y) m) :
    diagonalViaResolution D X Y m i x k =
      gridDiagonal D X Y k.x₁ k.x₂ k.y₁ k.y₂ i false (embed (aw F₂ X Y m x)) := by
  simp only [diagonalViaResolution, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, gridDiagonal,
    Bool.false_eq_true, ↓reduceIte]
  rw [← Finset.sum_attach (Finset.antidiagonal i)]
  apply Finset.sum_congr rfl
  intro j _
  have hj := Finset.mem_antidiagonal.mp j.property
  have hk := k.total
  by_cases hr : j.val.1 ≤ k.x₁+k.x₂ <;> by_cases hs : j.val.2 ≤ k.y₁+k.y₂
  · simp only [resolutionComponent, gridTerm, axis, dite_eq_left hr, dite_eq_left hs,
      tensorResolutionComponent, LinearMap.comp_apply, parity, embed,
      dite_eq_left (show (k.x₁+k.x₂-j.val.1)+(k.y₁+k.y₂-j.val.2) = m by omega)]
    rw [awAt_regrade]
  all_goals simp [resolutionComponent, gridTerm, axis, hr, hs]

private theorem gridTerm_of_degrees (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (a b c d r s : ℕ) (t u : Bool) (z : Grid X Y) {p q : ℕ}
    (hx : a+b = p+r) (hy : c+d = q+s) :
    gridTerm D X Y a b c d r s t u z =
      TensorProduct.map (twistedDiagonalAt D X p r a b hx t)
        (twistedDiagonalAt D Y q s c d hy u) (z p q) := by
  have hq : c+d-s = q := by omega
  subst q
  simp only [gridTerm, dite_eq_left (show s ≤ c+d by omega)]
  exact axis_of_degree D X _ a b r t _ hx

private theorem gridTerm_swap (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (a b c d r s : ℕ) (t u : Bool) (z : Grid X Y) :
    TensorProduct.map (TensorProduct.comm F₂ (Chains F₂ X b) (Chains F₂ X a)).toLinearMap
      (TensorProduct.comm F₂ (Chains F₂ Y d) (Chains F₂ Y c)).toLinearMap
      (gridTerm D X Y b a d c r s t u z) =
    gridTerm D X Y a b c d r s (!t) (!u) z := by
  by_cases hr : r ≤ a+b <;> by_cases hs : s ≤ c+d
  · let p := a+b-r
    let q := c+d-s
    have hp : a+b = p+r := by dsimp [p]; omega
    have hq : c+d = q+s := by dsimp [q]; omega
    rw [gridTerm_of_degrees D X Y b a d c r s t u z (p := p) (q := q) (by omega) (by omega),
      gridTerm_of_degrees D X Y a b c d r s (!t) (!u) z hp hq]
    generalize z p q = v
    induction v using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe]
      rw [twistedDiagonals_swap D X p r a b hp t x,
        twistedDiagonals_swap D Y q s c d hq u y]
    | add x y hx hy => simp only [map_add, hx, hy]
  all_goals
    have hr' : r ≤ b+a ↔ r ≤ a+b := by omega
    have hs' : s ≤ d+c ↔ s ≤ c+d := by omega
    simp [gridTerm, axis, hr, hs, hr', hs']


private theorem resolution_swap_as_grid (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (m i : ℕ) (k : FourSplit (m+i)) (x : Chains F₂ (productSpace X Y) m) :
    fourTensorSwap X Y (m+i) (diagonalViaResolution D X Y m i x) k =
      gridDiagonal D X Y k.x₁ k.x₂ k.y₁ k.y₂ i true (embed (aw F₂ X Y m x)) := by
  simp only [fourTensorSwap, LinearMap.coe_mk, AddHom.coe_mk, resolution_as_grid,
    gridDiagonal, Bool.false_eq_true, ↓reduceIte, map_sum, gridTerm_swap, Bool.not_false]

private theorem resolution_differential_at (D : ∀ i, Operation.{w} i) (hD : Coherent D)
    (X Y : TopCat.{w}) (m i : ℕ) (x : Chains F₂ (productSpace X Y) m)
    (k : FourSplit (m+i)) :
    let z := embed (aw F₂ X Y m x)
    fourTensorBoundary X Y (m+i) (diagonalViaResolution D X Y m (i+1) x) k +
      gridDiagonal D X Y k.x₁ k.x₂ k.y₁ k.y₂ (i+1) false
        (fun p q => gridD₁ z p q + gridD₂ z p q) =
    diagonalViaResolution D X Y m i x k +
      fourTensorSwap X Y (m+i) (diagonalViaResolution D X Y m i x) k := by
  dsimp only
  rw [resolution_swap_as_grid]
  simp only [fourTensorBoundary, LinearMap.coe_mk, AddHom.coe_mk, resolution_as_grid]
  exact grid_differential D hD X Y k.x₁ k.x₂ k.y₁ k.y₂ i _

private theorem resolution_regrade_at (D : ∀ i, Operation.{w} i) (X Y : TopCat.{w})
    (m i n : ℕ) (h : m+i = n) (x : Chains F₂ (productSpace X Y) m) (k : FourSplit n) :
    (cast (congrArg (fun j => Chains F₂ (productSpace X Y) m →ₗ[F₂] FourTensor X Y j) h)
      (diagonalViaResolution D X Y m i)) x k =
    gridDiagonal D X Y k.x₁ k.x₂ k.y₁ k.y₂ i false (embed (aw F₂ X Y m x)) := by
  subst n
  exact resolution_as_grid D X Y m i k x

theorem chain (D : ∀ i, Operation.{w} i) (hD : Coherent D) (X Y : TopCat.{w}) (n : ℕ) :
    (fourTensorBoundary X Y n).comp (diagonalViaResolution D X Y (n+1) 0) =
      (diagonalViaResolution D X Y n 0).comp (chainD (productSpace X Y) n) := by
  apply LinearMap.ext
  intro x
  funext k
  apply eq_of_sub_eq_zero
  rw [sub_eq_add_neg, ZModModule.neg_eq_self]
  have hw := LinearMap.congr_fun (P202.AlexanderWhitney.chain_identity F₂ X Y n) x
  change totalBoundary F₂ X Y n (aw F₂ X Y (n+1) x) =
    aw F₂ X Y n (chainD (productSpace X Y) n x) at hw
  change fourTensorBoundary X Y n (diagonalViaResolution D X Y (n+1) 0 x) k +
    diagonalViaResolution D X Y n 0 (chainD (productSpace X Y) n x) k = 0
  simp only [fourTensorBoundary, LinearMap.coe_mk, AddHom.coe_mk, resolution_as_grid]
  rw [← hw, embed_boundary, grid_boundary_sum]
  simp [leftResidual_zero D hD, rightResidual_zero D hD]

theorem generator (D : ∀ i, Operation.{w} i) (hD : Coherent D) (i : ℕ)
    (X Y : TopCat.{w}) (n : ℕ) :
    differential (fun A B m => diagonalViaResolution D A B m (i+1)) X Y n =
      JointGeometry.Cartan.FourTensor.Specs.norm (fun A B m => diagonalViaResolution D A B m i) X Y n := by
  apply LinearMap.ext
  intro x
  funext k
  cases n with
  | zero =>
    have h := resolution_differential_at D hD X Y 0 i x k
    dsimp only at h
    rw [embed_boundary_zero, gridDiagonal_zero, add_zero] at h
    exact h
  | succ n =>
    have h := resolution_differential_at D hD X Y (n+1) i x k
    dsimp only at h
    have haw := LinearMap.congr_fun (P202.AlexanderWhitney.chain_identity F₂ X Y n) x
    change totalBoundary F₂ X Y n (aw F₂ X Y (n+1) x) =
      aw F₂ X Y n (chainD (productSpace X Y) n x) at haw
    rw [← embed_boundary, haw] at h
    simp only [differential, JointGeometry.Cartan.FourTensor.Specs.norm, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, Pi.add_apply]
    rw [resolution_regrade_at D X Y n (i+1) (n+1+i)
      (show n+(i+1) = n+1+i by omega)]
    exact h

theorem equivariant : Specs.equivariant.{w} := by
  intro D hD
  exact ⟨natural D hD, chain D hD, generator D hD⟩

end JointGeometry.Cartan.ResolutionDiagonal
