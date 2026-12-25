import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_ProductDiagonal

/-! The relative shuffle for the product characteristic disks and the two fibers. -/

noncomputable section

open CategoryTheory Set
open scoped TensorProduct
universe u

namespace JointGeometry.PathSerre.RelativeShuffleSpecs

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.PathLayers.Specs (Cell disk emptyPair characteristic skeletonBelow)
open JointGeometry.Homology.Specs (Pair HR relativeHomologyFunctor)
open Top03Specs.HomologyCrossProduct (unionPair homologyCrossProduct)
open ProductDiagonalSpecs (WeakProduct baseProductStage)

private def splitCoordinates (i j : ℕ) :
    (Fin (i+j) → ℝ) ≃ₜ ((Fin i → ℝ) × (Fin j → ℝ)) where
  toFun x := (fun a => x (Fin.castAdd j a), fun b => x (Fin.natAdd i b))
  invFun x := Fin.append x.1 x.2
  left_inv x := funext (Fin.addCases_castAdd_natAdd x)
  right_inv x := Prod.ext (funext fun a => Fin.append_left _ _ a)
    (funext fun b => Fin.append_right _ _ b)
  continuous_toFun := (continuous_pi fun _ => continuous_apply _).prodMk
    (continuous_pi fun _ => continuous_apply _)
  continuous_invFun := by
    apply continuous_pi
    intro a
    induction a using Fin.addCases with
    | left b => simpa only [Fin.append_left, Function.comp_def] using
        (continuous_apply b).comp continuous_fst
    | right b => simpa only [Fin.append_right, Function.comp_def] using
        (continuous_apply b).comp continuous_snd

private theorem splitClosed (i j : ℕ) (x : Fin (i+j) → ℝ) :
    x ∈ Metric.closedBall 0 1 ↔
      splitCoordinates i j x ∈ Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1 := by
  simp only [closedBall_pi _ zero_le_one, mem_univ_pi, Pi.zero_apply, mem_prod]
  change (∀ a, x a ∈ _) ↔ (∀ a, x (Fin.castAdd j a) ∈ _) ∧
    (∀ b, x (Fin.natAdd i b) ∈ _)
  exact ⟨fun h => ⟨fun a => h _, fun b => h _⟩,
    fun h a => Fin.addCases (fun b => h.1 b) (fun b => h.2 b) a⟩

private theorem splitOpen (i j : ℕ) (x : Fin (i+j) → ℝ) :
    x ∈ Metric.ball 0 1 ↔
      splitCoordinates i j x ∈ Metric.ball 0 1 ×ˢ Metric.ball 0 1 := by
  simp only [ball_pi _ zero_lt_one, mem_univ_pi, Pi.zero_apply, mem_prod]
  change (∀ a, x a ∈ _) ↔ (∀ a, x (Fin.castAdd j a) ∈ _) ∧
    (∀ b, x (Fin.natAdd i b) ∈ _)
  exact ⟨fun h => ⟨fun a => h _, fun b => h _⟩,
    fun h a => Fin.addCases (fun b => h.1 b) (fun b => h.2 b) a⟩

private def diskSplit (i j : ℕ) :
    (disk.{u} (i+j)).space ≃ₜ (unionPair (disk.{u} i) (disk.{u} j)).space :=
  Homeomorph.ulift.trans (((splitCoordinates i j).subtype (splitClosed i j)).trans
    ((Homeomorph.Set.prod _ _).trans (Homeomorph.ulift.symm.prodCongr Homeomorph.ulift.symm)))

private theorem diskSplit_boundary (i j : ℕ) (x : (disk.{u} (i+j)).space) :
    x ∈ (disk (i+j)).subspace ↔ diskSplit i j x ∈ (unionPair (disk i) (disk j)).subspace := by
  change x.down.val ∈ Metric.sphere 0 1 ↔
    (splitCoordinates i j x.down.val).1 ∈ Metric.sphere 0 1 ∨
    (splitCoordinates i j x.down.val).2 ∈ Metric.sphere 0 1
  rw [← Metric.closedBall_sdiff_ball]
  simp only [mem_sdiff, x.down.property, true_and, splitOpen, mem_prod, not_and_or]
  have hx := (splitClosed i j x.down.val).mp x.down.property
  have h₁ : (splitCoordinates i j x.down.val).1 ∈ Metric.sphere 0 1 ↔
      (splitCoordinates i j x.down.val).1 ∉ Metric.ball 0 1 := by
    rw [← Metric.closedBall_sdiff_ball]
    exact ⟨fun h => h.2, fun h => ⟨hx.1, h⟩⟩
  have h₂ : (splitCoordinates i j x.down.val).2 ∈ Metric.sphere 0 1 ↔
      (splitCoordinates i j x.down.val).2 ∉ Metric.ball 0 1 := by
    rw [← Metric.closedBall_sdiff_ball]
    exact ⟨fun h => h.2, fun h => ⟨hx.2, h⟩⟩
  rw [h₁, h₂]

/-- Split the coordinates of a closed cube, sending its boundary to the union of faces. -/
def productDiskIso (i j : ℕ) : disk.{u} (i+j) ≅ unionPair (disk.{u} i) (disk.{u} j) where
  hom := ⟨TopCat.ofHom ⟨diskSplit i j, (diskSplit i j).continuous⟩,
    fun x => (diskSplit_boundary i j x).mp⟩
  inv := ⟨TopCat.ofHom ⟨(diskSplit i j).symm, (diskSplit i j).symm.continuous⟩, fun x hx => by
    apply (diskSplit_boundary i j ((diskSplit i j).symm x)).mpr
    rwa [(diskSplit i j).apply_symm_apply]⟩
  hom_inv_id := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    exact TopCat.ext (fun x => (diskSplit i j).symm_apply_apply x)
  inv_hom_id := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    exact TopCat.ext (fun x => (diskSplit i j).apply_symm_apply x)

abbrev ProductCell (B : BasedCW.{u}) (n : ℕ) :=
  {c : (Σ i, Cell B i) × (Σ j, Cell B j) // c.1.1 + c.2.1 = n}

def interchange (P Q : Pair.{u}) (U V : TopCat.{u}) :
    unionPair (unionPair P (emptyPair U)) (unionPair Q (emptyPair V)) ⟶
      unionPair (unionPair P Q) (emptyPair (P202Specs.AlexanderWhitney.productSpace U V)) :=
  ⟨TopCat.ofHom ⟨fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2)), by fun_prop⟩,
    fun x hx => by
      change (x.1.1 ∈ P.subspace ∨ x.1.2 ∈ (∅ : Set U)) ∨
        (x.2.1 ∈ Q.subspace ∨ x.2.2 ∈ (∅ : Set V)) at hx
      change (x.1.1 ∈ P.subspace ∨ x.2.1 ∈ Q.subspace) ∨
        (x.1.2, x.2.2) ∈ (∅ : Set (U × V))
      exact hx.elim (fun h => h.elim (fun h => Or.inl (Or.inl h)) False.elim)
        (fun h => h.elim (fun h => Or.inl (Or.inr h)) False.elim)⟩

abbrev cross (P Q : Pair.{u}) (p q : ℕ) (x : HR F₂ P p) (y : HR F₂ Q q) :
    HR F₂ (unionPair P Q) ((p+q : ℕ) : ℤ) :=
  homologyCrossProduct F₂ P Q p q (x ⊗ₜ[F₂] y)

namespace Expected

def productDiskIso_type :=
  ∀ i j : ℕ, disk.{u} (i+j) ≅ unionPair (disk.{u} i) (disk.{u} j)

def productCells : Prop :=
  ∀ B : BasedCW.{u}, ∃ (W : BasedCW.{u}) (e : W.toBasedSpace ≃ₜ WeakProduct B)
    (c : ∀ n, ProductCell B n ≃ Cell W n),
    e W.point = ⟨(B.point, B.point)⟩ ∧
    (∀ p, skeletonBelow W p = e ⁻¹' (WeakProduct.point ⁻¹' baseProductStage B p)) ∧
    ∀ (i j : ℕ) (a : Cell B i) (b : Cell B j) (x : (disk.{u} (i+j)).space),
      (e ((characteristic W (i+j) (c _ ⟨(⟨i,a⟩,⟨j,b⟩), rfl⟩)).map x).val).point =
        (((characteristic B i a).map ((productDiskIso i j).hom.map x).1).val,
         ((characteristic B j b).map ((productDiskIso i j).hom.map x).2).val)

def crossInterchange : Prop :=
  ∀ (P Q : Pair.{u}) (U V : TopCat.{u}) (p q s t : ℕ)
    (x : HR F₂ P p) (a : HR F₂ (emptyPair U) q)
    (y : HR F₂ Q s) (b : HR F₂ (emptyPair V) t),
    let N := (p+s)+(q+t)
    let h : (p+q)+(s+t) = N := Nat.add_add_add_comm p q s t
    (relativeHomologyFunctor F₂ (N : ℤ)).map (interchange P Q U V)
      (h ▸ cross (unionPair P (emptyPair U)) (unionPair Q (emptyPair V)) (p+q) (s+t)
        (cross P (emptyPair U) p q x a) (cross Q (emptyPair V) s t y b)) =
      cross (unionPair P Q) (emptyPair (P202Specs.AlexanderWhitney.productSpace U V))
        (p+s) (q+t) (cross P Q p s x y)
          ((relativeHomologyFunctor F₂ (((q+t : ℕ)) : ℤ)).map
            (⟨𝟙 _, fun _ h => h.elim (fun h => h.elim) (fun h => h.elim)⟩ :
              unionPair (emptyPair U) (emptyPair V) ⟶
                emptyPair (P202Specs.AlexanderWhitney.productSpace U V))
            (cross (emptyPair U) (emptyPair V) q t a b))

def diskGenerator : Prop :=
  ∀ (i j : ℕ) (x : HR F₂ (disk.{u} i) i) (y : HR F₂ (disk.{u} j) j),
    x ≠ 0 → y ≠ 0 →
    (relativeHomologyFunctor F₂ ((i+j : ℕ) : ℤ)).map (productDiskIso i j).inv
      (cross (disk i) (disk j) i j x y) ≠ 0

end Expected
end JointGeometry.PathSerre.RelativeShuffleSpecs
