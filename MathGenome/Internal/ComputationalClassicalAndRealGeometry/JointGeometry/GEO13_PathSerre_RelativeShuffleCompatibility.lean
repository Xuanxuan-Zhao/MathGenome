import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_RelativeShuffleCompatibility
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathLayerCoordinates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ProductDiagonal
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory Set
open scoped TensorProduct
universe u

namespace JointGeometry.PathSerre

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.PathLayers.Specs (Cell disk characteristic skeletonBelow)
open JointGeometry.Homology.Specs (Pair relativeHomologyFunctor)
open ProductDiagonalSpecs (WeakProduct)
open private productBasedCW productCW_skeleton
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ProductDiagonal

/-- The characteristic cube in the product is the product of characteristic
cubes together with the union of their relative faces. -/
def productDiskIso : RelativeShuffleSpecs.Expected.productDiskIso_type.{u} :=
  RelativeShuffleSpecs.productDiskIso

/-- The cell in the weak product indexed by the two factor cells. -/
def weakProductCell (B : BasedCW.{u}) (i j : ℕ) (c : Cell B i) (d : Cell B j) :
    Cell (productBasedCW B) (i+j) :=
  ⟨(⟨i,c⟩,⟨j,d⟩), rfl⟩

/-- The two projections of the product characteristic map in split coordinates. -/
theorem weakProductCell_characteristic (B : BasedCW.{u}) (i j : ℕ)
    (c : Cell B i) (d : Cell B j) (x : (disk.{u} (i+j)).space) :
    ((characteristic (productBasedCW B) (i+j) (weakProductCell B i j c d)).map x).val.point =
      (((characteristic B i c).map ((productDiskIso i j).hom.map x).1).val,
       ((characteristic B j d).map ((productDiskIso i j).hom.map x).2).val) := by
  rfl

theorem productCells : RelativeShuffleSpecs.Expected.productCells.{u} := by
  intro B
  exact ⟨productBasedCW B, Homeomorph.refl _, fun _ => Equiv.refl _,
    rfl, productCW_skeleton B, weakProductCell_characteristic B⟩


section DiskGenerator

open P202Specs.CellularChains (referenceDiskPair)
open P202.Homology.CellLocalization (outerDiskDeformation outerDiskDeformation_zero
  outerDiskDeformation_one outerDiskDeformation_fixed enlargement_isIso)
open Top03Specs.HomologyCrossProduct (unionPair homologyCrossProduct)
open Top03Specs.RelativeHomologyKunneth (OpenPair TensorSummand)
open Top03.Products.Expected (productPairMap)
open JointGeometry.Homology.Specs (HR)
open scoped unitInterval

private def referenceCollar (i : ℕ) : Set (referenceDiskPair.{u} i).space :=
  {x | 1 / 2 < ‖x.down.val‖}

private theorem referenceCollar_open (i : ℕ) : IsOpen (referenceCollar.{u} i) :=
  isOpen_lt continuous_const (continuous_subtype_val.comp continuous_uliftDown).norm

private theorem referenceCollar_retracts (i : ℕ) :
    P202.Cellular.StrongDeformationRetracts (referenceDiskPair.{u} i).subspace (referenceCollar i) := by
  let d : referenceCollar.{u} i ≃ₜ P202.Topology.Collar.OuterDisk i :=
    Homeomorph.ulift.subtype (fun _ => Iff.rfl)
  let H : C(referenceCollar.{u} i × unitInterval, referenceCollar.{u} i) :=
    ⟨fun z => d.symm (outerDiskDeformation i (d z.1, z.2)),
      d.symm.continuous.comp ((outerDiskDeformation i).continuous.comp
        ((d.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  refine ⟨fun x hx => ?_, H, ?_, ?_, ?_⟩
  · change ‖x.down.val‖ = 1 at hx
    change 1 / 2 < ‖x.down.val‖
    rw [hx]
    norm_num
  · intro x
    change d.symm (outerDiskDeformation i (d x, 0)) = x
    rw [outerDiskDeformation_zero, d.symm_apply_apply]
  · intro x
    exact outerDiskDeformation_one i (d x)
  · intro x t hx
    change d.symm (outerDiskDeformation i (d x, t)) = x
    rw [outerDiskDeformation_fixed i (d x) t hx, d.symm_apply_apply]

private def openReferenceDisk (i : ℕ) : OpenPair.{u} :=
  ⟨⟨(referenceDiskPair i).space, referenceCollar i⟩, referenceCollar_open i⟩

private def diskToOpenReference (i : ℕ) : disk.{u} i ⟶ (openReferenceDisk i).val :=
  (JointGeometry.PathLayers.referenceDiskIso i).inv ≫
    (⟨𝟙 _, (referenceCollar_retracts i).1⟩ :
      referenceDiskPair i ⟶ (openReferenceDisk i).val)

private theorem diskToOpenReference_isIso (i : ℕ) :
    IsIso ((relativeHomologyFunctor F₂ (i : ℤ)).map (diskToOpenReference.{u} i)) := by
  let F := relativeHomologyFunctor F₂ (i : ℤ)
  let a : referenceDiskPair.{u} i ⟶ (openReferenceDisk i).val :=
    ⟨𝟙 _, (referenceCollar_retracts i).1⟩
  have : IsIso (F.map a) := enlargement_isIso F₂ F₂ _ _ (referenceCollar_retracts i) i
  change IsIso (F.map ((JointGeometry.PathLayers.referenceDiskIso i).inv ≫ a))
  rw [F.map_comp]
  infer_instance

private theorem diskCross_ne_zero (i j : ℕ)
    (x : HR F₂ (disk.{u} i) i) (y : HR F₂ (disk.{u} j) j) (hx : x ≠ 0) (hy : y ≠ 0) :
    RelativeShuffleSpecs.cross (disk i) (disk j) i j x y ≠ 0 := by
  classical
  let P := openReferenceDisk.{u} i
  let Q := openReferenceDisk.{u} j
  let f := diskToOpenReference.{u} i
  let g := diskToOpenReference.{u} j
  have := diskToOpenReference_isIso.{u} i
  have := diskToOpenReference_isIso.{u} j
  let fx := (asIso ((relativeHomologyFunctor F₂ (i : ℤ)).map f)).toLinearEquiv
  let gy := (asIso ((relativeHomologyFunctor F₂ (j : ℤ)).map g)).toLinearEquiv
  obtain ⟨ex⟩ := (JointGeometry.PathLayers.disk_homology.{u} i i).1 rfl
  obtain ⟨ey⟩ := (JointGeometry.PathLayers.disk_homology.{u} j j).1 rfl
  have hxy : (fx x) ⊗ₜ[F₂] (gy y) ≠ 0 := by
    let L := (TensorProduct.lid F₂ F₂).toLinearMap.comp
      (TensorProduct.map (fx.symm.trans ex).toLinearMap (gy.symm.trans ey).toLinearMap)
    intro h
    have he := congrArg L h
    have hx' : ex x ≠ 0 := fun h => hx (ex.injective (h.trans (map_zero ex).symm))
    have hy' : ey y ≠ 0 := fun h => hy (ey.injective (h.trans (map_zero ey).symm))
    apply mul_ne_zero hx' hy'
    simpa only [L, map_zero, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      TensorProduct.lid_tmul, smul_eq_mul] using he
  obtain ⟨e, he⟩ := JointGeometry.PathLayers.exists_openProductHomologyEquiv P Q
  let k : P202Specs.AlexanderWhitney.Diagonal (i+j) := ⟨(i,j), rfl⟩
  let lo := DirectSum.lof F₂ _ (fun a => TensorSummand F₂ P.val Q.val a.val) k
  have hnat := LinearMap.congr_fun (Top03.Products.homologyCrossProduct_natural F₂ f g i j)
    (x ⊗ₜ[F₂] y)
  change ((relativeHomologyFunctor F₂ ((i+j : ℕ) : ℤ)).map (productPairMap f g).unionMap)
    (RelativeShuffleSpecs.cross (disk i) (disk j) i j x y) =
      homologyCrossProduct F₂ P.val Q.val i j
        (TensorProduct.map fx.toLinearMap gy.toLinearMap (x ⊗ₜ[F₂] y)) at hnat
  rw [TensorProduct.map_tmul] at hnat
  intro h
  rw [h, map_zero] at hnat
  have hnorm := LinearMap.congr_fun (he i j) ((fx x) ⊗ₜ[F₂] (gy y))
  change e (i+j) (lo ((fx x) ⊗ₜ[F₂] (gy y))) =
    homologyCrossProduct F₂ P.val Q.val i j ((fx x) ⊗ₜ[F₂] (gy y)) at hnorm
  have hz : lo ((fx x) ⊗ₜ[F₂] (gy y)) = 0 :=
    (e (i+j)).injective (hnorm.trans (hnat.symm.trans (map_zero _).symm))
  apply hxy
  have hcoord := congrArg (fun z => z k) hz
  simp only [lo, ← DirectSum.single_eq_lof, DFinsupp.single_eq_same, DFinsupp.zero_apply] at hcoord
  exact hcoord

theorem diskGenerator : RelativeShuffleSpecs.Expected.diskGenerator.{u} := by
  intro i j x y hx hy h
  let e := (relativeHomologyFunctor F₂ ((i+j : ℕ) : ℤ)).mapIso (productDiskIso i j)
  apply diskCross_ne_zero i j x y hx hy
  exact e.symm.toLinearEquiv.injective (h.trans (map_zero e.symm.toLinearEquiv).symm)

/-- The pullback of the product class equals any prescribed nonzero generator
of the disk in the sum dimension. -/
theorem diskCross_eq_generator (i j : ℕ)
    (x : HR F₂ (disk.{u} i) i) (y : HR F₂ (disk.{u} j) j)
    (g : HR F₂ (disk.{u} (i+j)) ((i+j : ℕ) : ℤ))
    (hx : x ≠ 0) (hy : y ≠ 0) (hg : g ≠ 0) :
    (relativeHomologyFunctor F₂ ((i+j : ℕ) : ℤ)).map (productDiskIso i j).inv
      (RelativeShuffleSpecs.cross (disk i) (disk j) i j x y) = g := by
  let z := (relativeHomologyFunctor F₂ ((i+j : ℕ) : ℤ)).map (productDiskIso i j).inv
    (RelativeShuffleSpecs.cross (disk i) (disk j) i j x y)
  have hz : z ≠ 0 := diskGenerator i j x y hx hy
  obtain ⟨e⟩ := (JointGeometry.PathLayers.disk_homology.{u} (i+j) (i+j)).1 rfl
  have nz : e z ≠ 0 := fun h => hz (e.injective (h.trans (map_zero e).symm))
  have ng : e g ≠ 0 := fun h => hg (e.injective (h.trans (map_zero e).symm))
  apply e.injective
  apply ZMod.val_injective 2
  have hz₀ := (ZMod.val_eq_zero (e z)).not.mpr nz
  have hg₀ := (ZMod.val_eq_zero (e g)).not.mpr ng
  have hz₂ := ZMod.val_lt (e z)
  have hg₂ := ZMod.val_lt (e g)
  change (e z).val = (e g).val
  omega

end DiskGenerator


section ShufflePaths

open P202Specs.ShuffleModel (LatticePath)

/-- A path in a product of four simplices, with the vertex number given
by the sum of its four vertex coordinates. -/
private structure FourPath (p q r s n : ℕ) where
  first : Fin (n+1) →o Fin (p+1)
  second : Fin (n+1) →o Fin (q+1)
  third : Fin (n+1) →o Fin (r+1)
  fourth : Fin (n+1) →o Fin (s+1)
  rank : ∀ k, (first k).val + (second k).val + (third k).val + (fourth k).val = k.val

private def sumCoordinate {n a b : ℕ} (f : Fin (n+1) →o Fin (a+1))
    (g : Fin (n+1) →o Fin (b+1)) : Fin (n+1) →o Fin (a+b+1) where
  toFun k := ⟨(f k).val + (g k).val, by have := (f k).isLt; have := (g k).isLt; omega⟩
  monotone' i j h := Nat.add_le_add (f.monotone h) (g.monotone h)

private theorem LatticePath.horizontal_surjective {p q : ℕ} (a : LatticePath p q) :
    Function.Surjective a.horizontal := by
  intro k
  have start : (a.horizontal (0 : Fin (p+q+1))).val = 0 := by
    have h := a.rank 0
    change _ + _ = 0 at h
    omega
  have stop : (a.horizontal (Fin.last (p+q))).val = p := by
    have h := a.rank (Fin.last (p+q))
    change _ + _ = p+q at h
    have := (a.horizontal (Fin.last (p+q))).isLt
    have := (a.vertical (Fin.last (p+q))).isLt
    omega
  let ok (m : ℕ) := ∃ j : Fin (p+q+1), j.val = m ∧ k ≤ a.horizontal j
  classical
  have e : ∃ m, ok m := ⟨_, Fin.last _, rfl, by
    change k.val ≤ (a.horizontal (Fin.last (p+q))).val
    rw [stop]
    omega⟩
  obtain ⟨j, hj, hjk⟩ := Nat.find_spec e
  refine ⟨j, Fin.ext (le_antisymm ?_ hjk)⟩
  by_cases h : j.val = 0
  · have hj₀ : j = 0 := Fin.ext h
    rw [hj₀, start]
    exact Nat.zero_le _
  · let i : Fin (p+q) := ⟨j.val - 1, by have := j.isLt; omega⟩
    have his : i.succ = j := Fin.ext (by change j.val - 1 + 1 = _; omega)
    have hprev : ¬ k ≤ a.horizontal i.castSucc := by
      intro hp
      have hlt : i.val < Nat.find e := by change j.val - 1 < _; omega
      exact (Nat.find_min e hlt) ⟨i.castSucc, rfl, hp⟩
    have hstep := a.step i
    rw [his] at hstep
    change ¬ k.val ≤ (a.horizontal i.castSucc).val at hprev
    rcases hstep with hstep | hstep
    · omega
    · rw [hstep.1]
      omega

private theorem LatticePath.vertical_surjective {p q : ℕ} (a : LatticePath p q) :
    Function.Surjective a.vertical := by
  let b : LatticePath q p :=
    ⟨(a.vertical.comp ⟨Fin.cast (by omega), fun _ _ h => h⟩,
       a.horizontal.comp ⟨Fin.cast (by omega), fun _ _ h => h⟩),
      fun k => by
        change (a.vertical _).val + (a.horizontal _).val = _
        rw [Nat.add_comm]
        exact a.rank _⟩
  intro k
  obtain ⟨j, hj⟩ := LatticePath.horizontal_surjective b k
  exact ⟨Fin.cast (by omega) j, hj⟩

/-- A monotone coordinate descends along a surjective monotone block coordinate
as soon as it is constant on its fibers. -/
private def descendCoordinate {n p q : ℕ} (f : Fin (n+1) →o Fin (p+1))
    (a : Fin (n+1) →o Fin (q+1)) (ha : Function.Surjective a)
    (hf : ∀ i j, a i = a j → f i = f j) : Fin (q+1) →o Fin (p+1) where
  toFun k := f (Classical.choose (ha k))
  monotone' i j hij := by
    let x := Classical.choose (ha i)
    let y := Classical.choose (ha j)
    have hx : a x = i := Classical.choose_spec (ha i)
    have hy : a y = j := Classical.choose_spec (ha j)
    change f x ≤ f y
    by_cases hxy : x ≤ y
    · exact f.monotone hxy
    · have h := a.monotone (le_of_not_ge hxy)
      rw [hx, hy] at h
      rw [hf x y (hx.trans ((le_antisymm hij h).trans hy.symm))]

private theorem descendCoordinate_apply {n p q : ℕ} (f : Fin (n+1) →o Fin (p+1))
    (a : Fin (n+1) →o Fin (q+1)) (ha : Function.Surjective a)
    (hf : ∀ i j, a i = a j → f i = f j) (k : Fin (n+1)) :
    descendCoordinate f a ha hf (a k) = f k :=
  hf _ _ (Classical.choose_spec (ha (a k)))

private theorem sumCoordinate_const {n p q : ℕ} (f : Fin (n+1) →o Fin (p+1))
    (g : Fin (n+1) →o Fin (q+1)) (i j : Fin (n+1))
    (h : sumCoordinate f g i = sumCoordinate f g j) : f i = f j ∧ g i = g j := by
  have hs := congrArg Fin.val h
  change (f i).val + (g i).val = (f j).val + (g j).val at hs
  rcases le_total i j with hij | hji
  · have hf : (f i).val ≤ (f j).val := f.monotone hij
    have hg : (g i).val ≤ (g j).val := g.monotone hij
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · have hf : (f j).val ≤ (f i).val := f.monotone hji
    have hg : (g j).val ≤ (g i).val := g.monotone hji
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private def FourPath.outer {p q r s : ℕ} (z : FourPath p q r s ((p+q)+(r+s))) :
    LatticePath (p+q) (r+s) :=
  ⟨(sumCoordinate z.first z.second, sumCoordinate z.third z.fourth), fun k => by
    change (z.first k).val + (z.second k).val + ((z.third k).val + (z.fourth k).val) = k.val
    rw [← Nat.add_assoc]
    exact z.rank k⟩

private def splitBlock {n p q : ℕ} (f : Fin (n+1) →o Fin (p+1))
    (g : Fin (n+1) →o Fin (q+1)) (h : Function.Surjective (sumCoordinate f g)) :
    LatticePath p q :=
  ⟨(descendCoordinate f (sumCoordinate f g) h (fun i j hij => (sumCoordinate_const f g i j hij).1),
    descendCoordinate g (sumCoordinate f g) h (fun i j hij => (sumCoordinate_const f g i j hij).2)),
    fun k => by
      obtain ⟨a, rfl⟩ := h k
      change (descendCoordinate f (sumCoordinate f g) h (fun i j e => (sumCoordinate_const f g i j e).1) (sumCoordinate f g a)).val +
        (descendCoordinate g (sumCoordinate f g) h (fun i j e => (sumCoordinate_const f g i j e).2) (sumCoordinate f g a)).val = _
      rw [descendCoordinate_apply, descendCoordinate_apply]
      rfl⟩

private theorem splitBlock_horizontal {n p q : ℕ} (f : Fin (n+1) →o Fin (p+1))
    (g : Fin (n+1) →o Fin (q+1)) (h : Function.Surjective (sumCoordinate f g)) (k : Fin (n+1)) :
    (splitBlock f g h).horizontal (sumCoordinate f g k) = f k :=
  descendCoordinate_apply f _ h (fun i j e => (sumCoordinate_const f g i j e).1) k

private theorem splitBlock_vertical {n p q : ℕ} (f : Fin (n+1) →o Fin (p+1))
    (g : Fin (n+1) →o Fin (q+1)) (h : Function.Surjective (sumCoordinate f g)) (k : Fin (n+1)) :
    (splitBlock f g h).vertical (sumCoordinate f g k) = g k :=
  descendCoordinate_apply g _ h (fun i j e => (sumCoordinate_const f g i j e).2) k

private def joinBlocks {p q r s : ℕ}
    (a : LatticePath p q) (b : LatticePath r s) (c : LatticePath (p+q) (r+s)) :
    FourPath p q r s ((p+q)+(r+s)) where
  first := a.horizontal.comp c.horizontal
  second := a.vertical.comp c.horizontal
  third := b.horizontal.comp c.vertical
  fourth := b.vertical.comp c.vertical
  rank k := by
    change (a.horizontal (c.horizontal k)).val + (a.vertical (c.horizontal k)).val +
      (b.horizontal (c.vertical k)).val + (b.vertical (c.vertical k)).val = k.val
    rw [Nat.add_assoc ((a.horizontal (c.horizontal k)).val + _), a.rank, b.rank, c.rank]

private theorem outer_joinBlocks {p q r s : ℕ}
    (a : LatticePath p q) (b : LatticePath r s) (c : LatticePath (p+q) (r+s)) :
    (joinBlocks a b c).outer = c := by
  apply Subtype.ext
  apply Prod.ext <;> apply DFunLike.ext <;> intro k <;> apply Fin.ext
  · exact a.rank (c.horizontal k)
  · exact b.rank (c.vertical k)

private def FourPath.leftBlock {p q r s : ℕ} (z : FourPath p q r s ((p+q)+(r+s))) :
    LatticePath p q :=
  splitBlock z.first z.second (LatticePath.horizontal_surjective z.outer)

private def FourPath.rightBlock {p q r s : ℕ} (z : FourPath p q r s ((p+q)+(r+s))) :
    LatticePath r s :=
  splitBlock z.third z.fourth (LatticePath.vertical_surjective z.outer)

private theorem join_splitBlocks {p q r s : ℕ} (z : FourPath p q r s ((p+q)+(r+s))) :
    joinBlocks z.leftBlock z.rightBlock z.outer = z := by
  have h₁ : z.leftBlock.horizontal.comp z.outer.horizontal = z.first :=
    DFunLike.ext _ _ (splitBlock_horizontal z.first z.second _)
  have h₂ : z.leftBlock.vertical.comp z.outer.horizontal = z.second :=
    DFunLike.ext _ _ (splitBlock_vertical z.first z.second _)
  have h₃ : z.rightBlock.horizontal.comp z.outer.vertical = z.third :=
    DFunLike.ext _ _ (splitBlock_horizontal z.third z.fourth _)
  have h₄ : z.rightBlock.vertical.comp z.outer.vertical = z.fourth :=
    DFunLike.ext _ _ (splitBlock_vertical z.third z.fourth _)
  cases z
  simp_all only [joinBlocks]

private theorem joinBlocks_injective {p q r s : ℕ} :
    Function.Injective (fun z : LatticePath p q × LatticePath r s × LatticePath (p+q) (r+s) =>
      joinBlocks z.1 z.2.1 z.2.2) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  change joinBlocks a b c = joinBlocks a' b' c' at h
  have hc : c = c' := by
    simpa only [outer_joinBlocks] using congrArg FourPath.outer h
  subst c'
  have hs (k : Fin (p+q+1)) : a.horizontal k = a'.horizontal k ∧ a.vertical k = a'.vertical k := by
    obtain ⟨l, rfl⟩ := LatticePath.horizontal_surjective c k
    exact ⟨congrArg (fun z => z.first l) h, congrArg (fun z => z.second l) h⟩
  have ht (k : Fin (r+s+1)) : b.horizontal k = b'.horizontal k ∧ b.vertical k = b'.vertical k := by
    obtain ⟨l, rfl⟩ := LatticePath.vertical_surjective c k
    exact ⟨congrArg (fun z => z.third l) h, congrArg (fun z => z.fourth l) h⟩
  have ha : a = a' := Subtype.ext (Prod.ext (DFunLike.ext _ _ fun k => (hs k).1)
    (DFunLike.ext _ _ fun k => (hs k).2))
  have hb : b = b' := Subtype.ext (Prod.ext (DFunLike.ext _ _ fun k => (ht k).1)
    (DFunLike.ext _ _ fun k => (ht k).2))
  rw [ha, hb]

/-- Iterated block shuffles enumerate each four-factor path exactly once. -/
private def blockShuffleEquiv (p q r s : ℕ) :
    LatticePath p q × LatticePath r s × LatticePath (p+q) (r+s) ≃
      FourPath p q r s ((p+q)+(r+s)) :=
  Equiv.ofBijective (fun z => joinBlocks z.1 z.2.1 z.2.2)
    ⟨joinBlocks_injective, fun z => ⟨(z.leftBlock, z.rightBlock, z.outer), join_splitBlocks z⟩⟩


private def FourPath.reorder {p q r s n m : ℕ} (h : n = m) :
    FourPath p q r s n ≃ FourPath p r q s m := by
  subst m
  exact
    { toFun := fun z => ⟨z.first, z.third, z.second, z.fourth, fun k => by
        rw [Nat.add_right_comm (z.first k).val]
        exact z.rank k⟩
      invFun := fun z => ⟨z.first, z.third, z.second, z.fourth, fun k => by
        rw [Nat.add_right_comm (z.first k).val]
        exact z.rank k⟩
      left_inv := fun z => by cases z; rfl
      right_inv := fun z => by cases z; rfl }

private abbrev Blocks (p q r s : ℕ) :=
  LatticePath p q × LatticePath r s × LatticePath (p+q) (r+s)

private def permuteBlocks (p q r s : ℕ) : Blocks p q r s ≃ Blocks p r q s :=
  (blockShuffleEquiv p q r s).trans
    ((FourPath.reorder (Nat.add_add_add_comm p q r s)).trans (blockShuffleEquiv p r q s).symm)

private theorem joinBlocks_permute {p q r s : ℕ} (z : Blocks p q r s) :
    let w := permuteBlocks p q r s z
    joinBlocks w.1 w.2.1 w.2.2 =
      FourPath.reorder (Nat.add_add_add_comm p q r s) (joinBlocks z.1 z.2.1 z.2.2) :=
  (blockShuffleEquiv p r q s).apply_symm_apply _

open P202Specs.AlexanderWhitney (productSpace postSimplex)
open P202Specs.SingularChains (Simplex Chains simplexEquiv chainMap)
open P202Specs.ShuffleModel (shuffleSimplex shuffleGenerator castChains)
open P202.ShuffleBoundary (castSimplex castSimplex_formula castChains_single component_basis)

private def interchangeSpaces (X Y Z W : TopCat.{u}) :
    productSpace (productSpace X Y) (productSpace Z W) ⟶
      productSpace (productSpace X Z) (productSpace Y W) :=
  TopCat.ofHom ⟨fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2)), by fun_prop⟩

private theorem reorder_first {p q r s n m : ℕ} (h : n = m)
    (z : FourPath p q r s n) :
    ((FourPath.reorder h z).first : Fin (m+1) → Fin (p+1)) =
      z.first ∘ finCongr (congrArg (·+1) h.symm) := by
  subst m
  rfl

private theorem reorder_second {p q r s n m : ℕ} (h : n = m)
    (z : FourPath p q r s n) :
    ((FourPath.reorder h z).second : Fin (m+1) → Fin (r+1)) =
      z.third ∘ finCongr (congrArg (·+1) h.symm) := by
  subst m
  rfl

private theorem reorder_third {p q r s n m : ℕ} (h : n = m)
    (z : FourPath p q r s n) :
    ((FourPath.reorder h z).third : Fin (m+1) → Fin (q+1)) =
      z.second ∘ finCongr (congrArg (·+1) h.symm) := by
  subst m
  rfl

private theorem reorder_fourth {p q r s n m : ℕ} (h : n = m)
    (z : FourPath p q r s n) :
    ((FourPath.reorder h z).fourth : Fin (m+1) → Fin (s+1)) =
      z.fourth ∘ finCongr (congrArg (·+1) h.symm) := by
  subst m
  rfl

private theorem iteratedShuffleSimplex_interchange {X Y Z W : TopCat.{u}} {p q r s : ℕ}
    (σ : Simplex X p) (τ : Simplex Y q) (υ : Simplex Z r) (ω : Simplex W s)
    (z : Blocks p q r s) :
    let h := Nat.add_add_add_comm p q r s
    let w := permuteBlocks p q r s z
    postSimplex (interchangeSpaces X Y Z W) ((p+r)+(q+s))
      (castSimplex h (shuffleSimplex z.2.2 (shuffleSimplex z.1 σ τ) (shuffleSimplex z.2.1 υ ω))) =
    shuffleSimplex w.2.2 (shuffleSimplex w.1 σ υ) (shuffleSimplex w.2.1 τ ω) := by
  dsimp only
  apply (simplexEquiv _ _).injective
  apply ContinuousMap.ext
  intro x
  rw [postSimplex, P202.SingularChains.simplexEquiv_postcomp]
  simp only [ContinuousMap.comp_apply, castSimplex_formula, P202.ShuffleModel.simplex_formula, interchangeSpaces,
    ← Convexity.StdSimplex.map_comp]
  let a := joinBlocks z.1 z.2.1 z.2.2
  let w := permuteBlocks p q r s z
  let b := joinBlocks w.1 w.2.1 w.2.2
  let h := Nat.add_add_add_comm p q r s
  let c := finCongr (congrArg (·+1) h.symm)
  change ((simplexEquiv X p σ (x.map (a.first ∘ c)),
      simplexEquiv Z r υ (x.map (a.third ∘ c))),
    (simplexEquiv Y q τ (x.map (a.second ∘ c)),
      simplexEquiv W s ω (x.map (a.fourth ∘ c)))) =
    ((simplexEquiv X p σ (x.map b.first), simplexEquiv Z r υ (x.map b.second)),
      (simplexEquiv Y q τ (x.map b.third), simplexEquiv W s ω (x.map b.fourth)))
  have hb : b = FourPath.reorder h a := joinBlocks_permute z
  rw [hb, reorder_first, reorder_second, reorder_third, reorder_fourth]

private theorem shuffleGenerator_modTwo {X Y : TopCat.{u}} {p q : ℕ}
    (σ : Simplex X p) (τ : Simplex Y q) :
    shuffleGenerator F₂ σ τ = ∑ z : LatticePath p q, Finsupp.single (shuffleSimplex z σ τ) 1 := by
  classical
  unfold shuffleGenerator
  apply Finset.sum_congr rfl
  intro z _
  unfold P202Specs.ShuffleModel.LatticePath.sign
  rcases Int.units_eq_one_or (Equiv.Perm.sign z.permutation) with h | h
  · rw [h]
    exact one_zsmul _
  · rw [h]
    exact (neg_one_zsmul _).trans (ZModModule.neg_eq_self _)


private abbrev chainCross {X Y : TopCat.{u}} {p q : ℕ}
    (x : Chains F₂ X p) (y : Chains F₂ Y q) : Chains F₂ (productSpace X Y) (p+q) :=
  P202Specs.ShuffleModel.shuffleComponent F₂ X Y p q (x ⊗ₜ[F₂] y)

private abbrev chainPush {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    Chains F₂ X n →ₗ[F₂] Chains F₂ Y n :=
  Finsupp.lmapDomain F₂ F₂ (postSimplex f n)

private theorem chainCross_basis {X Y : TopCat.{u}} {p q : ℕ}
    (σ : Simplex X p) (τ : Simplex Y q) :
    chainCross (Finsupp.single σ 1) (Finsupp.single τ 1) = shuffleGenerator F₂ σ τ :=
  component_basis F₂ X Y p q σ τ

private theorem iteratedShuffleGenerators {X Y Z W : TopCat.{u}} {p q r s : ℕ}
    (σ : Simplex X p) (τ : Simplex Y q) (υ : Simplex Z r) (ω : Simplex W s) :
    chainCross (shuffleGenerator F₂ σ τ) (shuffleGenerator F₂ υ ω) =
      ∑ z : Blocks p q r s, Finsupp.single
        (shuffleSimplex z.2.2 (shuffleSimplex z.1 σ τ) (shuffleSimplex z.2.1 υ ω)) 1 := by
  classical
  rw [shuffleGenerator_modTwo, shuffleGenerator_modTwo]
  simp only [chainCross, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, component_basis,
    shuffleGenerator_modTwo, Fintype.sum_prod_type]
  exact Finset.sum_comm

private theorem chainCross_interchange_basis {X Y Z W : TopCat.{u}} {p q r s : ℕ}
    (σ : Simplex X p) (τ : Simplex Y q) (υ : Simplex Z r) (ω : Simplex W s) :
    let n := (p+r)+(q+s)
    let h := Nat.add_add_add_comm p q r s
    chainPush (interchangeSpaces X Y Z W) n
      (castChains F₂ h (chainCross (chainCross (Finsupp.single σ 1) (Finsupp.single τ 1))
        (chainCross (Finsupp.single υ 1) (Finsupp.single ω 1)))) =
      chainCross (chainCross (Finsupp.single σ 1) (Finsupp.single υ 1))
        (chainCross (Finsupp.single τ 1) (Finsupp.single ω 1)) := by
  classical
  dsimp only
  simp only [chainCross_basis, iteratedShuffleGenerators, map_sum]
  rw [← (permuteBlocks p q r s).sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  rw [castChains_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact congrArg (fun a => Finsupp.single a (1 : F₂))
    (iteratedShuffleSimplex_interchange σ τ υ ω z)

private theorem chainCross_interchange {X Y Z W : TopCat.{u}} {p q r s : ℕ}
    (x : Chains F₂ X p) (y : Chains F₂ Y q) (z : Chains F₂ Z r) (w : Chains F₂ W s) :
    let n := (p+r)+(q+s)
    let h := Nat.add_add_add_comm p q r s
    chainPush (interchangeSpaces X Y Z W) n
      (castChains F₂ h (chainCross (chainCross x y) (chainCross z w))) =
      chainCross (chainCross x z) (chainCross y w) := by
  dsimp only [chainCross]
  induction x using Finsupp.induction_linear with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
  | single σ a =>
    induction y using Finsupp.induction_linear with
    | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
    | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, h₁, h₂]
    | single τ b =>
      induction z using Finsupp.induction_linear with
      | zero => simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
      | add z₁ z₂ h₁ h₂ => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, h₁, h₂]
      | single υ c =>
        induction w using Finsupp.induction_linear with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | add w₁ w₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
        | single ω d =>
          have hs {I : Type u} (i : I) (t : F₂) :
              Finsupp.single i t = t • Finsupp.single i (1 : F₂) := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          simp only [hs σ a, hs τ b, hs υ c, hs ω d, TensorProduct.smul_tmul_smul, map_smul]
          rw [show a * b * (c * d) = a * c * (b * d) by ac_rfl]
          exact congrArg ((a * c * (b * d)) • ·) (chainCross_interchange_basis σ τ υ ω)

end ShufflePaths

section RelativeChains

open HomologicalComplex
open JointGeometry.Homology.Specs (HR)
open JointGeometry.PathLayers.Specs (emptyPair)
open P202Specs.SingularChains (Chains chainFunctor chainMap)
open P202Specs.RelativeSingularChains (projection relativeMap)
open P202Specs.ShuffleModel (castChains)
open Top03Specs.HomologyCrossProduct (unionPair nonnegativeChains homologyIso shuffleNonnegative tensorEntry)
open Top03Specs.TensorQuotient (tensorProjection)
open RelativeShuffleSpecs (cross interchange)
open private class_surjective shuffle_project map_relativeClass
  from MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.HomologyCrossProduct

private abbrev pairComplex (P : Pair.{u}) := nonnegativeChains F₂ P

private abbrev chainQuotient (P : Pair.{u}) (n : ℕ) :=
  (projection (chainFunctor F₂ F₂) P).f n

private def RepresentsChain (P : Pair.{u}) (n : ℕ) (c : Chains F₂ P.space n)
    (x : HR F₂ P (n : ℤ)) : Prop :=
  ∃ z : (pairComplex P).cycles n,
    (pairComplex P).iCycles n z = chainQuotient P n c ∧
    (homologyIso F₂ P n).inv ((pairComplex P).homologyπ n z) = x

private theorem exists_representative (P : Pair.{u}) (n : ℕ) (x : HR F₂ P (n : ℤ)) :
    ∃ c : Chains F₂ P.space n, RepresentsChain P n c x := by
  obtain ⟨z, hz⟩ := class_surjective F₂ P n x
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective (chainQuotient P n)).mp inferInstance
    ((pairComplex P).iCycles n z)
  exact ⟨c, z, hc.symm, hz⟩

private theorem representative_unique {P : Pair.{u}} {n : ℕ} {c : Chains F₂ P.space n}
    {x y : HR F₂ P (n : ℤ)} (hx : RepresentsChain P n c x) (hy : RepresentsChain P n c y) : x = y := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have h : a = b :=
    (ModuleCat.mono_iff_injective ((pairComplex P).iCycles n)).mp inferInstance (ha.trans hb.symm)
  rw [h]

private theorem tensorProjection_entry (P Q : Pair.{u}) (p q : ℕ)
    (a : Chains F₂ P.space p) (b : Chains F₂ Q.space q) :
    (tensorProjection F₂ P Q).f (p+q) (tensorEntry F₂ p q a b) =
      tensorEntry F₂ p q (chainQuotient P p a) (chainQuotient Q q b) := by
  classical
  obtain ⟨e⟩ := Top03.Products.TensorQuotient.comparison_exists.{0,u} F₂
  let i : P202Specs.AlexanderWhitney.Diagonal (p+q) := ⟨(p,q), rfl⟩
  have h := Top03.Products.TensorQuotient.pure_tensor F₂ e P Q (p+q) i a b
  have he := congrArg (fun m => m.f (p+q) (tensorEntry F₂ p q a b)) (e.projection P Q)
  exact he.symm.trans h

private theorem representative_cross {P Q : Pair.{u}} {p q : ℕ}
    {a : Chains F₂ P.space p} {b : Chains F₂ Q.space q} {x : HR F₂ P (p : ℤ)} {y : HR F₂ Q (q : ℤ)}
    (hx : RepresentsChain P p a x) (hy : RepresentsChain Q q b y) :
    RepresentsChain (unionPair P Q) (p+q) (chainCross a b) (cross P Q p q x y) := by
  classical
  obtain ⟨za, ha, rfl⟩ := hx
  obtain ⟨zb, hb, rfl⟩ := hy
  obtain ⟨e⟩ := (Top03.Products.relativeEZ.{0,u} F₂).1
  obtain ⟨z, hz, he⟩ := Top03.Products.homologyCrossProduct_represents F₂ e P Q p q za zb
  refine ⟨z, ?_, he.symm⟩
  rw [hz, ha, hb, ← tensorProjection_entry]
  have h := congrArg (fun m => m.f (p+q) (tensorEntry F₂ p q a b))
    (shuffle_project F₂ Top03.Products.relativeEZ e P Q)
  change _ = chainQuotient (unionPair P Q) (p+q) _ at h
  refine h.trans ?_
  congr 1
  exact P202.ShuffleBoundary.shuffle_single F₂ P.space Q.space (p+q) ⟨(p,q), rfl⟩ (a ⊗ₜ[F₂] b)

private theorem representative_push {P Q : Pair.{u}} {n : ℕ}
    {c : Chains F₂ P.space n} {x : HR F₂ P (n : ℤ)} (h : RepresentsChain P n c x)
    (f : P ⟶ Q) :
    RepresentsChain Q n (chainPush f.map n c) ((relativeHomologyFunctor F₂ (n : ℤ)).map f x) := by
  obtain ⟨z, hz, rfl⟩ := h
  let g := relativeMap (chainFunctor F₂ F₂) f
  refine ⟨cyclesMap g n z, ?_, (map_relativeClass F₂ f n z).symm⟩
  have hi := CategoryTheory.congr_fun (cyclesMap_i g n) z
  change (pairComplex Q).iCycles n (cyclesMap g n z) = g.f n ((pairComplex P).iCycles n z) at hi
  rw [hi, hz]
  have hp := congrArg (fun m : (chainFunctor F₂ F₂).obj P.space ⟶ pairComplex Q => m.f n c)
    (P202Specs.RelativeSingularChains.projection_map (chainFunctor F₂ F₂) f)
  exact hp

private theorem representative_cast {P : Pair.{u}} {m n : ℕ} {c : Chains F₂ P.space m}
    {x : HR F₂ P (m : ℤ)} (e : m = n) (h : RepresentsChain P m c x) :
    RepresentsChain P n (castChains F₂ e c) (e ▸ x) := by
  subst n
  exact h

theorem crossInterchange : RelativeShuffleSpecs.Expected.crossInterchange.{u} := by
  intro P Q U V p q s t x a y b
  dsimp only
  obtain ⟨cx, hx⟩ := exists_representative P p x
  obtain ⟨ca, ha⟩ := exists_representative (emptyPair U) q a
  obtain ⟨cy, hy⟩ := exists_representative Q s y
  obtain ⟨cb, hb⟩ := exists_representative (emptyPair V) t b
  have hl := representative_push
    (representative_cast (Nat.add_add_add_comm p q s t)
      (representative_cross (representative_cross hx ha) (representative_cross hy hb)))
    (interchange P Q U V)
  let f : unionPair (emptyPair U) (emptyPair V) ⟶
      emptyPair (P202Specs.AlexanderWhitney.productSpace U V) :=
    ⟨𝟙 _, fun _ h => h.elim (fun h => h.elim) (fun h => h.elim)⟩
  have hr := representative_cross (representative_cross hx hy)
    (representative_push (representative_cross ha hb) f)
  have hi : chainPush f.map (q+t) (chainCross ca cb) = chainCross ca cb := by
    change ((chainMap F₂ F₂ (𝟙 _)).f (q+t)) (chainCross ca cb) = _
    rw [P202.SingularChains.chainMap_id]
    rfl
  rw [hi] at hr
  have he := chainCross_interchange cx ca cy cb
  change chainPush (interchange P Q U V).map ((p+s)+(q+t))
    (castChains F₂ (Nat.add_add_add_comm p q s t) (chainCross (chainCross cx ca) (chainCross cy cb))) =
      chainCross (chainCross cx cy) (chainCross ca cb) at he
  rw [he] at hl
  exact representative_unique hl hr

end RelativeChains
end JointGeometry.PathSerre
