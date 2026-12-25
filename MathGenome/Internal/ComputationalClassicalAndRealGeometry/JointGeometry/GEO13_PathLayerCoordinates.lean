import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathLayerCoordinates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeHomologyKunneth
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Field.ZMod
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped unitInterval Simplicial TensorProduct DirectSum
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs

universe u

namespace JointGeometry.PathLayers

open JointGeometry.PathLayers.Specs

open private diskChart diskChart_closedBall diskChart_sphere skeletonLT_eq cellModel
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private def pairIsoOfHomeomorph {P Q : Pair.{u}} (e : P.space ≃ₜ Q.space)
    (h : ∀ x, e x ∈ Q.subspace ↔ x ∈ P.subspace) : P ≅ Q where
  hom := ⟨TopCat.ofHom ⟨e, e.continuous⟩, fun x hx => (h x).2 hx⟩
  inv := ⟨TopCat.ofHom ⟨e.symm, e.symm.continuous⟩, fun x hx =>
    (h (e.symm x)).1 (by simpa using hx)⟩
  hom_inv_id := P202Specs.RelativeSingularChains.PairMap.ext _ _
    (ConcreteCategory.hom_ext _ _ fun x => e.symm_apply_apply x)
  inv_hom_id := P202Specs.RelativeSingularChains.PairMap.ext _ _
    (ConcreteCategory.hom_ext _ _ fun x => e.apply_symm_apply x)

/-- The reference Euclidean disk and the maximum-norm characteristic disk
carry the same boundary pair. -/
def referenceDiskIso (p : ℕ) : P202Specs.CellularChains.referenceDiskPair.{u} p ≅ disk p := by
  let e : P202.Cellular.Disk p ≃ₜ Disk p :=
    ((diskChart p).image _).trans (Homeomorph.setCongr (diskChart_closedBall p))
  refine pairIsoOfHomeomorph (Homeomorph.ulift.trans (e.trans Homeomorph.ulift.symm)) ?_
  intro x
  change diskChart p x.down.val ∈ Metric.sphere 0 1 ↔ ‖x.down.val‖ = 1
  rw [← diskChart_sphere p, (diskChart p).injective.mem_set_image]
  exact Metric.mem_sphere.trans (by rw [dist_zero_right])

/-- The two CW models have the same consecutive skeletal pairs. -/
def baseLayerIso (B : BasedCW.{u}) (p : ℕ) :
    letI := JointGeometry.SpaceCofibers.cwStructure B
    P202Specs.CellularChains.skeletalPair B.toBasedSpace p ≅ layer (𝟙 B.space) p := by
  letI := JointGeometry.SpaceCofibers.cwStructure B
  have hs (j : ℕ) : P202.Cellular.skeletonLT B.toBasedSpace j =
      stageSet (𝟙 B.space) j := skeletonLT_eq B j
  refine pairIsoOfHomeomorph (Homeomorph.setCongr (hs (p + 1))) ?_
  intro x
  change x.val ∈ stageSet (𝟙 B.space) p ↔ x.val ∈ P202.Cellular.skeletonLT B.toBasedSpace p
  exact (congrArg (fun S : Set B.toBasedSpace => x.val ∈ S) (hs p)).symm.to_iff

theorem characteristic_comparison (B : BasedCW.{u}) (p : ℕ) (i : Cell B p) :
    letI := JointGeometry.SpaceCofibers.cwStructure B
    P202Specs.CellularChains.characteristicPairMap p i ≫ (baseLayerIso B p).hom =
      (referenceDiskIso p).hom ≫ characteristic B p i := by
  letI := JointGeometry.SpaceCofibers.cwStructure B
  apply P202Specs.RelativeSingularChains.PairMap.ext
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  letI := B.cells
  change P202.Cellular.characteristic B.toBasedSpace p i x.down =
    Topology.RelCWComplex.map (C := (Set.univ : Set B.toBasedSpace)) p i (diskChart p x.down.val)
  rfl

/-- Each characteristic disk has one relative homology generator in its
cell dimension, and zero relative homology in other nonnegative degrees. -/
theorem disk_homology (p j : ℕ) :
    (j = p → Nonempty (HR F₂ (disk.{u} p) j ≃ₗ[F₂] F₂)) ∧
    (j ≠ p → IsZero (HR F₂ (disk.{u} p) j)) := by
  let e := (relativeHomologyFunctor F₂ j).mapIso (referenceDiskIso.{u} p)
  have h := P202.Homology.DiskBridge.referenceDiskHomology.{0,0,u} F₂ F₂ p j
  exact ⟨fun hj => (h.1 hj).map (fun l => e.symm.toLinearEquiv.trans l),
    fun hj => e.isZero_iff.mp (h.2 hj)⟩

/-- The basis of the relative homology of the base layer consists of the
pushforwards of the common mod-two disk generator. -/
theorem exists_base_layer_basis (B : BasedCW.{u}) (p : ℕ) :
    ∃ (g : HR F₂ (disk.{u} p) p)
      (b : Module.Basis (Cell B p) F₂ (HR F₂ (layer (𝟙 B.space) p) p)),
      g ≠ 0 ∧ ∀ i, b i = (relativeHomologyFunctor F₂ p).map (characteristic B p i) g := by
  letI := JointGeometry.SpaceCofibers.cwStructure B
  let F := relativeHomologyFunctor F₂ (p : ℤ)
  obtain ⟨o⟩ := (P202.Homology.DiskBridge.referenceDiskHomology.{0,0,u} F₂ F₂ p p).1 rfl
  let a := P202.Homology.orientedCellEquiv B.toBasedSpace F₂ F₂ p o.symm
  let e := a.symm.trans (F.mapIso (baseLayerIso B p)).toLinearEquiv
  let d := (F.mapIso (referenceDiskIso.{u} p)).toLinearEquiv
  refine ⟨d (o.symm 1), Finsupp.basisSingleOne.map e, ?_, ?_⟩
  · intro h
    apply (one_ne_zero : (1 : F₂) ≠ 0)
    apply o.symm.injective
    apply d.injective
    exact h.trans ((congrArg d (map_zero o.symm)).trans (map_zero d)).symm
  · intro i
    let x : HR F₂ (P202Specs.CellularChains.skeletalPair B.toBasedSpace p) p :=
      F.map (P202Specs.CellularChains.characteristicPairMap p i) (o.symm 1)
    have hi : a x = Finsupp.single i 1 :=
      P202.Homology.orientedCellEquiv_characteristic B.toBasedSpace F₂ F₂ p o.symm i 1
    have hx : a.symm (Finsupp.single i 1) = x :=
      (congrArg a.symm hi).symm.trans (a.symm_apply_apply x)
    change F.map (baseLayerIso B p).hom (a.symm (Finsupp.single i 1)) =
      F.map (characteristic B p i) (d (o.symm 1))
    refine (congrArg (fun y => F.map (baseLayerIso B p).hom y) hx).trans ?_
    have h := congrArg F.map (characteristic_comparison B p i)
    rw [F.map_comp, F.map_comp] at h
    exact congrArg (fun f => f (o.symm 1)) h


theorem transportCore : Expected.transport.{u} := by
  intro n hn B hB
  haveI : PathConnectedSpace B.toBasedSpace := hB.2.2.1 (by omega)
  haveI : Subsingleton (HomotopyGroup.Pi 1 B.toBasedSpace B.point) := hB.1 0 (by omega)
  let e := HomotopyGroup.pi1EquivFundamentalGroup (X := B.toBasedSpace) (x := B.point)
  haveI : Subsingleton (FundamentalGroup B.toBasedSpace B.point) :=
    e.symm.injective.subsingleton
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x γ => Path.Homotopic.Quotient.eq.mp ?_⟩
  let eₓ := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected B.point x
  haveI : Subsingleton (FundamentalGroup B.toBasedSpace x) :=
    eₓ.symm.injective.subsingleton
  exact congrArg FundamentalGroup.toPath (Subsingleton.elim
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x))))

/-- The point fiber of endpoint evaluation has the compact-open topology on
paths with both endpoints fixed. At the basepoint this identifies it with loops. -/
def endpointFiberHomeomorph (B : BasedCW.{u}) (b : B.toBasedSpace) :
    Path B.point b ≃ₜ {γ : pathSpace B // endpoint B γ = b} where
  toFun γ := ⟨⟨γ.toContinuousMap, γ.source⟩, γ.target⟩
  invFun γ := ⟨γ.val.val, γ.val.property, γ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_induced_dom.subtype_mk _).subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_subtype_val.comp continuous_subtype_val)

/-- The based path space contracts by shortening each path toward its start. -/
theorem pathSpace_contractible (B : BasedCW.{u}) : ContractibleSpace (pathSpace B) := by
  apply (contractible_iff_id_nullhomotopic (pathSpace B)).mpr
  let z : pathSpace B := ⟨ContinuousMap.const _ B.point, rfl⟩
  let H (w : unitInterval × pathSpace B) : C(unitInterval, B.toBasedSpace) :=
    ⟨fun t => w.2.val (unitInterval.symm w.1 * t), by fun_prop⟩
  have hc : Continuous H := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst.snd).prodMk
        ((unitInterval.continuous_symm.comp continuous_fst.fst).mul continuous_snd))
  have hstart (w : unitInterval × pathSpace B) : H w 0 = B.point := by
    change w.2.val (unitInterval.symm w.1 * 0) = B.point
    rw [mul_zero]
    exact w.2.property
  refine ⟨z, ⟨{
    toFun := fun w => ⟨H w, hstart w⟩
    continuous_toFun := hc.subtype_mk hstart
    map_zero_left := fun x => Subtype.ext (ContinuousMap.ext fun t => by
      change x.val (unitInterval.symm 0 * t) = x.val t
      rw [unitInterval.symm_zero, one_mul])
    map_one_left := fun x => Subtype.ext (ContinuousMap.ext fun t => by
      change x.val (unitInterval.symm 1 * t) = B.point
      rw [unitInterval.symm_one, zero_mul]; exact x.property)
  }⟩⟩

/-- Endpoint evaluation lifts homotopies of arbitrary parameter spaces.
The original path occupies the fraction 1/(1+t) at homotopy time t. -/
theorem endpoint_homotopy_lift (B : BasedCW.{u}) {W : Type*} [TopologicalSpace W]
    (g : C(W, pathSpace B)) (H : C(unitInterval × W, B.toBasedSpace))
    (hzero : ∀ w, H (0, w) = endpoint B (g w)) :
    ∃ L : C(unitInterval × W, pathSpace B),
      (∀ w, L (0, w) = g w) ∧ ∀ t w, endpoint B (L (t, w)) = H (t, w) := by
  have hzero' (w : W) : H (0, w) = (g w).val 1 := hzero w
  let clamp := Set.projIcc (0 : ℝ) 1 zero_le_one
  let v (w : (unitInterval × W) × unitInterval) : ℝ := (1 + (w.1.1 : ℝ)) * w.2
  have cv : Continuous v := by
    dsimp [v]
    fun_prop
  let L₀ (w : (unitInterval × W) × unitInterval) : B.toBasedSpace :=
    (g w.1.2).val (clamp (v w))
  let L₁ (w : (unitInterval × W) × unitInterval) : B.toBasedSpace :=
    H (clamp (v w - 1), w.1.2)
  have cclamp : Continuous clamp := continuous_projIcc
  have c₀ : Continuous L₀ :=
    (continuous_subtype_val.comp (g.continuous.comp continuous_fst.snd)).eval (cclamp.comp cv)
  have c₁ : Continuous L₁ :=
    H.continuous.comp ((cclamp.comp (cv.sub continuous_const)).prodMk continuous_fst.snd)
  let uncurryL (w : (unitInterval × W) × unitInterval) :=
    if v w ≤ 1 then L₀ w else L₁ w
  have cL : Continuous uncurryL := by
    apply Continuous.if_le c₀ c₁ cv continuous_const
    intro w hw
    change v w = 1 at hw
    change (g w.1.2).val (clamp (v w)) = H (clamp (v w - 1), w.1.2)
    simpa [hw, clamp, Set.projIcc_of_mem] using (hzero' w.1.2).symm
  let Lc := (⟨uncurryL, cL⟩ : C((unitInterval × W) × unitInterval, B.toBasedSpace)).curry
  have hstart (w : unitInterval × W) : Lc w 0 = B.point := by
    change uncurryL (w, 0) = B.point
    simpa [uncurryL, L₀, v, clamp, Set.projIcc_of_mem] using (g w.2).property
  let L : C(unitInterval × W, pathSpace B) :=
    ⟨fun w => ⟨Lc w, hstart w⟩, Lc.continuous.subtype_mk _⟩
  refine ⟨L, ?_, ?_⟩
  · intro w
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change uncurryL ((0, w), t) = (g w).val t
    have ht : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := t.property
    simp [uncurryL, L₀, v, ht.2, clamp, Set.projIcc_of_mem _ ht]
  · intro t w
    change uncurryL ((t, w), 1) = H (t, w)
    by_cases ht : t = 0
    · subst t
      simpa [uncurryL, L₀, v, clamp, Set.projIcc_of_mem] using (hzero' w).symm
    · have ht' : ¬ (1 + (t : ℝ)) ≤ 1 := by
        have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1
          (fun he => ht (Subtype.ext he.symm))
        linarith
      simp [uncurryL, L₁, v, ht', clamp, Set.projIcc_of_mem _ t.property]

set_option maxHeartbeats 500000 in
/-- Cancel an appended path followed by its reverse, continuously in all
parameters and with both endpoints fixed. -/
theorem appendCancelHomotopy {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    {a b c : W → X} (γ : ∀ w, Path (a w) (b w)) (suf : ∀ w, Path (b w) (c w))
    (hγ : Continuous ↿γ) (hsuf : Continuous ↿suf) :
    ∃ H : C((unitInterval × W) × unitInterval, X),
      (∀ w t, H ((0, w), t) = γ w t) ∧
      (∀ w t, H ((1, w), t) = ((γ w).trans (suf w)).trans (suf w).symm t) ∧
      (∀ r w, H ((r, w), 0) = a w) ∧ (∀ r w, H ((r, w), 1) = b w) := by
  let T := (unitInterval × W) × unitInterval
  let r (w : T) : ℝ := w.1.1
  let v (w : T) : ℝ := (1 + 3 * r w) * w.2
  let f₀ (w : T) := (γ w.1.2).extend (v w)
  let f₁ (w : T) := (suf w.1.2).extend (v w - 1)
  let f₂ (w : T) := (suf w.1.2).extend ((1 + 3 * r w - v w) / 2)
  have cr : Continuous r := continuous_subtype_val.comp continuous_fst.fst
  have ct : Continuous (fun w : T => ((w : (unitInterval × W) × unitInterval).2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have ctime : Continuous (fun w : T => 1 + 3 * r w) :=
    continuous_const.add (continuous_const.mul cr)
  have cv : Continuous v := ctime.mul ct
  have hcγ := Path.continuous_uncurry_extend_of_continuous_family γ hγ
  have hcsuf := Path.continuous_uncurry_extend_of_continuous_family suf hsuf
  have c₀ : Continuous f₀ := hcγ.comp (continuous_fst.snd.prodMk cv)
  have c₁ : Continuous f₁ := hcsuf.comp (continuous_fst.snd.prodMk (cv.sub continuous_const))
  have c₂ : Continuous f₂ := hcsuf.comp (continuous_fst.snd.prodMk
    ((ctime.sub cv).div_const 2))
  let rest (w : T) := if v w ≤ 1 + r w then f₁ w else f₂ w
  have crest : Continuous rest := by
    apply Continuous.if_le c₁ c₂ cv (continuous_const.add cr)
    intro w hw
    change v w = 1 + r w at hw
    apply congrArg ((suf w.1.2).extend : ℝ → X)
    linarith
  let H (w : T) := if v w ≤ 1 then f₀ w else rest w
  have cH : Continuous H := by
    apply Continuous.if_le c₀ crest cv continuous_const
    intro w hw
    change v w = 1 at hw
    have hr : 0 ≤ r w := w.1.1.property.1
    have hvr : v w ≤ 1 + r w := by linarith
    change f₀ w = rest w
    rw [show rest w = f₁ w from if_pos hvr]
    simp [f₀, f₁, hw, Path.extend_one, Path.extend_zero]
  refine ⟨⟨H, cH⟩, ?_, ?_, ?_, ?_⟩
  · intro w t
    change H ((0,w),t) = _
    simp [H, f₀, v, r, t.property.2, Path.extend_extends']
  · intro w t
    change H ((1,w),t) = _
    rw [← Path.extend_extends' (((γ w).trans (suf w)).trans (suf w).symm) t]
    by_cases h₁ : (t : ℝ) ≤ 1 / 4
    · rw [Path.extend_trans_of_le_half _ _ (by linarith : (t : ℝ) ≤ 1 / 2),
        Path.extend_trans_of_le_half _ _ (by linarith : 2 * (t : ℝ) ≤ 1 / 2)]
      have hv : 4 * (t : ℝ) ≤ 1 := by linarith
      norm_num [H, f₀, v, r, hv]
      ring_nf
    · by_cases h₂ : (t : ℝ) ≤ 1 / 2
      · rw [Path.extend_trans_of_le_half _ _ h₂,
          Path.extend_trans_of_half_le _ _ (by linarith : 1 / 2 ≤ 2 * (t : ℝ))]
        have hv : ¬ 4 * (t : ℝ) ≤ 1 := by linarith
        have hv' : 4 * (t : ℝ) ≤ 2 := by linarith
        norm_num [H, rest, f₁, v, r, hv, hv']
        ring_nf
      · rw [Path.extend_trans_of_half_le _ _ (le_of_lt (lt_of_not_ge h₂)),
          Path.extend_symm_apply]
        have hv : ¬ 4 * (t : ℝ) ≤ 1 := by linarith
        have hv' : ¬ 4 * (t : ℝ) ≤ 2 := by linarith
        norm_num [H, rest, f₂, v, r, hv, hv']
        ring_nf
  · intro s w
    change H ((s,w),0) = _
    simp [H, f₀, v, Path.extend_zero]
  · intro s w
    change H ((s,w),1) = _
    by_cases hs : s = 0
    · subst s
      simp [H, f₀, v, r, Path.extend_one]
    · have hp : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1
        (fun he => hs (Subtype.ext he.symm))
      have hv : ¬ 1 + 3 * (s : ℝ) ≤ 1 := by linarith
      have hv' : ¬ 1 + 3 * (s : ℝ) ≤ 1 + (s : ℝ) := by linarith
      simp [H, rest, f₂, v, r, hv, hv', Path.extend_zero]

section Pullback

variable {B : BasedCW.{u}}

/-- Pullback of endpoint evaluation over a topological pair. -/
def pullPair (P : Pair.{u}) (a : P.space ⟶ B.space) : Pair.{u} :=
  ⟨TopCat.of {x : P.space × pathSpace B // endpoint B x.2 = a x.1},
    {x | x.val.1 ∈ P.subspace}⟩

def pullPairMap {P Q : Pair.{u}} (f : P ⟶ Q) (a : Q.space ⟶ B.space) :
    pullPair P (f.map ≫ a) ⟶ pullPair Q a :=
  ⟨TopCat.ofHom ⟨fun x => ⟨(f.map x.val.1, x.val.2), x.property⟩,
    ((f.map.hom.continuous.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd).subtype_mk _⟩, fun _ h => f.mapsTo h⟩

/-- A collar deformation in the base induces a homotopy equivalence of
the inverse images of the two second terms. -/
theorem pullEnlargement_isIso (P : Pair.{u}) (a : P.space ⟶ B.space) (N : Set P.space)
    (h : P202.Cellular.StrongDeformationRetracts P.subspace N) (k : ℤ) :
    IsIso ((relativeHomologyFunctor F₂ k).map
      (pullPairMap (⟨𝟙 P.space, h.1⟩ : P ⟶ ⟨P.space, N⟩) a)) := by
  obtain ⟨hPN, H, h0, h1, hfix⟩ := h
  let Q : Pair.{u} := ⟨P.space, N⟩
  let f : pullPair P a ⟶ pullPair Q a :=
    pullPairMap (⟨𝟙 P.space, hPN⟩ : P ⟶ Q) a
  let W := (pullPair Q a).sub
  have cw : Continuous (fun x : W => x.val.val) :=
    (continuous_subtype_val : Continuous
      (Subtype.val : (pullPair Q a).space → P.space × pathSpace B)).comp
        (pullPair Q a).inclusion.hom.continuous
  let γ : C(W, pathSpace B) := ⟨fun x => x.val.val.2, cw.snd⟩
  let b : C(W, N) := ⟨fun x => ⟨x.val.val.1, x.property⟩, cw.fst.subtype_mk _⟩
  let hN : C(unitInterval × W, N) :=
    ⟨fun w => H (b w.2, w.1), H.continuous.comp ((b.continuous.comp continuous_snd).prodMk continuous_fst)⟩
  let hB : C(unitInterval × W, B.toBasedSpace) :=
    ⟨fun w => a (hN w).val, a.hom.continuous.comp (continuous_subtype_val.comp hN.continuous)⟩
  have hh0 (w : W) : hB (0, w) = endpoint B (γ w) := by
    change a (H (b w, 0)).val = _
    rw [h0]
    exact w.val.property.symm
  obtain ⟨L, hL0, hL⟩ := endpoint_homotopy_lift B γ hB hh0
  let liftH : C(unitInterval × W, W) :=
    ⟨fun w => ⟨⟨((hN w).val, L w), hL w.1 w.2⟩, (hN w).property⟩,
      (((continuous_subtype_val.comp hN.continuous).prodMk L.continuous).subtype_mk _).subtype_mk _⟩
  have hs (w : W) : liftH (0, w) = w :=
    Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val (h0 (b w))) (hL0 w)))
  let r : W ⟶ (pullPair P a).sub :=
    TopCat.ofHom ⟨fun x => ⟨(liftH (1,x)).val, h1 (b x)⟩,
      (continuous_subtype_val.comp (liftH.continuous.comp
        (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hrf : TopCat.Homotopy (𝟙 W) (r ≫ f.restrict) :=
    ⟨liftH, hs, fun _ => rfl⟩
  have hfr : TopCat.Homotopy (𝟙 (pullPair P a).sub) (f.restrict ≫ r) := by
    have hstay (w : unitInterval × (pullPair P a).sub) :
        (liftH (w.1, f.restrict w.2)).val.val.1 ∈ P.subspace := by
      change (H (b (f.restrict w.2), w.1)).val ∈ P.subspace
      have hw : (b (f.restrict w.2)).val ∈ P.subspace := w.2.property
      rw [hfix _ _ hw]
      exact hw
    refine ⟨⟨fun w => ⟨(liftH (w.1, f.restrict w.2)).val, hstay w⟩,
      (continuous_subtype_val.comp (liftH.continuous.comp
        (continuous_fst.prodMk (f.restrict.hom.continuous.comp continuous_snd)))).subtype_mk _⟩,
      ?_, fun _ => rfl⟩
    intro x
    change (⟨(liftH (0, f.restrict x)).val, _⟩ : (pullPair P a).sub) = x
    apply Subtype.ext
    exact congrArg (fun w : W => w.val) (hs (f.restrict x))
  change IsIso ((relativeHomologyFunctor F₂ k).map f)
  apply P202.Homology.CellLocalization.relativeMap_isIso_of_absolute F₂ F₂ f
  · intro j
    exact (P202.PrismHomotopy.homologyIso F₂ F₂ f.restrict r hfr.symm hrf.symm j).1
  · intro j
    change IsIso ((homologyFunctor F₂ j).map (𝟙 (pullPair P a).space))
    rw [(homologyFunctor F₂ j).map_id]
    infer_instance

private def pullExcisionData (D : P202Specs.Excision.Data.{u}) (a : D.pair.space ⟶ B.space) :
    P202Specs.Excision.Data.{u} where
  pair := pullPair D.pair a
  removed := {x | x.val.1 ∈ D.removed}
  subset := fun _ h => D.subset h
  closure_subset := by
    let pr : (pullPair D.pair a).space → D.pair.space := fun x => x.val.1
    have hp : Continuous pr := continuous_subtype_val.fst
    exact (hp.closure_preimage_subset D.removed).trans
      ((Set.preimage_mono D.closure_subset).trans (preimage_interior_subset_interior_preimage hp))

private def pullExcisionMap {D E : P202Specs.Excision.Data.{u}}
    (f : P202Specs.Excision.Map D E) (a : E.pair.space ⟶ B.space) :
    P202Specs.Excision.Map (pullExcisionData D (f.pairMap.map ≫ a)) (pullExcisionData E a) where
  pairMap := pullPairMap f.pairMap a
  outside := fun _ hx => f.outside hx

private def pullComplementHomeomorph {D E : P202Specs.Excision.Data.{u}}
    (f : P202Specs.Excision.Map D E) (a : E.pair.space ⟶ B.space)
    (e : D.excised.space ≃ₜ E.excised.space) (he : ∀ x, e x = f.excised.map x) :
    (pullExcisionData D (f.pairMap.map ≫ a)).excised.space ≃ₜ
      (pullExcisionData E a).excised.space := by
  let m := pullExcisionMap f a
  let src (y : (pullExcisionData E a).excised.space) : E.excised.space :=
    ⟨y.val.val.1, y.property⟩
  have hsrc (y : (pullExcisionData E a).excised.space) :
      f.pairMap.map (e.symm (src y)).val = y.val.val.1 :=
    congrArg Subtype.val ((he (e.symm (src y))).symm.trans (e.apply_symm_apply (src y)))
  refine
    { toFun := m.excised.map
      invFun := fun y => ⟨⟨((e.symm (src y)).val, y.val.val.2),
        y.val.property.trans (congrArg (fun z => a z) (hsrc y)).symm⟩, (e.symm (src y)).property⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := m.excised.map.hom.continuous
      continuous_invFun := ?_ }
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val
        ((congrArg e.symm (he ⟨x.val.val.1, x.property⟩)).symm.trans (e.symm_apply_apply _))
    · rfl
  · intro y
    exact Subtype.ext (Subtype.ext (Prod.ext (hsrc y) rfl))
  · let T := pullExcisionData E a
    have cv : Continuous (fun y : T.excised.space => y.val.val) :=
      (continuous_subtype_val : Continuous
        (Subtype.val : (pullPair E.pair a).space → E.pair.space × pathSpace B)).comp
          T.inclusion.map.hom.continuous
    have csrc : Continuous src := cv.fst.subtype_mk _
    have c₁ := D.inclusion.map.hom.continuous.comp (e.symm.continuous.comp csrc)
    exact ((c₁.prodMk cv.snd).subtype_mk _).subtype_mk _

/-- A map identified by excision in the base remains identified after
pullback along the endpoint fibration. -/
theorem pullExcisionMap_isIso {D E : P202Specs.Excision.Data.{u}}
    (f : P202Specs.Excision.Map D E) (a : E.pair.space ⟶ B.space)
    (e : D.excised.space ≃ₜ E.excised.space) (he : ∀ x, e x = f.excised.map x)
    (hsub : ∀ x : D.excised.space, e x ∈ E.excised.subspace ↔ x ∈ D.excised.subspace)
    (j : ℕ) : IsIso ((relativeHomologyFunctor F₂ j).map (pullPairMap f.pairMap a)) := by
  let m := pullExcisionMap f a
  let d := pullExcisionData D (f.pairMap.map ≫ a)
  let t := pullExcisionData E a
  let E' := pullComplementHomeomorph f a e he
  have h' (x : d.excised.space) : E' x ∈ t.excised.subspace ↔ x ∈ d.excised.subspace := by
    change f.pairMap.map x.val.val.1 ∈ E.pair.subspace ↔ x.val.val.1 ∈ D.pair.subspace
    let y : D.excised.space := ⟨x.val.val.1, x.property⟩
    exact (congrArg (fun z : E.excised.space => z ∈ E.excised.subspace) (he y)).symm.to_iff.trans
      (hsub y)
  let F := relativeHomologyFunctor F₂ (j : ℤ)
  have hd : IsIso (F.map d.inclusion) := P202.Homology.Coefficients.excision F₂ F₂ d j
  haveI : IsIso (F.map t.inclusion) := P202.Homology.Coefficients.excision F₂ F₂ t j
  haveI : IsIso (F.map m.excised) := by
    change IsIso (F.map (pairIsoOfHomeomorph E' h').hom)
    infer_instance
  have hcomp : F.map d.inclusion ≫ F.map m.pairMap = F.map m.excised ≫ F.map t.inclusion := by
    rw [← F.map_comp, ← F.map_comp, m.square]
  have hdm : IsIso (F.map d.inclusion ≫ F.map m.pairMap) := by
    rw [hcomp]
    infer_instance
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (F.map d.inclusion) (F.map m.pairMap) hd hdm

open P202.Homology.CellLocalization in
/-- The sum of pulled-back characteristic disks computes the skeletal layer
homology, before the disk bundles are trivialized. -/
theorem pulledCharacteristicDiskMap_isIso (B : BasedCW.{u}) (p j : ℕ) :
    letI := JointGeometry.SpaceCofibers.cwStructure B
    let X := B.toBasedSpace
    let a : (P202Specs.CellularChains.skeletalPair X p).space ⟶ B.space :=
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    IsIso ((relativeHomologyFunctor F₂ j).map (pullPairMap (characteristicDiskSumMap X p) a)) := by
  letI := JointGeometry.SpaceCofibers.cwStructure B
  let X := B.toBasedSpace
  let a : (P202Specs.CellularChains.skeletalPair X p).space ⟶ B.space :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let P := characteristicDiskSumPair X p
  let Q := P202Specs.CellularChains.skeletalPair X p
  let D := diskCollarExcision X p
  let E := skeletalCollarExcision X p
  let c := characteristicDiskSumMap X p
  let c' := collarExcisionMap X p
  let f : P ⟶ D.pair := ⟨𝟙 _, diskSumBoundary_subset_collar X p⟩
  let g : Q ⟶ E.pair := ⟨𝟙 _, collarNeighborhood_contains X p⟩
  let F := relativeHomologyFunctor F₂ (j : ℤ)
  haveI hf : IsIso (F.map (pullPairMap f (c.map ≫ a))) :=
    pullEnlargement_isIso P (c.map ≫ a) _ (diskSumCollar_deformation X p) j
  haveI hg : IsIso (F.map (pullPairMap g a)) :=
    pullEnlargement_isIso Q a _ (collarNeighborhood_deformation X p) j
  haveI hc' : IsIso (F.map (pullPairMap c'.pairMap a)) :=
    pullExcisionMap_isIso c' a (complementHomeomorph X p) (complementHomeomorph_eq X p)
      (by
        intro x
        have h := (complementPairIso_hom X p)
        have hmem (y : D.excised.space) : (complementPairIso X p).hom.map y ∈ E.excised.subspace ↔
            y ∈ D.excised.subspace := by
          refine ⟨fun hy => ?_, fun hy => (complementPairIso X p).hom.mapsTo hy⟩
          have h' := (complementPairIso X p).inv.mapsTo hy
          have he := congrArg (fun z : D.excised ⟶ D.excised => z.map y)
            (complementPairIso X p).hom_inv_id
          change (complementPairIso X p).inv.map ((complementPairIso X p).hom.map y) = y at he
          exact he ▸ h'
        have he := congrArg (fun z : D.excised ⟶ E.excised => z.map x) h
        have he' : (complementPairIso X p).hom.map x = complementHomeomorph X p x :=
          he.trans (complementHomeomorph_eq X p x).symm
        exact (congrArg (fun y : E.excised.space => y ∈ E.excised.subspace) he').symm.to_iff.trans
          (hmem x)) j
  have hcomp : pullPairMap c a ≫ pullPairMap g a =
      pullPairMap f (c.map ≫ a) ≫ pullPairMap c'.pairMap a :=
    P202Specs.RelativeSingularChains.PairMap.ext _ _ rfl
  have hira : IsIso (F.map (pullPairMap f (c.map ≫ a)) ≫ F.map (pullPairMap c'.pairMap a)) :=
    IsIso.comp_isIso' hf hc'
  have hirb : IsIso (F.map (pullPairMap f (c.map ≫ a) ≫ pullPairMap c'.pairMap a)) :=
    (F.map_comp _ _).symm ▸ hira
  have hir : IsIso (F.map (pullPairMap c a ≫ pullPairMap g a)) :=
    (congrArg F.map hcomp).symm ▸ hirb
  have hc : IsIso (F.map (pullPairMap c a) ≫ F.map (pullPairMap g a)) :=
    (F.map_comp _ _) ▸ hir
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (F.map (pullPairMap c a)) (F.map (pullPairMap g a)) hg hc

/-- The pullback model of a base skeletal pair projects homeomorphically
to the skeletal pair in the actual endpoint filtration. -/
def pullBaseLayerIso (B : BasedCW.{u}) (p : ℕ) :
    letI := JointGeometry.SpaceCofibers.cwStructure B
    let P := P202Specs.CellularChains.skeletalPair B.toBasedSpace p
    let a : P.space ⟶ B.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    pullPair P a ≅ layer (endpoint B) p := by
  letI := JointGeometry.SpaceCofibers.cwStructure B
  let P := P202Specs.CellularChains.skeletalPair B.toBasedSpace p
  let a : P.space ⟶ B.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hs (m : ℕ) (x : B.toBasedSpace) : x ∈ P202.Cellular.skeletonLT B.toBasedSpace m ↔
      x ∈ skeletonBelow B m :=
    (congrArg (fun S : Set B.toBasedSpace => x ∈ S) (skeletonLT_eq B m)).to_iff
  let e : (pullPair P a).space ≃ₜ (layer (endpoint B) p).space :=
    { toFun := fun x => ⟨x.val.2, (hs (p + 1) _).mp (x.property.symm ▸ x.val.1.property)⟩
      invFun := fun x => ⟨(⟨endpoint B x.val, (hs (p+1) _).mpr x.property⟩, x.val), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext (Subtype.ext x.property) rfl)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.snd.subtype_mk _
      continuous_invFun :=
        (((endpoint B).hom.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
          continuous_subtype_val |>.subtype_mk _ }
  refine pairIsoOfHomeomorph e ?_
  intro x
  change endpoint B x.val.2 ∈ skeletonBelow B p ↔ x.val.1.val ∈
    P202.Cellular.skeletonLT B.toBasedSpace p
  have hx : endpoint B x.val.2 = x.val.1.val := x.property
  rw [hx]
  exact (hs p _).symm

open Top03Specs.HomologyCrossProduct (unionPair)

private def fiberProduct (B : BasedCW.{u}) (P : Pair.{u}) : Pair.{u} :=
  unionPair P (emptyPair (fiber B))

private def pullPath {P : Pair.{u}} {a : P.space ⟶ B.space} (x : (pullPair P a).space) :
    Path B.point (a x.val.1) := ⟨x.val.2.val, x.val.2.property, x.property⟩

private theorem pullPath_continuous {P : Pair.{u}} (a : P.space ⟶ B.space) :
    Continuous ↿(pullPath (a := a)) := by
  change Continuous (fun w : (pullPair P a).space × unitInterval => w.1.val.2.val w.2)
  have c₀ : Continuous (Subtype.val : (pullPair P a).space → P.space × pathSpace B) :=
    continuous_subtype_val
  have c₁ : Continuous (Subtype.val : pathSpace B → C(unitInterval, B.toBasedSpace)) :=
    continuous_subtype_val
  exact (c₁.comp (c₀.snd.comp continuous_fst)).eval continuous_snd

set_option maxHeartbeats 900000 in
/-- Appending a continuous family of reference paths trivializes the
pullback on relative homology. The displayed map preserves the disk coordinate. -/
theorem productToPull_isIso (P : Pair.{u}) (a : P.space ⟶ B.space)
    (s : ∀ x, Path B.point (a x)) (cs : Continuous ↿s) :
    ∃ f : fiberProduct B P ⟶ pullPair P a,
      (∀ x : (fiberProduct B P).space, (f.map x).val.1 = x.1) ∧
      (∀ (x : (fiberProduct B P).space) (t : unitInterval),
        (f.map x).val.2.val t = (x.2.trans (s x.1)) t) ∧
      ∀ k : ℤ, IsIso ((relativeHomologyFunctor F₂ k).map f) := by
  let Q := fiberProduct B P
  let T := pullPair P a
  let γ (x : Q.space) : Path B.point B.point := x.2
  let sQ (x : Q.space) : Path B.point (a x.1) := s x.1
  have cγ : Continuous ↿γ :=
    (Path.continuous_uncurry_iff.mpr (continuous_id : Continuous (@id (Path B.point B.point)))).comp
      (continuous_fst.snd.prodMk continuous_snd)
  have csQ : Continuous ↿sQ := cs.comp (continuous_fst.fst.prodMk continuous_snd)
  let h (x : Q.space) := (γ x).trans (sQ x)
  have ch : Continuous ↿h := Path.trans_continuous_family γ cγ sQ csQ
  let g (x : Q.space) : pathSpace B := ⟨(h x).toContinuousMap, (h x).source⟩
  have cg : Continuous g := (ContinuousMap.continuous_of_continuous_uncurry _ ch).subtype_mk _
  let f : Q ⟶ T :=
    ⟨TopCat.ofHom ⟨fun x => ⟨(x.1, g x), (h x).target⟩,
      (continuous_fst.prodMk cg).subtype_mk _⟩, fun _ hx => hx.resolve_right (Set.notMem_empty _)⟩
  let sT (x : T.space) : Path (a x.val.1) B.point := (s x.val.1).symm
  have csT : Continuous ↿sT := Path.symm_continuous_family _
    (cs.comp (continuous_fst.subtype_val.fst.prodMk continuous_snd))
  let i (x : T.space) := (pullPath x).trans (sT x)
  have ci : Continuous i :=
    Path.continuous_uncurry_iff.mp (Path.trans_continuous_family _ (pullPath_continuous a) sT csT)
  let r : T ⟶ Q :=
    ⟨TopCat.ofHom ⟨fun x => (x.val.1, i x), continuous_subtype_val.fst.prodMk ci⟩,
      fun _ hx => Or.inl hx⟩
  obtain ⟨H, hH₀, hH₁, hHs, hHt⟩ := appendCancelHomotopy γ sQ cγ csQ
  let V (w : unitInterval × Q.space) : Path B.point B.point :=
    ⟨H.curry w, hHs w.1 w.2, hHt w.1 w.2⟩
  have cv : Continuous V := Path.continuous_uncurry_iff.mp H.continuous
  have hfr : P202Specs.PrismHomotopy.PairHomotopy (𝟙 Q) (f ≫ r) := by
    refine ⟨⟨⟨fun w => (w.2.1, V w), continuous_snd.fst.prodMk cv⟩, ?_, ?_⟩, fun _ x => x.property⟩
    · intro x
      exact Prod.ext rfl (Path.ext (funext (hH₀ x)))
    · intro x
      exact Prod.ext rfl (Path.ext (funext (hH₁ x)))
  obtain ⟨J, hJ₀, hJ₁, hJs, hJt⟩ :=
    appendCancelHomotopy (pullPath (a := a)) sT (pullPath_continuous a) csT
  let L (w : unitInterval × T.space) : pathSpace B := ⟨J.curry w, hJs w.1 w.2⟩
  have cL : Continuous L := J.curry.continuous.subtype_mk _
  have hrf : P202Specs.PrismHomotopy.PairHomotopy (𝟙 T) (r ≫ f) := by
    refine ⟨⟨⟨fun w => ⟨(w.2.val.1, L w), hJt w.1 w.2⟩,
        (continuous_snd.subtype_val.fst.prodMk cL).subtype_mk _⟩, ?_, ?_⟩,
      fun _ x => x.property⟩
    · intro x
      exact Subtype.ext (Prod.ext rfl (Subtype.ext (ContinuousMap.ext (hJ₀ x))))
    · intro x
      refine Subtype.ext (Prod.ext rfl (Subtype.ext (ContinuousMap.ext fun t => ?_)))
      exact (hJ₁ x t).trans (congrArg (fun q => ((pullPath x).trans (sT x)).trans q t)
        (Path.symm_symm (s x.val.1)))
  refine ⟨f, fun _ => rfl, fun _ _ => rfl, fun k => ?_⟩
  let F := relativeHomologyFunctor F₂ k
  refine ⟨⟨F.map r, ?_, ?_⟩⟩
  · exact (F.map_comp f r).symm.trans
      (((P202.PrismHomotopy.relativeHomology F₂ F₂ hfr k).1).symm.trans (F.map_id Q))
  · exact (F.map_comp r f).symm.trans
      (((P202.PrismHomotopy.relativeHomology F₂ F₂ hrf k).1).symm.trans (F.map_id T))

private theorem productCollar {P : Pair.{u}} (N : Set P.space)
    (h : P202.Cellular.StrongDeformationRetracts P.subspace N) :
    P202.Cellular.StrongDeformationRetracts (fiberProduct B P).subspace
      (fiberProduct B (⟨P.space, N⟩ : Pair.{u})).subspace := by
  rcases h with ⟨hsub, H, h₀, h₁, hfix⟩
  let U : Set (fiberProduct B P).space := (fiberProduct B (⟨P.space, N⟩ : Pair.{u})).subspace
  have hU (x : (fiberProduct B P).space) : x ∈ U ↔ x.1 ∈ N :=
    ⟨fun hx => hx.resolve_right (Set.notMem_empty _), Or.inl⟩
  have cU : Continuous (Subtype.val : U → (fiberProduct B P).space) := continuous_subtype_val
  have cp : Continuous (fun x : (fiberProduct B P).space => x.1) := continuous_fst
  have cq : Continuous (fun x : (fiberProduct B P).space => x.2) := continuous_snd
  let b : C(U, N) := ⟨fun x => ⟨x.val.1, (hU x.val).1 x.property⟩,
    (cp.comp cU).subtype_mk _⟩
  let H' : C(U × unitInterval, U) :=
    ⟨fun w => ⟨((H (b w.1, w.2)).val, w.1.val.2), (hU _).2 (H (b w.1, w.2)).property⟩,
      (((continuous_subtype_val.comp (H.continuous.comp
        ((b.continuous.comp continuous_fst).prodMk continuous_snd))).prodMk
        (cq.comp (cU.comp continuous_fst))).subtype_mk _)⟩
  refine ⟨fun x hx => (hU x).2 (hsub (hx.resolve_right (Set.notMem_empty _))),
    H', ?_, ?_, ?_⟩
  · intro x
    exact Subtype.ext (Prod.ext (congrArg Subtype.val (h₀ (b x))) rfl)
  · intro x
    exact Or.inl (h₁ (b x))
  · intro x t hx
    exact Subtype.ext (Prod.ext
      (congrArg Subtype.val (hfix (b x) t (hx.resolve_right (Set.notMem_empty _)))) rfl)

open Top03Specs.RelativeHomologyKunneth in
/-- Field-valued relative Künneth for open pairs, with its degreewise
normalization on the actual relative shuffle product. -/
theorem exists_openProductHomologyEquiv (P Q : OpenPair.{u}) :
    ∃ e : ∀ k : ℕ, TensorSum F₂ P.val Q.val k ≃ₗ[F₂] HR F₂ (unionPair P.val Q.val) k,
      ∀ p q : ℕ, (e (p+q)).toLinearMap.comp (DirectSum.lof F₂ _ _
        (⟨(p,q), rfl⟩ : P202Specs.AlexanderWhitney.Diagonal (p+q))) =
        Top03Specs.HomologyCrossProduct.homologyCrossProduct F₂ P.val Q.val p q := by
  classical
  obtain ⟨M, T, ⟨S⟩, _⟩ := Top03.Products.relativeHomologyKunneth.{0,u} F₂
  have ht (k : ℕ) : Subsingleton (TorSum F₂ M T P.val Q.val k) := by
    have hi (i : P202Specs.TopologicalKunneth.TailDiagonal k) :
        Subsingleton (TorSummand F₂ M P.val Q.val i.val) :=
      P103.Ch11.VanishingAndFlatness.tor_left_flat F₂ _ (HR F₂ Q.val i.val.2)
        (P103.Ch02.FlatnessTests.projective_flat F₂ _ inferInstance)
        (M P.val i.val.1).val (M P.val i.val.1).property 0
    unfold TorSum
    let (i : P202Specs.TopologicalKunneth.TailDiagonal k) :
        Zero (TorSummand F₂ M P.val Q.val i.val) :=
      (inferInstance : AddCommGroup (TorSummand F₂ M P.val Q.val i.val)).toZero
    change Subsingleton (Π₀ i : P202Specs.TopologicalKunneth.TailDiagonal k,
      TorSummand F₂ M P.val Q.val i.val)
    exact ⟨fun x y => DFinsupp.ext fun i => (hi i).elim (x i) (y i)⟩
  let e (k : ℕ) := LinearEquiv.ofBijective (S.α P Q k)
    ⟨S.injective_α P Q k, fun z => (S.exact P Q k z).mp ((ht k).elim _ _)⟩
  exact ⟨e, S.α_product P Q⟩

open Top03Specs.RelativeHomologyKunneth in
open Top03.Products.Expected (productPairMap) in
/-- The relative shuffle coordinates for the path fiber product extend
from an open collar to the original pair. -/
theorem exists_fiberProductHomologyEquiv (P : Pair.{u}) (N : Set P.space)
    (ho : IsOpen N) (hc : P202.Cellular.StrongDeformationRetracts P.subspace N) :
    ∃ e : ∀ n : ℕ, TensorSum F₂ P (emptyPair (fiber B)) n ≃ₗ[F₂]
        HR F₂ (fiberProduct B P) n,
      ∀ (p q : ℕ) z, e (p+q) (DirectSum.lof F₂ _ _
        (⟨(p,q), rfl⟩ : P202Specs.AlexanderWhitney.Diagonal (p+q)) z) =
        Top03Specs.HomologyCrossProduct.homologyCrossProduct F₂ P (emptyPair (fiber B)) p q z := by
  classical
  let P' : Pair.{u} := ⟨P.space, N⟩
  let Q : Pair.{u} := emptyPair (fiber B)
  let a : P ⟶ P' := ⟨𝟙 _, hc.1⟩
  let g := (productPairMap a (𝟙 Q)).unionMap
  have hg : g = (⟨𝟙 _, (productCollar (B := B) N hc).1⟩ :
      fiberProduct B P ⟶ fiberProduct B P') :=
    P202Specs.RelativeSingularChains.PairMap.ext _ _ rfl
  let α (n : ℕ) : HR F₂ P n ≃ₗ[F₂] HR F₂ P' n := by
    haveI : IsIso ((relativeHomologyFunctor F₂ (n : ℤ)).map a) :=
      P202.Homology.CellLocalization.enlargement_isIso F₂ F₂ P N hc n
    exact (asIso ((relativeHomologyFunctor F₂ (n : ℤ)).map a)).toLinearEquiv
  let β (n : ℕ) : HR F₂ Q n ≃ₗ[F₂] HR F₂ Q n :=
    ((relativeHomologyFunctor F₂ (n : ℤ)).mapIso (Iso.refl Q)).toLinearEquiv
  let τ (n : ℕ) : HR F₂ (fiberProduct B P) n ≃ₗ[F₂] HR F₂ (fiberProduct B P') n := by
    haveI : IsIso ((relativeHomologyFunctor F₂ (n : ℤ)).map g) :=
      (congrArg ((relativeHomologyFunctor F₂ (n : ℤ)).map) hg).symm ▸
        (P202.Homology.CellLocalization.enlargement_isIso F₂ F₂ _ _ (productCollar (B := B) N hc) n)
    exact (asIso ((relativeHomologyFunctor F₂ (n : ℤ)).map g)).toLinearEquiv
  obtain ⟨e, he⟩ := exists_openProductHomologyEquiv ⟨P', ho⟩ ⟨Q, isOpen_empty⟩
  let d (n : ℕ) : TensorSum F₂ P Q n ≃ₗ[F₂] TensorSum F₂ P' Q n :=
    DirectSum.congrLinearEquiv (fun i : P202Specs.AlexanderWhitney.Diagonal n =>
      TensorProduct.congr (α i.val.1) (β i.val.2))
  refine ⟨fun n => (d n).trans ((e n).trans (τ n).symm), ?_⟩
  intro p q z
  let i : P202Specs.AlexanderWhitney.Diagonal (p+q) := ⟨(p,q), rfl⟩
  let lo := DirectSum.lof F₂ _ (fun j => TensorSummand F₂ P Q j.val) i
  let lo' := DirectSum.lof F₂ _ (fun j => TensorSummand F₂ P' Q j.val) i
  let b := Top03Specs.HomologyCrossProduct.homologyCrossProduct F₂ P Q p q
  let b' := Top03Specs.HomologyCrossProduct.homologyCrossProduct F₂ P' Q p q
  let t := TensorProduct.congr (α p) (β q)
  have hd : d (p+q) (lo z) = lo' (t z) :=
    DirectSum.lmap_lof (fun j : P202Specs.AlexanderWhitney.Diagonal (p+q) =>
      (TensorProduct.congr (α j.val.1) (β j.val.2)).toLinearMap) i z
  have hnorm : e (p+q) (lo' (t z)) = b' (t z) :=
    LinearMap.congr_fun (he p q) (t z)
  have hnat : τ (p+q) (b z) = b' (t z) :=
    LinearMap.congr_fun (Top03.Products.homologyCrossProduct_natural F₂ a (𝟙 Q) p q) z
  change (τ (p+q)).symm (e (p+q) (d (p+q) (lo z))) = b z
  exact congrArg (τ (p+q)).symm ((congrArg (e (p+q)) hd).trans (hnorm.trans hnat.symm)) |>.trans
    ((τ (p+q)).symm_apply_apply (b z))

private theorem openProductHomology_zero (P Q : Top03Specs.RelativeHomologyKunneth.OpenPair.{u})
    (k : ℕ) (h : ∀ n : ℕ, n ≤ k → IsZero (HR F₂ P.val n)) :
    IsZero (HR F₂ (unionPair P.val Q.val) k) := by
  classical
  obtain ⟨e, _⟩ := exists_openProductHomologyEquiv P Q
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => ?_⟩
  suffices ∀ z : HR F₂ (unionPair P.val Q.val) k, z = 0 by rw [this x, this y]
  intro z
  obtain ⟨w, hw⟩ := (e k).surjective z
  have hw₀ : w = 0 := by
    apply DFinsupp.ext
    intro i
    have hn : i.val.1 ≤ k := by have := i.property; omega
    haveI : Subsingleton (HR F₂ P.val i.val.1) :=
      ModuleCat.subsingleton_of_isZero (h i.val.1 hn)
    change w i = _
    let hsub : Subsingleton (HR F₂ P.val i.val.1 ⊗[F₂] HR F₂ Q.val i.val.2) :=
      inferInstance
    exact hsub.elim _ _
  exact hw.symm.trans ((congrArg (e k) hw₀).trans (map_zero _))

private theorem fiberProductHomology_zero (P : Pair.{u}) (N : Set P.space)
    (ho : IsOpen N) (hc : P202.Cellular.StrongDeformationRetracts P.subspace N)
    (k : ℕ) (hz : ∀ n : ℕ, n ≤ k → IsZero (HR F₂ P n)) :
    IsZero (HR F₂ (fiberProduct B P) k) := by
  let P' : Pair.{u} := ⟨P.space, N⟩
  let Q : Pair.{u} := emptyPair (fiber B)
  let a : P ⟶ P' := ⟨𝟙 _, hc.1⟩
  have hP (n : ℕ) (hn : n ≤ k) : IsZero (HR F₂ P' n) := by
    haveI : IsIso ((relativeHomologyFunctor F₂ (n : ℤ)).map a) :=
      P202.Homology.CellLocalization.enlargement_isIso F₂ F₂ P N hc n
    exact (asIso ((relativeHomologyFunctor F₂ (n : ℤ)).map a)).isZero_iff.mp (hz n hn)
  have hPQ : IsZero (HR F₂ (fiberProduct B P') k) :=
    openProductHomology_zero ⟨P', ho⟩ ⟨Q, isOpen_empty⟩ k hP
  let g : fiberProduct B P ⟶ fiberProduct B P' := ⟨𝟙 _, (productCollar (B := B) N hc).1⟩
  haveI : IsIso ((relativeHomologyFunctor F₂ (k : ℤ)).map g) :=
    P202.Homology.CellLocalization.enlargement_isIso F₂ F₂ _ _ (productCollar (B := B) N hc) k
  exact (asIso ((relativeHomologyFunctor F₂ (k : ℤ)).map g)).isZero_iff.mpr hPQ

private theorem exists_reference_paths (B : BasedCW.{u}) [PathConnectedSpace B.toBasedSpace]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (hS : Convex ℝ S) (z : S) (a : C(S, B.toBasedSpace)) :
    ∃ s : ∀ x, Path B.point (a x), Continuous ↿s := by
  let d (w : S × unitInterval) : S :=
    ⟨AffineMap.lineMap z.val w.1.val (w.2 : ℝ), hS.lineMap_mem z.property w.1.property w.2.property⟩
  have cd : Continuous d := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply]
    fun_prop
  let r (x : S) : Path (a z) (a x) :=
    ⟨⟨fun t => a (d (x, t)), a.continuous.comp (cd.comp (continuous_const.prodMk continuous_id))⟩,
      by change a (d (x, 0)) = a z; congr 1; apply Subtype.ext; simp [d],
      by change a (d (x, 1)) = a x; congr 1; apply Subtype.ext; simp [d]⟩
  let s₀ := PathConnectedSpace.somePath B.point (a z)
  exact ⟨fun x => s₀.trans (r x), Path.trans_continuous_family (fun _ => s₀)
    (s₀.continuous.comp continuous_snd) r (a.continuous.comp cd)⟩

open P202.Homology.CellLocalization P202.Homology.DiskSumBridge in
/-- Disk coordinates for the path-space layer, before crossing with the
relative disk classes. The local map appends the chosen reference path
over each disk and then applies the actual characteristic map. -/
theorem pathLayerDiskProductComparison (B : BasedCW.{u}) [PathConnectedSpace B.toBasedSpace]
    (p : ℕ) :
    letI := JointGeometry.SpaceCofibers.cwStructure B
    let P := characteristicDiskSumPair B.toBasedSpace p
    let c := characteristicDiskSumMap B.toBasedSpace p
    ∃ (f : fiberProduct B P ⟶ layer (endpoint B) p)
      (s : ∀ x : P.space, Path B.point (c.map x).val),
      (∀ (x : (fiberProduct B P).space) (t : unitInterval),
        (f.map x).val.val t = (x.2.trans (s x.1)) t) ∧
      (∀ k : ℕ, IsIso ((relativeHomologyFunctor F₂ k).map f)) := by
  letI := JointGeometry.SpaceCofibers.cwStructure B
  let X := B.toBasedSpace
  let P := characteristicDiskSumPair X p
  let Q := P202Specs.CellularChains.skeletalPair X p
  let a : Q.space ⟶ B.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let c := characteristicDiskSumMap X p
  let A := c.map ≫ a
  have hpath (i : P202.Cellular.Cell X p) :
      ∃ s : ∀ z : P202.Cellular.Disk p, Path B.point (A ⟨i,z⟩), Continuous ↿s :=
    exists_reference_paths B (convex_closedBall (0 : EuclideanSpace ℝ (Fin p)) 1)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      ⟨fun z => A ⟨i,z⟩, A.hom.continuous.comp (continuous_sigmaMk (i := i))⟩
  choose s cs using hpath
  have hcs : Continuous ↿(fun x : P.space => s x.1 x.2) := by
    change Continuous (fun x : (Σ _ : P202.Cellular.Cell X p, P202.Cellular.Disk p) × unitInterval =>
      s x.1.1 x.1.2 x.2)
    have h : Continuous (fun x : Σ _ : P202.Cellular.Cell X p,
        P202.Cellular.Disk p × unitInterval => s x.1 x.2.1 x.2.2) :=
      continuous_sigma (fun i => cs i)
    exact h.comp
      (Homeomorph.sigmaProdDistrib (X := fun _ : P202.Cellular.Cell X p => P202.Cellular.Disk p)
        (Y := unitInterval)).continuous
  obtain ⟨f, _, hvalue, hf⟩ := productToPull_isIso P A (fun x => s x.1 x.2) hcs
  let g := pullPairMap c a
  let e := pullBaseLayerIso B p
  refine ⟨f ≫ g ≫ e.hom, fun x => s x.1 x.2, hvalue, fun k => ?_⟩
  let F := relativeHomologyFunctor F₂ (k : ℤ)
  have hg : IsIso (F.map g) := pulledCharacteristicDiskMap_isIso B p k
  have hi : IsIso (F.map e.hom) :=
    (inferInstance : IsIso (F.mapIso e).hom)
  exact ((F.map_comp f (g ≫ e.hom)).trans
    (congrArg (F.map f ≫ ·) (F.map_comp g e.hom))).symm ▸
      (IsIso.comp_isIso' (hf k) (IsIso.comp_isIso' hg hi))

open P202.Homology.CellLocalization P202.Homology.DiskSumBridge in
/-- The inclusion of a maximum-norm disk as a summand of the reference disk sum. -/
def characteristicSummand (B : BasedCW.{u}) (p : ℕ) (i : Cell B p) :
    letI := JointGeometry.SpaceCofibers.cwStructure B
    disk p ⟶ characteristicDiskSumPair B.toBasedSpace p := by
  letI := JointGeometry.SpaceCofibers.cwStructure B
  exact (referenceDiskIso p).inv ≫ referenceDiskSumInclusion (Cell B p) p i ≫
    (diskSumPairIso (Cell B p) p).hom

open P202.Homology.CellLocalization P202.Homology.DiskSumBridge in
theorem characteristicSummand_attach (B : BasedCW.{u}) (p : ℕ) (i : Cell B p) :
    letI := JointGeometry.SpaceCofibers.cwStructure B
    characteristicSummand B p i ≫ characteristicDiskSumMap B.toBasedSpace p ≫
      (baseLayerIso B p).hom = characteristic B p i := by
  letI := JointGeometry.SpaceCofibers.cwStructure B
  let J : Type u := P202.Cellular.Cell B.toBasedSpace p
  let d := (referenceDiskIso.{u} p).inv
  let c := characteristicDiskSumMap B.toBasedSpace p
  let e := (baseLayerIso B p).hom
  let inc := referenceDiskSumInclusion J p i
  let v := (diskSumPairIso J p).hom
  have h : inc ≫ v ≫ c = P202Specs.CellularChains.characteristicPairMap p i :=
    referenceDiskSum_characteristic (X := B.toBasedSpace) p i
  calc
    _ = d ≫ ((inc ≫ v ≫ c) ≫ e) := P202Specs.RelativeSingularChains.PairMap.ext _ _ rfl
    _ = d ≫ (P202Specs.CellularChains.characteristicPairMap p i ≫ e) :=
      congrArg (fun k => d ≫ (k ≫ e)) h
    _ = d ≫ ((referenceDiskIso p).hom ≫ characteristic B p i) :=
      congrArg (fun k => d ≫ k) (characteristic_comparison B p i)
    _ = _ := Iso.inv_hom_id_assoc (referenceDiskIso p) _

open P202.Homology.CellLocalization Top03.Products.Expected in
private theorem summandLift (B : BasedCW.{u}) (p : ℕ) (i : Cell B p) :
    letI := JointGeometry.SpaceCofibers.cwStructure B
    let P := characteristicDiskSumPair B.toBasedSpace p
    ∀ (f : fiberProduct B P ⟶ layer (endpoint B) p)
      (s : ∀ x : P.space, Path B.point ((characteristicDiskSumMap B.toBasedSpace p).map x).val),
      (∀ (x : (fiberProduct B P).space) (t : unitInterval),
        (f.map x).val.val t = (x.2.trans (s x.1)) t) →
      IsDiskLift B p i ((productPairMap (characteristicSummand B p i) (𝟙 (emptyPair (fiber B)))).unionMap ≫ f) := by
  letI := JointGeometry.SpaceCofibers.cwStructure B
  intro P f s hf
  let m := characteristicSummand B p i
  have he (x : (disk p).space) :
      ((characteristic B p i).map x).val =
        ((characteristicDiskSumMap B.toBasedSpace p).map (m.map x)).val :=
    congrArg (fun k : disk p ⟶ layer (𝟙 B.space) p => (k.map x).val)
      (characteristicSummand_attach B p i).symm
  refine ⟨fun x => (s (m.map x)).cast rfl (he x), ?_⟩
  intro x z t
  exact hf (m.map x, z) t

private def oneSummandEquiv {J : Type*} (M : J → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module F₂ (M i)] [DecidableEq J] (i : J)
    (h : ∀ j, j ≠ i → Subsingleton (M j)) :
    M i ≃ₗ[F₂] ⨁ j, M j :=
  LinearEquiv.ofBijective (DirectSum.lof F₂ J M i) ⟨by
    intro x y he
    simpa only [← DirectSum.single_eq_lof, DFinsupp.single_eq_same] using
      congrArg (fun z : ⨁ j, M j => z i) he, by
    intro x
    refine ⟨x i, DFinsupp.ext fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      exact DFinsupp.single_eq_same
    · exact (h j hj).elim _ _⟩

private def emptyPairHomologyEquiv (Y : TopCat.{u}) (q : ℕ) :
    H F₂ Y q ≃ₗ[F₂] HR F₂ (emptyPair Y) q := by
  let P := emptyPair Y
  haveI : IsEmpty P.sub := ⟨fun x => x.property⟩
  letI := P202.Homology.emptySubspace_projection_isIso F₂ F₂ P
  exact (asIso (Top03Specs.HomologyCrossProduct.absoluteToRelative F₂ P q)).toLinearEquiv

open P202.Homology.CellLocalization Top03.Products.Expected
  Top03Specs.RelativeHomologyKunneth
  Top03Specs.HomologyCrossProduct in
set_option maxHeartbeats 1000000 in
/-- The homology rows with the single-cell normalization prescribed by the
relative shuffle product. -/
theorem exists_homologyRowCoordinates (B : BasedCW.{u}) [PathConnectedSpace B.toBasedSpace]
    (p : ℕ) :
    ∃ (g : HR F₂ (disk p) p)
      (b : Module.Basis (Cell B p) F₂ (HR F₂ (layer (𝟙 B.space) p) p))
      (l : ∀ i : Cell B p, diskProduct B p ⟶ layer (endpoint B) p),
      g ≠ 0 ∧
      (∀ i, b i = (relativeHomologyFunctor F₂ p).map (characteristic B p i) g) ∧
      (∀ i, IsDiskLift B p i (l i)) ∧
      ∀ q : ℕ, ∃ e : (Cell B p →₀ H F₂ (fiber B) q) ≃ₗ[F₂]
          HR F₂ (layer (endpoint B) p) ((p+q : ℕ) : ℤ),
        ∀ i z, e (Finsupp.single i z) = cellProbe B p q g (l i) z := by
  classical
  letI := JointGeometry.SpaceCofibers.cwStructure B
  let X := B.toBasedSpace
  let P := characteristicDiskSumPair X p
  let Q := emptyPair (fiber B)
  let C := characteristicDiskSumMap X p
  let F := relativeHomologyFunctor F₂ (p : ℤ)
  obtain ⟨f, s, hval, hf⟩ := pathLayerDiskProductComparison B p
  obtain ⟨g, b, hg, hb⟩ := exists_base_layer_basis B p
  let m := characteristicSummand B p
  let l (i : Cell B p) := (productPairMap (m i) (𝟙 Q)).unionMap ≫ f
  refine ⟨g, b, l, hg, hb, fun i => summandLift B p i f s hval, ?_⟩
  haveI : IsIso (F.map C) := characteristicDiskSumMap_isIso X F₂ F₂ p p
  let a := (asIso (F.map C)).toLinearEquiv.trans (F.mapIso (baseLayerIso B p)).toLinearEquiv
  let bP := b.map a.symm
  have hbp (i : Cell B p) : bP i = F.map (m i) g := by
    apply a.injective
    have h := congrArg F.map (characteristicSummand_attach B p i)
    rw [F.map_comp, F.map_comp] at h
    exact (a.apply_symm_apply (b i)).trans ((hb i).trans
      (congrArg (fun u => u g) h).symm)
  intro q
  let k := p + q
  let i₀ : P202Specs.AlexanderWhitney.Diagonal k := ⟨(p,q), rfl⟩
  have hzero (i : P202Specs.AlexanderWhitney.Diagonal k) (hi : i ≠ i₀) :
      Subsingleton (TensorSummand F₂ P Q i.val) := by
    have hne : i.val.1 ≠ p := by
      intro he
      apply hi
      apply Subtype.ext
      exact Prod.ext he (by change i.val.2 = q; have hi := i.property; dsimp [k] at hi; omega)
    haveI : IsIso ((relativeHomologyFunctor F₂ (i.val.1 : ℤ)).map C) :=
      characteristicDiskSumMap_isIso X F₂ F₂ p i.val.1
    have hz : IsZero (HR F₂ P i.val.1) :=
      (asIso ((relativeHomologyFunctor F₂ (i.val.1 : ℤ)).map C)).isZero_iff.mpr
        (P202.Homology.cellularRelativeVanishing X F₂ F₂ p i.val.1 hne)
    haveI : Subsingleton (HR F₂ P i.val.1) := ModuleCat.subsingleton_of_isZero hz
    change Subsingleton (HR F₂ P i.val.1 ⊗[F₂] HR F₂ Q i.val.2)
    infer_instance
  obtain ⟨K, hK⟩ := exists_fiberProductHomologyEquiv (B := B) P (diskSumCollar X p)
    (diskSumCollar_open X p) (diskSumCollar_deformation X p)
  haveI : IsIso ((relativeHomologyFunctor F₂ (k : ℤ)).map f) := hf k
  let β := emptyPairHomologyEquiv (fiber B) q
  let t := (TensorProduct.finsuppScalarLeft F₂ (H F₂ (fiber B) q) (Cell B p)).symm.trans
    (TensorProduct.congr bP.repr.symm β)
  let A := oneSummandEquiv (fun i : P202Specs.AlexanderWhitney.Diagonal k =>
    TensorSummand F₂ P Q i.val) i₀ hzero
  let E := (asIso ((relativeHomologyFunctor F₂ (k : ℤ)).map f)).toLinearEquiv
  refine ⟨t.trans (A.trans ((K k).trans E)), fun i z => ?_⟩
  have ht : t (Finsupp.single i z) = F.map (m i) g ⊗ₜ[F₂] β z := by
    dsimp only [t, LinearEquiv.trans_apply]
    rw [TensorProduct.finsuppScalarLeft_symm_apply_single, TensorProduct.congr_tmul]
    exact congrArg (fun a => a ⊗ₜ[F₂] β z)
      ((congrArg bP.repr.symm (bP.repr_self i)).symm.trans
        ((bP.repr.symm_apply_apply _).trans (hbp i)))
  have hprod := hK p q (F.map (m i) g ⊗ₜ[F₂] β z)
  have hnat := LinearMap.congr_fun (Top03.Products.homologyCrossProduct_natural F₂ (m i) (𝟙 Q) p q)
    (g ⊗ₜ[F₂] β z)
  change ((relativeHomologyFunctor F₂ (k : ℤ)).map (productPairMap (m i) (𝟙 Q)).unionMap)
      (homologyCrossProduct F₂ (disk p) Q p q (g ⊗ₜ[F₂] β z)) =
    homologyCrossProduct F₂ P Q p q
      (F.map (m i) g ⊗ₜ[F₂] ((relativeHomologyFunctor F₂ (q : ℤ)).map (𝟙 Q)) (β z)) at hnat
  have hβ : (relativeHomologyFunctor F₂ (q : ℤ)).map (𝟙 Q) (β z) = β z := by
    rw [(relativeHomologyFunctor F₂ (q : ℤ)).map_id]
    rfl
  rw [hβ] at hnat
  change E (K k (A (t (Finsupp.single i z)))) = _
  rw [ht]
  refine (congrArg E hprod).trans ?_
  refine (congrArg E hnat.symm).trans ?_
  have hcomp := (relativeHomologyFunctor F₂ (k : ℤ)).map_comp
    (productPairMap (m i) (𝟙 Q)).unionMap f
  exact (congrArg (fun v => v (homologyCrossProduct F₂ (disk p) Q p q
    (g ⊗ₜ[F₂] β z))) hcomp).symm

/-- The cohomology coordinates evaluate against the cell probes, with a
full product over the cells and with no finiteness assumption on the fiber. -/
theorem exists_cohomologyRowCoordinates (B : BasedCW.{u}) [PathConnectedSpace B.toBasedSpace]
    (p : ℕ) :
    ∃ (g : HR F₂ (disk p) p)
      (b : Module.Basis (Cell B p) F₂ (HR F₂ (layer (𝟙 B.space) p) p))
      (l : ∀ i : Cell B p, diskProduct B p ⟶ layer (endpoint B) p)
      (e : ∀ q : ℕ, HCR F₂ (layer (endpoint B) p) ((p+q : ℕ) : ℤ) ≃ₗ[F₂]
        (Cell B p → HC F₂ (fiber B) q)),
      g ≠ 0 ∧
      (∀ i, b i = (relativeHomologyFunctor F₂ p).map (characteristic B p i) g) ∧
      (∀ i, IsDiskLift B p i (l i)) ∧
      ∀ q x i z, fiberEval B q (e q x i) z =
          layerEval (layer (endpoint B) p) ((p+q : ℕ) : ℤ) x (cellProbe B p q g (l i) z) := by
  classical
  obtain ⟨g, b, l, hg, hb, hl, he⟩ := exists_homologyRowCoordinates B p
  choose h hh using he
  let P := layer (endpoint B) p
  let E (q : ℕ) := LinearEquiv.ofBijective (layerEval P ((p+q : ℕ) : ℤ))
    (P202.UniversalCoefficients.evaluation_bijective F₂ (relativeChains F₂ P) _)
  let A (q : ℕ) := LinearEquiv.ofBijective (fiberEval B q)
    (P202.UniversalCoefficients.evaluation_bijective F₂ ((chains F₂).obj (fiber B)) q)
  let D (q : ℕ) : ((Cell B p →₀ H F₂ (fiber B) q) →ₗ[F₂] F₂) ≃ₗ[F₂]
      (Cell B p → H F₂ (fiber B) q →ₗ[F₂] F₂) := (Finsupp.lsum F₂).symm
  let e (q : ℕ) := (E q).trans
    ((LinearEquiv.arrowCongr (h q).symm (LinearEquiv.refl F₂ F₂)).trans
      ((D q).trans (LinearEquiv.piCongrRight fun _ => (A q).symm)))
  refine ⟨g, b, l, e, hg, hb, hl, fun q x i z => ?_⟩
  let y := (D q) (((h q).symm.arrowCongr (LinearEquiv.refl F₂ F₂)) ((E q) x)) i
  change (A q) ((A q).symm y) z = _
  refine (congrArg (fun m : H F₂ (fiber B) q →ₗ[F₂] F₂ => m z)
    ((A q).apply_symm_apply y)).trans ?_
  exact congrArg (fun v => layerEval P ((p+q : ℕ) : ℤ) x v) (hh q i z)

open P202.Homology.CellLocalization in
/-- The path-pair homology is zero below the dimension of its attaching cells. -/
theorem pathLayerHomology_zero (B : BasedCW.{u}) [PathConnectedSpace B.toBasedSpace]
    (p : ℕ) (k : ℤ) (hk : k < p) :
    IsZero (HR F₂ (layer (endpoint B) p) k) := by
  by_cases hneg : k < 0
  · exact (P202.RelativeSingularChains.ordinary_negative F₂ F₂ (layer (endpoint B) p) k hneg).2
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
  letI := JointGeometry.SpaceCofibers.cwStructure B
  let X := B.toBasedSpace
  let P := characteristicDiskSumPair X p
  let c := characteristicDiskSumMap X p
  have hP (n : ℕ) (hn : n ≤ j) : IsZero (HR F₂ P n) := by
    haveI := characteristicDiskSumMap_isIso X F₂ F₂ p n
    exact (asIso ((relativeHomologyFunctor F₂ (n : ℤ)).map c)).isZero_iff.mpr
      (P202.Homology.cellularRelativeVanishing X F₂ F₂ p n (by omega))
  have hprod := fiberProductHomology_zero (B := B) P (diskSumCollar X p)
    (diskSumCollar_open X p) (diskSumCollar_deformation X p) j hP
  obtain ⟨f, _, _, hf⟩ := pathLayerDiskProductComparison B p
  haveI := hf j
  exact (asIso ((relativeHomologyFunctor F₂ (j : ℤ)).map f)).isZero_iff.mp hprod

theorem pathLayerCohomology_zero (B : BasedCW.{u}) [PathConnectedSpace B.toBasedSpace]
    (p : ℕ) (k : ℤ) (hk : k < p) :
    IsZero (HCR F₂ (layer (endpoint B) p) k) := by
  let P := layer (endpoint B) p
  have hz : Subsingleton (HR F₂ P k) :=
    ModuleCat.subsingleton_of_isZero (pathLayerHomology_zero B p k hk)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => (P202.UniversalCoefficients.evaluation_bijective F₂ (relativeChains F₂ P) k).1 ?_⟩
  ext v
  have hv : v = 0 := hz.elim _ _
  rw [hv]
  exact ((layerEval P k x).map_zero).trans ((layerEval P k y).map_zero).symm

end Pullback

set_option maxHeartbeats 900000 in
/-- The canonical local product map is obtained by appending a fixed path to
the disk center, followed by the image of the straight radius. -/
theorem exists_diskLift (B : BasedCW.{u}) [PathConnectedSpace B.toBasedSpace]
    (p : ℕ) (i : Cell B p) :
    ∃ l : diskProduct B p ⟶ layer (endpoint B) p, IsDiskLift B p i l := by
  let D := (disk p).space
  let center : D := ULift.up ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let a (x : D) : B.toBasedSpace := ((characteristic B p i).map x).val
  have ca : Continuous a :=
    continuous_subtype_val.comp (characteristic B p i).map.hom.continuous
  let radius (x : D) (t : unitInterval) : D :=
    ULift.up ⟨(t : ℝ) • x.down.val, by
      have ht : (t : ℝ) ∈ Set.Icc 0 1 := t.property
      simpa [AffineMap.lineMap_apply] using
        (convex_closedBall (0 : Fin p → ℝ) 1).lineMap_mem
          (Metric.mem_closedBall_self zero_le_one) x.down.property ht⟩
  have cr : Continuous fun w : D × unitInterval => radius w.1 w.2 := by
    apply continuous_uliftUp.comp
    exact ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst))).subtype_mk _
  let radial (x : D) : Path (a center) (a x) :=
    ⟨⟨fun t => a (radius x t), ca.comp (cr.comp (continuous_const.prodMk continuous_id))⟩,
      by change a (radius x 0) = a center; congr 1; apply ULift.ext; apply Subtype.ext; simp [radius, center],
      by change a (radius x 1) = a x; congr 1; apply ULift.ext; apply Subtype.ext; simp [radius]⟩
  let s (x : D) : Path B.point (a x) :=
    (PathConnectedSpace.somePath B.point (a center)).trans (radial x)
  have cs : Continuous ↿s :=
    Path.trans_continuous_family _
      ((PathConnectedSpace.somePath B.point (a center)).continuous.comp continuous_snd)
      radial (ca.comp cr)
  let γ (w : (diskProduct B p).space) : Path B.point (a w.1) := w.2.trans (s w.1)
  have hLoop : Continuous (fun w : Path B.point B.point × unitInterval => w.1 w.2) :=
    Path.continuous_uncurry_iff.mpr continuous_id
  have hpLoop : Continuous (fun w : (diskProduct B p).space × unitInterval =>
      ((w.1.2 : Path B.point B.point), w.2)) :=
    continuous_fst.snd.prodMk continuous_snd
  have hpDisk : Continuous (fun w : (diskProduct B p).space × unitInterval =>
      ((w.1.1 : D), w.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  have cγ : Continuous ↿γ :=
    Path.trans_continuous_family (fun w : (diskProduct B p).space => w.2)
      (hLoop.comp hpLoop) (fun w => s w.1) (cs.comp hpDisk)
  let g (w : (diskProduct B p).space) : pathSpace B :=
    ⟨(γ w).toContinuousMap, (γ w).source⟩
  have cg : Continuous g :=
    (ContinuousMap.continuous_of_continuous_uncurry _ cγ).subtype_mk _
  have hg (w : (diskProduct B p).space) : g w ∈ stageSet (endpoint B) (p + 1) := by
    change (γ w) 1 ∈ skeletonBelow B (p + 1)
    rw [(γ w).target]
    exact ((characteristic B p i).map w.1).property
  let l : diskProduct B p ⟶ layer (endpoint B) p :=
    ⟨TopCat.ofHom ⟨fun w => ⟨g w, hg w⟩, cg.subtype_mk _⟩, fun w hw => by
      have hx : w.1 ∈ (disk p).subspace := by
        change w.1 ∈ (disk p).subspace ∨ w.2 ∈ (∅ : Set (fiber B)) at hw
        exact hw.resolve_right (Set.notMem_empty _)
      change (γ w) 1 ∈ skeletonBelow B p
      rw [(γ w).target]
      exact (characteristic B p i).mapsTo hx⟩
  exact ⟨l, s, fun _ _ _ => rfl⟩

/-- Each compact subset of the CW base lies in a finite-dimensional skeleton.
The weak topology excludes a set of points escaping every skeleton. -/
theorem compact_subset_skeleton (B : BasedCW.{u}) (K : Set B.toBasedSpace)
    (hK : IsCompact K) : ∃ p, K ⊆ skeletonBelow B p := by
  classical
  letI := B.hausdorff
  letI := B.cells
  have hex (x : B.toBasedSpace) : ∃ p : ℕ, x ∈ skeletonBelow B p := by
    have hx : x ∈ ⋃ p : ℕ, skeletonBelow B p := by
      change x ∈ ⋃ p : ℕ, (Topology.RelCWComplex.skeletonLT
        (Set.univ : Set B.toBasedSpace) p : Set B.toBasedSpace)
      rw [Topology.RelCWComplex.iUnion_skeletonLT_eq_complex]
      exact Set.mem_univ _
    exact Set.mem_iUnion.mp hx
  by_contra! h
  simp only [Set.not_subset] at h
  choose x hx hx' using h
  have hclosed (T : Set B.toBasedSpace) (hT : T ⊆ Set.range x) : IsClosed T := by
    apply Topology.CWComplex.closed' T (Set.subset_univ T)
    intro p j
    apply Set.Finite.isClosed
    apply ((Set.finite_lt_nat (p + 1)).image x).subset
    rintro y ⟨hy, hyj⟩
    obtain ⟨i, rfl⟩ := hT hy
    refine ⟨i, ?_, rfl⟩
    change i < p + 1
    by_contra! hi
    apply hx' i
    apply skeletonBelow_mono B hi
    change x i ∈ Topology.RelCWComplex.closedCell (C := (Set.univ : Set B.toBasedSpace)) p j at hyj
    have hj := Topology.RelCWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set B.toBasedSpace)) p j hyj
    simpa only [skeletonBelow, Nat.cast_add, Nat.cast_one] using hj
  have hfinite : (Set.range x).Finite :=
    (hK.of_isClosed_subset (hclosed _ (Set.Subset.refl _)) (by
        rintro y ⟨i, rfl⟩
        exact hx i)).finite
      (isDiscrete_iff_forall_mem_exists_isClosed.mpr fun T hT =>
        ⟨T, hclosed T hT, Set.inter_eq_left.mpr hT⟩)
  have bounded (T : Set B.toBasedSpace) (hT : T.Finite) :
      ∃ p, T ⊆ skeletonBelow B p := by
    induction T, hT using Set.Finite.induction_on with
    | empty => exact ⟨0, Set.empty_subset _⟩
    | @insert y T hy hT ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨q, hq⟩ := hex y
      exact ⟨max p q, Set.insert_subset_iff.mpr
        ⟨skeletonBelow_mono B (le_max_right p q) hq,
         hp.trans (skeletonBelow_mono B (le_max_left p q))⟩⟩
  obtain ⟨p, hp⟩ := bounded (Set.range x) hfinite
  exact hx' p (hp (Set.mem_range_self p))

/-- In particular each singular simplex of the total space factors through
some skeletal stage. This holds for any map to the same CW base. -/
theorem compact_map_factors {B : BasedCW.{u}} {X Y : TopCat.{u}} [CompactSpace Y]
    (f : X ⟶ B.space) (a : Y ⟶ X) :
    ∃ (p : ℕ) (a' : Y ⟶ stage f p), a' ≫ stageToTotal f p = a := by
  obtain ⟨p, hp⟩ := compact_subset_skeleton B (Set.range (f ∘ a))
    (isCompact_range (f.hom.continuous.comp a.hom.continuous))
  let a' : Y ⟶ stage f p :=
    TopCat.ofHom ⟨fun y => ⟨a y, hp (Set.mem_range_self y)⟩,
      a.hom.continuous.subtype_mk _⟩
  exact ⟨p, a', rfl⟩

section Chains

open P202Specs.SingularChains

variable {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space)

private theorem finiteChainSupport (k : ℕ) (c : Chains F₂ X k) :
    ∃ (p : ℕ) (b : Chains F₂ (stage f p) k),
      (chainMap F₂ F₂ (stageToTotal f p)).f k b = c := by
  classical
  let K : Set B.toBasedSpace :=
    ⋃ s : c.support, Set.range (f ∘ simplexEquiv X k s.val)
  have hK : IsCompact K := isCompact_iUnion fun s =>
    isCompact_range (f.hom.continuous.comp (simplexEquiv X k s.val).continuous)
  obtain ⟨p, hp⟩ := compact_subset_skeleton B K hK
  let P : Pair.{u} := ⟨X, stageSet f p⟩
  have hs (s : Simplex X k)
      (h : s ∉ Set.range ((TopCat.toSSet.map P.inclusion).app (op ⦋k⦌))) : c s = 0 := by
    by_contra hc
    apply h
    apply (P202.RelativeSingularChains.simplex_image P k s).mpr
    intro t
    exact hp (Set.mem_iUnion.mpr ⟨⟨s, Finsupp.mem_support_iff.mpr hc⟩, t, rfl⟩)
  obtain ⟨b, hb⟩ := (Finsupp.mem_range_mapDomain_iff _
    (P202.RelativeSingularChains.simplex_injective P k) c).mpr hs
  exact ⟨p, b, hb⟩

/-- Every finite singular chain in the total space lifts from one stage. -/
theorem ordinaryChainSupport (k : ℤ) (c : ((chains F₂).obj X).X k) :
    ∃ (p : ℕ) (b : ((chains F₂).obj (stage f p)).X k),
      ((chains F₂).map (stageToTotal f p)).f k b = c := by
  by_cases hk : k < 0
  · exact ⟨0, 0, (ModuleCat.subsingleton_of_isZero
      (P202.SingularChains.ordinary_negative_chains F₂ F₂ X k hk)).elim _ _⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    let cX := ordinaryNonnegativeIso F₂ F₂ X n
    obtain ⟨p, b, hb⟩ := finiteChainSupport f n (cX.hom c)
    change (complex F₂ F₂ (stage f p)).X n at b
    let cP := ordinaryNonnegativeIso F₂ F₂ (stage f p) n
    refine ⟨p, cP.inv b, ?_⟩
    apply (ModuleCat.mono_iff_injective cX.hom).mp inferInstance
    have h := P202.Homology.CellularComparison.ordinaryMap_degree F₂ F₂ (stageToTotal f p) n
    have he := congrArg (fun m => m (cP.inv b)) h
    change cX.hom (((chains F₂).map (stageToTotal f p)).f n (cP.inv b)) =
      (chainMap F₂ F₂ (stageToTotal f p)).f n (cP.hom (cP.inv b)) at he
    have hcancel : cP.hom (cP.inv b) = b :=
      congrArg (fun m => m b) cP.inv_hom_id
    exact he.trans ((congrArg (fun z => (chainMap F₂ F₂ (stageToTotal f p)).f n z) hcancel).trans hb)

private instance stageToTotal_degree_mono (p : ℕ) (k : ℤ) :
    Mono (((chains F₂).map (stageToTotal f p)).f k) := by
  let P : Pair.{u} := ⟨X, stageSet f p⟩
  obtain ⟨r, hr⟩ := P202.CohomologyPairs.ordinary_inclusion_split F₂ P k
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y hxy
  have he (z : ((chains F₂).obj (stage f p)).X k) :
      r ((((chains F₂).map (stageToTotal f p)).f k) z) = z :=
    congrArg (fun a => a z) hr
  exact (he x).symm.trans ((congrArg (fun w => r w) hxy).trans (he y))

open HomologicalComplex in
/-- Homology classes of the total space are represented at some stage. -/
theorem homologyClassSupport (k : ℤ) (x : H F₂ X k) :
    ∃ (p : ℕ) (y : H F₂ (stage f p) k),
      (homologyFunctor F₂ k).map (stageToTotal f p) y = x := by
  let C := (chains F₂).obj X
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ k)).mp inferInstance x
  obtain ⟨p, b, hb⟩ := ordinaryChainSupport f k (C.iCycles k z)
  let g := (chains F₂).map (stageToTotal f p)
  obtain ⟨w, _, hw⟩ := P202.Homology.CellularComparison.lift_cycle_of_chain
    ((chains F₂).obj (stage f p)) k g z b hb
  refine ⟨p, ((chains F₂).obj (stage f p)).homologyπ k w, ?_⟩
  have hn := congrArg (fun a => a w) (homologyπ_naturality g k)
  exact hn.trans ((congrArg (fun v => C.homologyπ k v) hw).trans hz)

open HomologicalComplex in
/-- When a stage class vanishes in the total space, a finite bounding chain
makes it vanish at a larger stage. -/
theorem homologyClassEventuallyZero (k : ℤ) (p : ℕ) (x : H F₂ (stage f p) k)
    (hx : (homologyFunctor F₂ k).map (stageToTotal f p) x = 0) :
    ∃ (q : ℕ) (hpq : p ≤ q), (homologyFunctor F₂ k).map (stageInclusion f hpq) x = 0 := by
  let C := (chains F₂).obj X
  let A := (chains F₂).obj (stage f p)
  let g := (chains F₂).map (stageToTotal f p)
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ k)).mp inferInstance x
  have hg := congrArg (fun a => a z) (homologyπ_naturality g k)
  have hz₀ : C.homologyπ k (cyclesMap g k z) = 0 :=
    hg.symm.trans ((congrArg (fun a => homologyMap g k a) hz).trans hx)
  let j := (ComplexShape.down ℤ).prev k
  obtain ⟨c, hc⟩ := P202.Homology.CellularComparison.boundary_of_class_zero C k _ hz₀
  obtain ⟨r, b, hb⟩ := ordinaryChainSupport f j c
  let q := max p r
  let s := (chains F₂).map (stageInclusion f (le_max_left p r))
  let t := (chains F₂).map (stageInclusion f (le_max_right p r))
  let i := (chains F₂).map (stageToTotal f q)
  let D := (chains F₂).obj (stage f q)
  have hgi : s ≫ i = g := by rw [← Functor.map_comp]; rfl
  have hti : t ≫ i = (chains F₂).map (stageToTotal f r) := by rw [← Functor.map_comp]; rfl
  let b' : D.X j := t.f j b
  have hib : i.f j b' = c :=
    (congrArg (fun a : _ ⟶ C => a.f j b) hti).trans hb
  have hbound : D.iCycles k (cyclesMap s k z) = D.d j k b' := by
    apply (ModuleCat.mono_iff_injective (i.f k)).mp (stageToTotal_degree_mono f q k)
    calc
      i.f k (D.iCycles k (cyclesMap s k z)) = i.f k (s.f k (A.iCycles k z)) :=
        congrArg (fun w => i.f k w) (congrArg (fun a => a z) (cyclesMap_i s k))
      _ = g.f k (A.iCycles k z) := congrArg (fun a => a.f k (A.iCycles k z)) hgi
      _ = C.iCycles k (cyclesMap g k z) := (congrArg (fun a => a z) (cyclesMap_i g k)).symm
      _ = C.d j k c := hc.symm
      _ = C.d j k (i.f j b') := congrArg (fun w => C.d j k w) hib.symm
      _ = i.f k (D.d j k b') := congrArg (fun a => a b') (i.comm j k)
  have hclass := P202.Homology.CellularComparison.class_of_boundary D k b' _ hbound
  refine ⟨q, le_max_left p r, ?_⟩
  exact (congrArg (fun a => homologyMap s k a) hz.symm).trans
    ((congrArg (fun a => a z) (homologyπ_naturality s k)).trans hclass)

/-- Stable stage homology computes total homology because both representative
cycles and witnesses for zero classes have finite support. -/
theorem total_homology_of_stable (k : ℤ) (p : ℕ)
    (hstable : ∀ (q : ℕ) (hpq : p ≤ q),
      IsIso ((homologyFunctor F₂ k).map (stageInclusion f hpq))) :
    IsIso ((homologyFunctor F₂ k).map (stageToTotal f p)) := by
  let F := homologyFunctor F₂ k
  have hcomp {a b : ℕ} (hab : a ≤ b) :
      F.map (stageInclusion f hab) ≫ F.map (stageToTotal f b) =
        F.map (stageToTotal f a) := by
    rw [← F.map_comp]
    rfl
  apply (isIso_iff_mono_and_epi _).mpr
  constructor
  · apply (ModuleCat.mono_iff_injective _).mpr
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨q, hpq, hq⟩ := homologyClassEventuallyZero f k p x hx
    let m := F.map (stageInclusion f hpq)
    haveI : IsIso m := hstable q hpq
    have hz : m x = m 0 := hq.trans (m.hom.map_zero).symm
    exact ((ModuleCat.mono_iff_injective m).mp inferInstance) hz
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro x
    obtain ⟨q, y, hy⟩ := homologyClassSupport f k x
    let r := max p q
    let m := F.map (stageInclusion f (show p ≤ r from le_max_left p q))
    let t := F.map (stageInclusion f (show q ≤ r from le_max_right p q))
    haveI : IsIso m := hstable r (le_max_left p q)
    obtain ⟨z, hz⟩ := ((ModuleCat.epi_iff_surjective m).mp inferInstance) (t y)
    refine ⟨z, ?_⟩
    exact (congrArg (fun a => a z) (hcomp (le_max_left p q))).symm.trans
      ((congrArg (fun v => F.map (stageToTotal f r) v) hz).trans
        ((congrArg (fun a => a y) (hcomp (le_max_right p q))).trans hy))

end Chains

/-- Field-valued singular cohomology converts an isomorphism on homology
into an isomorphism in the opposite direction, without finite type. -/
theorem cohomology_isIso_of_homology {Y Z : TopCat.{u}} (a : Y ⟶ Z) (k : ℤ)
    [IsIso ((homologyFunctor F₂ k).map a)] :
    IsIso ((cohomologyFunctor F₂ k).map a.op) := by
  let LY := (chains F₂).obj Y
  let LZ := (chains F₂).obj Z
  let evY := P202Specs.UniversalCoefficients.evaluation F₂ F₂ LY k
  let evZ := P202Specs.UniversalCoefficients.evaluation F₂ F₂ LZ k
  let hY := P202.UniversalCoefficients.evaluation_bijective F₂ LY k
  let hZ := P202.UniversalCoefficients.evaluation_bijective F₂ LZ k
  let e := (asIso ((homologyFunctor F₂ k).map a)).toLinearEquiv
  let pull := (cohomologyFunctor F₂ k).map a.op
  have hn (b : HC F₂ Z k) (z : H F₂ Y k) :
      evY (pull b) z = evZ b (e z) := by
    have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
      ((chains F₂).map a) LinearMap.id k b z
    rw [P202.UniversalCoefficientsCohomology.dualMap_id, LinearMap.id_apply] at h
    exact h
  apply (isIso_iff_mono_and_epi pull).mpr
  constructor
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro b c hbc
    apply hZ.1
    ext z
    obtain ⟨y, rfl⟩ := e.surjective z
    rw [← hn, ← hn, hbc]
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro b
    obtain ⟨c, hc⟩ := hZ.2 ((evY b).comp e.symm.toLinearMap)
    refine ⟨c, hY.1 ?_⟩
    apply LinearMap.ext
    intro y
    change evZ c = (evY b).comp e.symm.toLinearMap at hc
    exact (hn c y).trans ((congrArg (fun g => g (e y)) hc).trans
      (congrArg (evY b) (e.symm_apply_apply y)))

section Limits

variable {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space) (k : ℤ)

theorem restrict_comp {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) :
    restrict f k hqr ≫ restrict f k hpq = restrict f k (hpq.trans hqr) := by
  have h : stageInclusion f hpq ≫ stageInclusion f hqr =
      stageInclusion f (hpq.trans hqr) := rfl
  simp only [restrict, ← Functor.map_comp, ← op_comp, h]

theorem restrictTotal_comp {p q : ℕ} (h : p ≤ q) :
    restrictTotal f k q ≫ restrict f k h = restrictTotal f k p := by
  have he : stageInclusion f h ≫ stageToTotal f q = stageToTotal f p := rfl
  simp only [restrictTotal, restrict, ← Functor.map_comp, ← op_comp, he]

theorem compatible_restrict (x : Compatible f k) {p q : ℕ} (h : p ≤ q) :
    restrict f k h (x.val q) = x.val p := by
  induction q, h using Nat.le_induction with
  | base =>
    have hi : stageInclusion f (le_refl p) = 𝟙 (stage f p) := rfl
    rw [restrict, hi, op_id, (cohomologyFunctor F₂ k).map_id]
    rfl
  | succ q hpq ih =>
    rw [← restrict_comp f k hpq (Nat.le_succ q), ModuleCat.comp_apply, x.property q, ih]

private def layerLowerIso (p : ℕ) : stage f p ≅ (layer f p).sub := by
  let P := layer f p
  have hv : Continuous (fun v : P.sub => v.val.val) :=
    (continuous_subtype_val : Continuous (Subtype.val : stageSet f (p + 1) → X)).comp
      P.inclusion.hom.continuous
  exact
    { hom := TopCat.ofHom ⟨fun v => ⟨(stageInclusion f (Nat.le_succ p)) v, v.property⟩,
        (stageInclusion f (Nat.le_succ p)).hom.continuous.subtype_mk _⟩
      inv := TopCat.ofHom (X := P.sub) ⟨fun v => ⟨v.val.val, v.property⟩,
        hv.subtype_mk _⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }

/-- In degrees with vanishing relative groups on both sides, the homology
map for one skeletal step is an isomorphism. -/
theorem stage_homology_succ_isIso (p : ℕ)
    (h₀ : IsZero (HR F₂ (layer f p) k))
    (h₁ : IsZero (HR F₂ (layer f p) (k + 1))) :
    IsIso ((homologyFunctor F₂ k).map (stageInclusion f (Nat.le_succ p))) := by
  let P := layer f p
  let S := P202Specs.RelativeSingularChains.sequence (chains F₂) P
  have hS : S.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _
      (P202.RelativeSingularChains.sequence_shortExact (chains F₂) P)
  have hmono : Mono (HomologicalComplex.homologyMap S.f k) :=
    (hS.homology_exact₁ (k + 1) k (by simp)).mono_g (h₁.eq_zero_of_src _)
  have hepi : Epi (HomologicalComplex.homologyMap S.f k) :=
    (hS.homology_exact₂ k).epi_f (h₀.eq_zero_of_tgt _)
  haveI : IsIso ((homologyFunctor F₂ k).map P.inclusion) :=
    isIso_of_mono_of_epi (HomologicalComplex.homologyMap S.f k)
  let e := layerLowerIso f p
  have hcomp : IsIso ((homologyFunctor F₂ k).map (e.hom ≫ P.inclusion)) := by
    rw [(homologyFunctor F₂ k).map_comp]
    infer_instance
  exact hcomp

private theorem relative_homology_zero (P : Pair.{u}) (k : ℤ)
    (hz : IsZero (HCR F₂ P k)) : IsZero (HR F₂ P k) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => ?_⟩
  suffices ∀ z : HR F₂ P k, z = 0 by rw [this x, this y]
  intro z
  by_contra h
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero F₂ h
  obtain ⟨a, ha⟩ := (P202.UniversalCoefficients.evaluation_bijective F₂ (relativeChains F₂ P) k).2 l
  have ha₀ : (a : HCR F₂ P k) = 0 := (ModuleCat.subsingleton_of_isZero hz).elim _ _
  have hv := (congrArg (fun v : HCR F₂ P k => layerEval P k v) ha₀).trans
    ((layerEval P k).map_zero)
  exact hl (congrArg (fun m : HR F₂ P k →ₗ[F₂] F₂ => m z) (ha.symm.trans hv))

/-- Once restrictions from the total space are bijective on a tail, their
compatible families are exactly the restrictions of a unique total class. -/
theorem bijective_toCompatible_of_eventual (N : ℕ)
    (h : ∀ p : ℕ, N ≤ p → Function.Bijective (restrictTotal f k p)) :
    Function.Bijective (toCompatible f k) := by
  constructor
  · intro a b hab
    exact (h N le_rfl).1 (congrArg (fun x : Compatible f k => x.val N) hab)
  · intro x
    obtain ⟨a, ha⟩ := (h N le_rfl).2 (x.val N)
    refine ⟨a, Subtype.ext (funext fun p => ?_)⟩
    change restrictTotal f k p a = x.val p
    rcases le_total p N with hp | hp
    · rw [← restrictTotal_comp f k hp, ModuleCat.comp_apply, ha,
        compatible_restrict f k x hp]
    · have hres : Function.Injective (restrict f k hp) := by
        intro u v huv
        obtain ⟨b, rfl⟩ := (h p hp).2 u
        obtain ⟨c, rfl⟩ := (h p hp).2 v
        apply congrArg (restrictTotal f k p)
        apply (h N le_rfl).1
        simpa only [← ModuleCat.comp_apply, restrictTotal_comp] using huv
      apply hres
      rw [compatible_restrict f k x hp, ← ModuleCat.comp_apply, restrictTotal_comp, ha]

/-- The degree estimate for each layer suffices for the full comparison to
total cohomology and for stabilization of the inverse system. -/
theorem convergence_of_layer_vanishing
    (hv : ∀ (p : ℕ) (j : ℤ), j < p → IsZero (HCR F₂ (layer f p) j)) :
    Function.Bijective (toCompatible f k) ∧
      ∀ (p : ℕ), k + 1 < (p : ℤ) →
        IsIso (restrictTotal f k p) ∧
        ∀ (q : ℕ) (h : p ≤ q), IsIso (restrict f k h) := by
  have htail (p : ℕ) (hp : k + 1 < (p : ℤ)) (q : ℕ) (hpq : p ≤ q) :
      IsIso ((homologyFunctor F₂ k).map (stageInclusion f hpq)) := by
    induction q, hpq using Nat.le_induction with
    | base =>
      have he : stageInclusion f (le_refl p) = 𝟙 (stage f p) := rfl
      rw [he, (homologyFunctor F₂ k).map_id]
      infer_instance
    | succ q hpq ih =>
      have hkq : k + 1 < (q : ℤ) := lt_of_lt_of_le hp (by exact_mod_cast hpq)
      haveI := stage_homology_succ_isIso f k q
        (relative_homology_zero _ _ (hv q k (by omega)))
        (relative_homology_zero _ _ (hv q (k + 1) hkq))
      have hcomp : IsIso ((homologyFunctor F₂ k).map
          (stageInclusion f hpq ≫ stageInclusion f (Nat.le_succ q))) := by
        rw [(homologyFunctor F₂ k).map_comp]
        infer_instance
      exact hcomp
  have hcomp (p : ℕ) (hp : k + 1 < (p : ℤ)) : IsIso (restrictTotal f k p) := by
    haveI := total_homology_of_stable f k p (htail p hp)
    exact cohomology_isIso_of_homology (stageToTotal f p) k
  refine ⟨bijective_toCompatible_of_eventual f k (Int.toNat (k + 2)) ?_, ?_⟩
  · intro p hp
    have hN : (Int.toNat (k + 2) : ℤ) ≤ p := by exact_mod_cast hp
    exact (ConcreteCategory.isIso_iff_bijective _).mp (hcomp p (by omega))
  · intro p hp
    refine ⟨hcomp p hp, fun q h => ?_⟩
    haveI := htail p hp q h
    exact cohomology_isIso_of_homology (stageInclusion f h) k

end Limits

/-- The path-space skeletal filtration computes the actual total cohomology. -/
theorem convergenceCore : Expected.convergence.{u} := by
  intro n hn B hB k
  haveI : PathConnectedSpace B.toBasedSpace := hB.2.2.1 (by omega)
  exact convergence_of_layer_vanishing (endpoint B) k (pathLayerCohomology_zero B)

end JointGeometry.PathLayers
