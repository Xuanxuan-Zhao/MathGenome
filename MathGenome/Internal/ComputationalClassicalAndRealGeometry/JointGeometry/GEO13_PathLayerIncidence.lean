import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathLayerIncidence
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathLayerCoordinates
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.ChainLongExactSequence
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.EilenbergZilber
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.HomologyCrossProduct
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.PoincareDuality
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory HomologicalComplex
open scoped unitInterval TensorProduct
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open P202Specs.ChainLES
open P202Specs.RelativeSingularChains
  (PairMap projection relativeMap sequence sequenceMap)
open P202Specs.RelativeFundamentalClass.Triple
  (pairToTripleMap pairToTripleFirst subspaceInclusion)

universe u

namespace JointGeometry.PathLayers

variable {B : BasedCW.{u}} {X : TopCat.{u}}

/-- Remove the redundant upper skeletal subtype from the subspace of the
upper layer. -/
def upperLayerSubToLower (f : X ⟶ B.space) (p : ℕ) :
    (layer f (p + 1)).sub ⟶ (layer f p).space :=
  TopCat.ofHom (X := (layer f (p + 1)).sub) (Y := (layer f p).space)
    ⟨fun x => ⟨x.val.val, x.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

/-- The connecting map of the skeletal triple factors through the pair
boundary into the absolute homology of the intermediate skeleton. -/
theorem tripleConnecting_of_pair {P : Pair.{u}} (f : X ⟶ B.space) (p : ℕ)
    (a : P ⟶ layer f (p + 1))
    (hp : DegreewiseShortExact (tripleChains f p))
    (k j : ℤ) (hkj : (ComplexShape.down ℤ).Rel k j) :
    (relativeHomologyFunctor F₂ k).map a ≫ connecting hp k j hkj ≫
        (relativeHomologyFunctor F₂ j).map (tripleLowerMap f p) =
      connecting (P202.RelativeSingularChains.sequence_shortExact (chains F₂) P) k j hkj ≫
        (homologyFunctor F₂ j).map (a.restrict ≫ upperLayerSubToLower f p) ≫
        homologyMap (projection (chains F₂) (layer f p)) j := by
  let A : Set (stageSet f (p + 2)) := Subtype.val ⁻¹' stageSet f p
  let D : Set (stageSet f (p + 2)) := Subtype.val ⁻¹' stageSet f (p + 1)
  have hAD : A ⊆ D :=
    Set.preimage_mono (Set.preimage_mono (skeletonBelow_mono B (Nat.le_succ p)))
  let φ : sequence (chains F₂) P ⟶ tripleChains f p :=
    sequenceMap (chains F₂) a ≫ pairToTripleMap (chains F₂) hAD (Set.Subset.rfl : D ⊆ D)
  have h₃ : φ.τ₃ = relativeMap (chains F₂) a := by
    change relativeMap (chains F₂) a ≫
      relativeMap (chains F₂) (P202Specs.RelativeFundamentalClass.Triple.tripleProjection
        (Set.Subset.rfl : D ⊆ D)) = _
    have he : P202Specs.RelativeFundamentalClass.Triple.tripleProjection (Set.Subset.rfl : D ⊆ D) =
        𝟙 (layer f (p + 1)) := by
      apply PairMap.ext
      rfl
    rw [he]
    change _ ≫ (P202Specs.RelativeSingularChains.relativeFunctor (chains F₂)).map (𝟙 _) = _
    rw [(P202Specs.RelativeSingularChains.relativeFunctor (chains F₂)).map_id,
      Category.comp_id]
  have h₁ : φ.τ₁ ≫ relativeMap (chains F₂) (tripleLowerMap f p) =
      (chains F₂).map (a.restrict ≫ upperLayerSubToLower f p) ≫
        projection (chains F₂) (layer f p) := by
    change (chains F₂).map a.restrict ≫ pairToTripleFirst (chains F₂) A
      (Set.Subset.rfl : D ⊆ D) ≫ relativeMap (chains F₂) (tripleLowerMap f p) = _
    unfold pairToTripleFirst
    simp only [Category.assoc, P202Specs.RelativeSingularChains.projection_map]
    rw [← Category.assoc, ← (chains F₂).map_comp, ← Category.assoc, ← (chains F₂).map_comp]
    rfl
  have hn := (P202.ChainLES.naturality φ
    (P202.RelativeSingularChains.sequence_shortExact (chains F₂) P) hp).2.2 k j hkj
  change homologyMap (relativeMap (chains F₂) a) k ≫ connecting hp k j hkj ≫
      homologyMap (relativeMap (chains F₂) (tripleLowerMap f p)) j =
    connecting (P202.RelativeSingularChains.sequence_shortExact (chains F₂) P) k j hkj ≫
      homologyMap ((chains F₂).map (a.restrict ≫ upperLayerSubToLower f p)) j ≫
      homologyMap (projection (chains F₂) (layer f p)) j
  rw [← Category.assoc, ← h₃, ← hn, Category.assoc, ← homologyMap_comp, h₁,
    homologyMap_comp]

/-- The boundary computation on a path-layer probe can be performed in
the disk product and then mapped along the restriction to its boundary. -/
theorem pathLayerBoundary_cellProbe (B : BasedCW.{u}) (p q : ℕ)
    (hp : DegreewiseShortExact (tripleChains (endpoint B) p))
    (g : HR F₂ (disk (p + 1)) (p + 1 : ℕ))
    (l : diskProduct B (p + 1) ⟶ layer (endpoint B) (p + 1))
    (z : H F₂ (fiber B) q) :
    Expected.pathLayerBoundary (endpoint B) p q hp (cellProbe B (p + 1) q g l z) =
      let P := diskProduct B (p + 1)
      let w := Top03Specs.HomologyCrossProduct.homologyCrossProduct F₂ (disk (p + 1))
        (emptyPair (fiber B)) (p + 1) q
          (g ⊗ₜ[F₂] Top03Specs.HomologyCrossProduct.absoluteToRelative F₂
            (emptyPair (fiber B)) q z)
      let dw := connecting (P202.RelativeSingularChains.sequence_shortExact (chains F₂) P)
        (((p + 1) + q : ℕ) : ℤ) ((p + q : ℕ) : ℤ) (by simp [Nat.cast_add]; omega) w
      homologyMap (projection (chains F₂) (layer (endpoint B) p)) ((p + q : ℕ) : ℤ)
        ((homologyFunctor F₂ ((p + q : ℕ) : ℤ)).map
          (l.restrict ≫ upperLayerSubToLower (endpoint B) p) dw) := by
  dsimp only [Expected.pathLayerBoundary, cellProbe]
  have h := tripleConnecting_of_pair (endpoint B) p l hp
    (((p + 1) + q : ℕ) : ℤ) ((p + q : ℕ) : ℤ) (by simp [Nat.cast_add]; omega)
  exact congrArg (fun m : HR F₂ (diskProduct B (p + 1)) (((p + 1) + q : ℕ) : ℤ) ⟶
    HR F₂ (layer (endpoint B) p) ((p + q : ℕ) : ℤ) =>
      m (Top03Specs.HomologyCrossProduct.homologyCrossProduct F₂ (disk (p + 1))
        (emptyPair (fiber B)) (p + 1) q
          (g ⊗ₜ[F₂] Top03Specs.HomologyCrossProduct.absoluteToRelative F₂
            (emptyPair (fiber B)) q z))) h

/-- The reference paths in a normalized disk lift have continuous joint
evaluation. The section is recovered by evaluating the lift of a constant
loop at the second half of the path parameter. -/
theorem exists_continuous_diskLift_paths (B : BasedCW.{u}) (p : ℕ) (i : Cell B p)
    (l : diskProduct B p ⟶ layer (endpoint B) p) (hl : IsDiskLift B p i l) :
    ∃ s : ∀ x : (disk p).space, Path B.point ((characteristic B p i).map x).val,
      Continuous ↿s ∧
      ∀ (x : (disk p).space) (z : fiber B) (t : unitInterval),
        (l.map (x, z)).val.val t = (Path.trans z (s x)) t := by
  obtain ⟨s, hs⟩ := hl
  refine ⟨s, ?_, hs⟩
  let half (t : unitInterval) : unitInterval :=
    ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
  have ch : Continuous half := by
    apply Continuous.subtype_mk
    fun_prop
  let f (x : (disk p).space) : C(unitInterval, B.toBasedSpace) :=
    (l.map (x, Path.refl B.point)).val.val
  have cf : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).comp
      (l.map.hom.continuous.comp (continuous_id.prodMk continuous_const))
  have hc := (cf.comp (continuous_fst : Continuous (Prod.fst :
    (disk p).space × unitInterval → (disk p).space))).eval (ch.comp continuous_snd)
  refine hc.congr ?_
  rintro ⟨x, t⟩
  change f x (half t) = s x t
  change (l.map (x, Path.refl B.point)).val.val (half t) = _
  rw [hs]
  by_cases ht : (t : ℝ) = 0
  · have ht' : t = 0 := Subtype.ext ht
    subst t
    simp [half, Path.trans]
  · have hhalf : ¬ ((half t : unitInterval) : ℝ) ≤ 1 / 2 := by
      change ¬ ((t : ℝ) + 1) / 2 ≤ 1 / 2
      have := lt_of_le_of_ne t.property.1 (Ne.symm ht)
      linarith
    rw [Path.trans_apply, dite_eq_right hhalf]
    congr 1
    apply Subtype.ext
    change 2 * (((t : ℝ) + 1) / 2) - 1 = (t : ℝ)
    ring

/-- A path in the endpoint fiber obtained by appending a fixed reference
path to a based loop. -/
def appendReference (B : BasedCW.{u}) {x : B.toBasedSpace}
    (s : Path B.point x) :
    C(fiber B, {γ : pathSpace B // endpoint B γ = x}) := by
  let f (z : fiber B) := (show Path B.point B.point from z).trans s
  have hf : Continuous f := Continuous.path_trans
    (continuous_id : Continuous (id : Path B.point B.point → Path B.point B.point))
    continuous_const
  exact ⟨fun z => ⟨⟨(f z).toContinuousMap, (f z).source⟩, (f z).target⟩,
    (continuous_induced_dom.comp hf).subtype_mk _ |>.subtype_mk _⟩

/-- Simply connected transport gives a homotopy inside the endpoint fiber,
simultaneously for all input loops. -/
theorem appendReference_homotopic (B : BasedCW.{u}) [SimplyConnectedSpace B.toBasedSpace]
    {x : B.toBasedSpace} (s t : Path B.point x) :
    (appendReference B s).Homotopic (appendReference B t) := by
  obtain ⟨A⟩ := SimplyConnectedSpace.paths_homotopic s t
  let r (w : unitInterval × fiber B) := A.eval w.1
  have hr : Continuous r := Path.continuous_uncurry_iff.mp
    (A.continuous.comp (continuous_fst.fst.prodMk continuous_snd))
  let f (w : unitInterval × fiber B) := (show Path B.point B.point from w.2).trans (r w)
  have hf : Continuous f := Continuous.path_trans continuous_snd hr
  refine ⟨⟨⟨fun w => ⟨⟨(f w).toContinuousMap, (f w).source⟩, (f w).target⟩,
    (continuous_induced_dom.comp hf).subtype_mk _ |>.subtype_mk _⟩, ?_, ?_⟩⟩
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg Path.toContinuousMap (congrArg (Path.trans z) (A.eval_zero))
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg Path.toContinuousMap (congrArg (Path.trans z) (A.eval_one))

/-- The actual maximum-norm 1-disk has precisely the two expected
boundary points, before their images under an attaching map are identified. -/
theorem mem_diskOne_boundary (x : (disk 1 : Pair.{u}).space) :
    x ∈ (disk 1 : Pair.{u}).subspace ↔ x.down.val = -1 ∨ x.down.val = 1 := by
  change x.down.val ∈ Metric.sphere (0 : Fin 1 → ℝ) 1 ↔ _
  have hnorm : ‖x.down.val‖ = |x.down.val 0| := by
    simp [Pi.norm_def, Finset.univ_unique, Real.norm_eq_abs]
  rw [mem_sphere_zero_iff_norm, hnorm, abs_eq (zero_le_one' ℝ)]
  constructor
  · rintro (h | h)
    · exact Or.inr (funext fun i => by simpa [Subsingleton.elim i (0 : Fin 1)] using h)
    · exact Or.inl (funext fun i => by simpa [Subsingleton.elim i (0 : Fin 1)] using h)
  · rintro (h | h)
    · exact Or.inr (congrFun h 0)
    · exact Or.inl (congrFun h 0)

/-- A characteristic boundary point of a 1-cell lands on a vertex of the
chosen CW structure. There is no distinctness premise for the two images. -/
theorem characteristic_one_boundary_vertex (B : BasedCW.{u}) (i : Cell B 1)
    (x : (disk 1 : Pair.{u}).sub) :
    ∃ j : Cell B 0, ((characteristic B 1 i).map x.val).val =
      ((characteristic B 0 j).map
        (ULift.up ⟨0, Metric.mem_closedBall_self zero_le_one⟩)).val := by
  let _ := B.hausdorff
  let _ := B.cells
  let y := ((characteristic B 1 i).map x.val).val
  have hy : y ∈ skeletonBelow B 1 := (characteristic B 1 i).mapsTo x.property
  change y ∈ Topology.CWComplex.skeletonLT (Set.univ : Set B.toBasedSpace) 1 at hy
  obtain ⟨d, hd, j, hj⟩ := Topology.CWComplex.mem_skeletonLT_iff.mp hy
  have hd0 : d = 0 := by simpa using hd
  subst d
  rw [Topology.CWComplex.openCell_zero_eq_singleton, Set.mem_singleton_iff] at hj
  refine ⟨j, hj.trans ?_⟩
  congr 1
  exact Subsingleton.elim _ _

open P202Specs.SingularChains (Chains boundary chainMap ordinaryNonnegativeIso)
open P202Specs.AlexanderWhitney (productSpace productMap)
open P202Specs.ShuffleModel (shuffleComponent castChains)

/-- On the shuffle with an ordinary cycle, the boundary acts only on the
first chain, including when the fiber degree is zero. -/
theorem shuffle_boundary_of_cycle (X Y : TopCat.{u}) (p q : ℕ)
    (a : Chains F₂ X (p + 1)) (b : Chains F₂ Y q)
    (hb : ∀ (j : ℕ) (h : q = j + 1), boundary F₂ F₂ Y j (h ▸ b) = 0) :
    boundary F₂ F₂ (productSpace X Y) (p + q)
      (castChains F₂ (by omega : (p + 1) + q = (p + q) + 1)
        (shuffleComponent F₂ X Y (p + 1) q (a ⊗ₜ[F₂] b))) =
      shuffleComponent F₂ X Y p q (boundary F₂ F₂ X p a ⊗ₜ[F₂] b) := by
  cases q with
  | zero => exact P202.EilenbergZilber.boundary_shuffle_zero_right F₂ X Y p a b
  | succ q =>
    have h := P202.EilenbergZilber.boundary_shuffle_positive F₂ X Y p q a b
    rw [hb q rfl, TensorProduct.tmul_zero, map_zero, map_zero, smul_zero, add_zero] at h
    exact h

/-- The subspace of the product pair with an empty second boundary is
the product of the first boundary with the second whole space. -/
def productBoundaryIso (P : Pair.{u}) (Y : TopCat.{u}) :
    productSpace P.sub Y ≅ (Top03Specs.HomologyCrossProduct.unionPair P (emptyPair Y)).sub where
  hom := TopCat.ofHom
    ⟨fun x => ⟨(x.1.val, x.2), Or.inl x.1.property⟩,
      (continuous_fst.subtype_val.prodMk continuous_snd).subtype_mk _⟩
  inv := TopCat.ofHom
    ⟨fun x => (⟨x.val.1, x.property.resolve_right (Set.notMem_empty _)⟩, x.val.2),
      (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The shuffle boundary of a chain whose boundary lies in the first
subspace is the inclusion of the shuffle made in that subspace. -/
theorem shuffle_boundary_in_subspace (P : Pair.{u}) (Y : TopCat.{u}) (p q : ℕ)
    (a : Chains F₂ P.space (p + 1)) (b : Chains F₂ Y q) (c : Chains F₂ P.sub p)
    (hc : (chainMap F₂ F₂ P.inclusion).f p c = boundary F₂ F₂ P.space p a)
    (hb : ∀ (j : ℕ) (h : q = j + 1), boundary F₂ F₂ Y j (h ▸ b) = 0) :
    let Q := Top03Specs.HomologyCrossProduct.unionPair P (emptyPair Y)
    let d := (chainMap F₂ F₂ (productBoundaryIso P Y).hom).f (p + q)
      (shuffleComponent F₂ P.sub Y p q (c ⊗ₜ[F₂] b))
    boundary F₂ F₂ Q.space (p + q)
      (castChains F₂ (by omega : (p + 1) + q = (p + q) + 1)
        (shuffleComponent F₂ P.space Y (p + 1) q (a ⊗ₜ[F₂] b))) =
      (chainMap F₂ F₂ Q.inclusion).f (p + q) d := by
  let Q := Top03Specs.HomologyCrossProduct.unionPair P (emptyPair Y)
  change boundary F₂ F₂ (productSpace P.space Y) (p + q)
      (castChains F₂ (by omega : (p + 1) + q = (p + q) + 1)
        (shuffleComponent F₂ P.space Y (p + 1) q (a ⊗ₜ[F₂] b))) =
      (chainMap F₂ F₂ Q.inclusion).f (p + q)
        ((chainMap F₂ F₂ (productBoundaryIso P Y).hom).f (p + q)
          (shuffleComponent F₂ P.sub Y p q (c ⊗ₜ[F₂] b)))
  rw [shuffle_boundary_of_cycle P.space Y p q a b hb]
  have hcomp : (productBoundaryIso P Y).hom ≫ Q.inclusion =
      productMap P.inclusion (𝟙 Y) := rfl
  have hmap := congrArg (fun m => m.f (p + q))
    ((P202Specs.SingularChains.chainFunctor F₂ F₂).map_comp
      (productBoundaryIso P Y).hom Q.inclusion)
  change (chainMap F₂ F₂ ((productBoundaryIso P Y).hom ≫ Q.inclusion)).f (p + q) = _ at hmap
  rw [hcomp, HomologicalComplex.comp_f] at hmap
  have hn := LinearMap.congr_fun
    (P202.ShuffleModel.component_natural F₂ P.inclusion (𝟙 Y) p q) (c ⊗ₜ[F₂] b)
  simp only [LinearMap.comp_apply, P202.SingularChains.chainMap_id,
    HomologicalComplex.id_f, ModuleCat.hom_id] at hn
  change (chainMap F₂ F₂ (productMap P.inclusion (𝟙 Y))).f (p+q)
      (shuffleComponent F₂ P.sub Y p q (c ⊗ₜ[F₂] b)) =
      shuffleComponent F₂ P.space Y p q ((chainMap F₂ F₂ P.inclusion).f p c ⊗ₜ[F₂] b) at hn
  rw [← hc, ← hn, hmap]
  rfl

/-- Translate an ordinary singular chain boundary identity to the
positive connecting morphism of the integer-indexed pair sequence. -/
theorem pairConnecting_of_chain_boundary (P : Pair.{u}) (n : ℕ)
    (c : Chains F₂ P.space (n + 1)) (d : Chains F₂ P.sub n)
    (hd : (chainMap F₂ F₂ P.inclusion).f n d = boundary F₂ F₂ P.space n c) :
    let S := sequence (chains F₂) P
    let hS := P202.RelativeSingularChains.sequence_shortExact (chains F₂) P
    let c' := (ordinaryNonnegativeIso F₂ F₂ P.space (n + 1)).inv c
    let d' := (ordinaryNonnegativeIso F₂ F₂ P.sub n).inv d
    let i : ℤ := ((n + 1 : ℕ) : ℤ)
    let j : ℤ := (n : ℤ)
    ∃ (hc : S.X₃.d i j (S.g.f i c') = 0)
      (hd' : S.X₁.d j ((ComplexShape.down ℤ).next j) d' = 0),
      connecting hS i j (by simp [i, j])
        (cycleClass S.X₃ j (by simp [i, j]) (S.g.f i c') hc) =
      cycleClass S.X₁ ((ComplexShape.down ℤ).next j) rfl d' hd' := by
  dsimp only
  let S := sequence (chains F₂) P
  let hS := P202.RelativeSingularChains.sequence_shortExact (chains F₂) P
  let c' := (ordinaryNonnegativeIso F₂ F₂ P.space (n + 1)).inv c
  let d' := (ordinaryNonnegativeIso F₂ F₂ P.sub n).inv d
  let i : ℤ := ((n + 1 : ℕ) : ℤ)
  let j : ℤ := (n : ℤ)
  have hrel : (ComplexShape.down ℤ).Rel i j := by simp [i, j]
  have hdc : S.f.f j d' = S.X₂.d i j c' := by
    change ((chains F₂).map P.inclusion).f j d' =
      ((chains F₂).obj P.space).d i j c'
    rw [show ((chains F₂).map P.inclusion).f j d' =
        (ordinaryNonnegativeIso F₂ F₂ P.space n).inv
          ((chainMap F₂ F₂ P.inclusion).f n d) from
      P202.CapProducts.ordinary_chainMap_inv F₂ P.inclusion n d,
      show ((chains F₂).obj P.space).d i j c' =
        (ordinaryNonnegativeIso F₂ F₂ P.space n).inv (boundary F₂ F₂ P.space n c) from
      P202.CapProducts.ordinary_boundary_inv F₂ P.space n c,
      hd]
  have hshort := HomologicalComplex.shortExact_of_degreewise_shortExact S hS
  have hcycle := hshort.d_eq_zero_of_f_eq_d_apply i j c' d' hdc ((ComplexShape.down ℤ).next j)
  have hquot : S.X₃.d i j (S.g.f i c') = 0 := by
    have h := CategoryTheory.congr_fun (S.g.comm i j) c'
    change S.X₃.d i j (S.g.f i c') = S.g.f j (S.X₂.d i j c') at h
    rw [h, ← hdc]
    exact CategoryTheory.congr_fun (HomologicalComplex.congr_hom S.zero j) d'
  exact ⟨hquot, hcycle, P202.ChainLES.lift_formula S hS i j hrel
    (S.g.f i c') hquot c' rfl d' hdc hcycle⟩

open Top03Specs.HomologyCrossProduct
  (unionPair nonnegativeChains homologyIso homologyCrossProduct tensorEntry shuffleNonnegative)
open P202Specs.SingularChains (chainFunctor)
open P202Specs.ShuffleModel (shuffle)
open private shuffle_project from
  MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.HomologyCrossProduct

/-- The cross product of quotient cycles is represented by the quotient of
the ordinary shuffle of their chosen singular chain lifts. -/
theorem crossProduct_represented_by_shuffle (P Q : Pair.{u}) (p q : ℕ)
    (a : (nonnegativeChains F₂ P).cycles p) (b : (nonnegativeChains F₂ Q).cycles q)
    (c : Chains F₂ P.space p) (d : Chains F₂ Q.space q)
    (hc : (nonnegativeChains F₂ P).iCycles p a = (projection (chainFunctor F₂ F₂) P).f p c)
    (hd : (nonnegativeChains F₂ Q).iCycles q b = (projection (chainFunctor F₂ F₂) Q).f q d) :
    ∃ v : (nonnegativeChains F₂ (unionPair P Q)).cycles (p + q),
      (nonnegativeChains F₂ (unionPair P Q)).iCycles (p + q) v =
        (projection (chainFunctor F₂ F₂) (unionPair P Q)).f (p + q)
          (shuffleComponent F₂ P.space Q.space p q (c ⊗ₜ[F₂] d)) ∧
      homologyCrossProduct F₂ P Q p q
        ((homologyIso F₂ P p).inv ((nonnegativeChains F₂ P).homologyπ p a) ⊗ₜ[F₂]
          (homologyIso F₂ Q q).inv ((nonnegativeChains F₂ Q).homologyπ q b)) =
        (homologyIso F₂ (unionPair P Q) (p + q)).inv
          ((nonnegativeChains F₂ (unionPair P Q)).homologyπ (p + q) v) := by
  classical
  let e := (Top03.Products.relativeEZ F₂).1.some
  obtain ⟨v, hv, hprod⟩ := Top03.Products.homologyCrossProduct_represents F₂ e P Q p q a b
  refine ⟨v, ?_, hprod⟩
  rw [hv, hc, hd]
  let raw := tensorEntry F₂ (K := (chainFunctor F₂ F₂).obj P.space)
    (L := (chainFunctor F₂ F₂).obj Q.space) p q c d
  have hπ : (Top03Specs.TensorQuotient.tensorProjection F₂ P Q).f (p + q) raw =
      tensorEntry F₂ (K := nonnegativeChains F₂ P) (L := nonnegativeChains F₂ Q) p q
        ((projection (chainFunctor F₂ F₂) P).f p c)
        ((projection (chainFunctor F₂ F₂) Q).f q d) := by
    funext j
    let k : P202Specs.AlexanderWhitney.Diagonal (p + q) := ⟨(p, q), rfl⟩
    change TensorProduct.map ((projection (chainFunctor F₂ F₂) P).f j.val.1).hom
      ((projection (chainFunctor F₂ F₂) Q).f j.val.2).hom
      ((Pi.single k (c ⊗ₜ[F₂] d) : P202.ThomClass.TensorTotal F₂
        ((chainFunctor F₂ F₂).obj P.space) ((chainFunctor F₂ F₂).obj Q.space) (p + q)) j) =
      (Pi.single k _ : P202.ThomClass.TensorTotal F₂
        (nonnegativeChains F₂ P) (nonnegativeChains F₂ Q) (p + q)) j
    by_cases hj : j = k
    · subst j
      rw [Pi.single_eq_same, Pi.single_eq_same, TensorProduct.map_tmul]
    · simp [Pi.single_eq_of_ne hj]
  have hp := congrArg (fun m => m.f (p + q) raw)
    (shuffle_project F₂ Top03.Products.relativeEZ e P Q)
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hp
  rw [← hπ, hp]
  congr 1
  change shuffle F₂ P.space Q.space (p + q) raw = _
  exact P202.ShuffleBoundary.shuffle_single F₂ P.space Q.space (p + q)
    ⟨(p, q), rfl⟩ (c ⊗ₜ[F₂] d)

open P202Specs.SingularChains (degreeEmbedding)
open P202.Homology.CoefficientExtension
  (ordinaryRelativeExtensionIso ordinaryRelativeExtensionIso_projection ordinaryRelativeHomologyIso)

/-- A quotient cycle lifted from a nonnegative singular chain gives the
same class in the two canonical gradings. -/
theorem homologyIso_projection_cycleClass (P : Pair.{u}) (n : ℕ)
    (c : Chains F₂ P.space n) (a : (nonnegativeChains F₂ P).cycles n)
    (ha : (nonnegativeChains F₂ P).iCycles n a = (projection (chainFunctor F₂ F₂) P).f n c)
    {j : ℤ} (hj : (ComplexShape.down ℤ).next (n : ℤ) = j)
    (hz : (relativeChains F₂ P).d (n : ℤ) j
      ((projection (chains F₂) P).f (n : ℤ)
        ((ordinaryNonnegativeIso F₂ F₂ P.space n).inv c)) = 0) :
    (homologyIso F₂ P n).hom
      (cycleClass (relativeChains F₂ P) j hj
        ((projection (chains F₂) P).f (n : ℤ)
          ((ordinaryNonnegativeIso F₂ F₂ P.space n).inv c)) hz) =
      (nonnegativeChains F₂ P).homologyπ n a := by
  let K := nonnegativeChains F₂ P
  let h : (degreeEmbedding 0).f n = (n : ℤ) := by simp [degreeEmbedding]
  let e := ordinaryRelativeExtensionIso F₂ F₂ P
  let J := K.extendCyclesIso (degreeEmbedding 0) h
  let v := (relativeChains F₂ P).cyclesMk
    ((projection (chains F₂) P).f (n : ℤ) ((ordinaryNonnegativeIso F₂ F₂ P.space n).inv c))
    j hj hz
  have hmap : J.hom (cyclesMap e.hom (n : ℤ) v) = a := by
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
    have hcomp : (cyclesMap e.hom (n : ℤ) ≫ J.hom) ≫ K.iCycles n =
        (relativeChains F₂ P).iCycles (n : ℤ) ≫ e.hom.f (n : ℤ) ≫
          (K.extendXIso (degreeEmbedding 0) h).hom := by
      rw [Category.assoc, extendCyclesIso_hom_iCycles, cyclesMap_i_assoc]
    have hv := CategoryTheory.congr_fun hcomp v
    simp only [ModuleCat.comp_apply] at hv
    change K.iCycles n (J.hom (cyclesMap e.hom (n : ℤ) v)) = _ at hv
    rw [hv, ha]
    have hv' : (relativeChains F₂ P).iCycles (n : ℤ) v =
        (projection (chains F₂) P).f (n : ℤ) ((ordinaryNonnegativeIso F₂ F₂ P.space n).inv c) :=
      i_cyclesMk (relativeChains F₂ P) _ j hj hz
    rw [hv']
    have hp := HomologicalComplex.congr_hom
      (ordinaryRelativeExtensionIso_projection F₂ F₂ P) (n : ℤ)
    have he := CategoryTheory.congr_fun hp
      ((ordinaryNonnegativeIso F₂ F₂ P.space n).inv c)
    change e.hom.f (n : ℤ) ((projection (chains F₂) P).f (n : ℤ)
        ((ordinaryNonnegativeIso F₂ F₂ P.space n).inv c)) =
      (extendMap (projection (chainFunctor F₂ F₂) P) (degreeEmbedding 0)).f (n : ℤ)
        ((ordinaryNonnegativeIso F₂ F₂ P.space n).inv c) at he
    rw [he, extendMap_f _ _ h]
    change (K.extendXIso (degreeEmbedding 0) h).hom
      ((K.extendXIso (degreeEmbedding 0) h).inv
        ((projection (chainFunctor F₂ F₂) P).f n
          ((ordinaryNonnegativeIso F₂ F₂ P.space n).hom
            ((ordinaryNonnegativeIso F₂ F₂ P.space n).inv c)))) = _
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  have hcomp : (relativeChains F₂ P).homologyπ (n : ℤ) ≫ (homologyIso F₂ P n).hom =
      cyclesMap e.hom (n : ℤ) ≫ J.hom ≫ K.homologyπ n := by
    simp only [homologyIso, ordinaryRelativeHomologyIso, Iso.trans_hom, Functor.mapIso_hom,
      homologyFunctor_map, homologyπ_naturality_assoc, homologyπ_extendHomologyIso_hom]
    rfl
  have hv := CategoryTheory.congr_fun hcomp v
  simp only [ModuleCat.comp_apply] at hv
  exact hv.trans (congrArg (fun w => K.homologyπ n w) hmap)

/-- Identify the frozen cross product with the corresponding quotient
shuffle in the integer-graded complex used in the skeletal triples. -/
theorem crossProduct_projection_cycleClass (P Q : Pair.{u}) (p q : ℕ)
    (a : (nonnegativeChains F₂ P).cycles p) (b : (nonnegativeChains F₂ Q).cycles q)
    (c : Chains F₂ P.space p) (d : Chains F₂ Q.space q)
    (hc : (nonnegativeChains F₂ P).iCycles p a = (projection (chainFunctor F₂ F₂) P).f p c)
    (hd : (nonnegativeChains F₂ Q).iCycles q b = (projection (chainFunctor F₂ F₂) Q).f q d)
    {j : ℤ} (hj : (ComplexShape.down ℤ).next ((p + q : ℕ) : ℤ) = j)
    (hz : let T := unionPair P Q
      (relativeChains F₂ T).d ((p + q : ℕ) : ℤ) j
        ((projection (chains F₂) T).f ((p + q : ℕ) : ℤ)
          ((ordinaryNonnegativeIso F₂ F₂ T.space (p + q)).inv
            (shuffleComponent F₂ P.space Q.space p q (c ⊗ₜ[F₂] d)))) = 0) :
    let T := unionPair P Q
    homologyCrossProduct F₂ P Q p q
      ((homologyIso F₂ P p).inv ((nonnegativeChains F₂ P).homologyπ p a) ⊗ₜ[F₂]
        (homologyIso F₂ Q q).inv ((nonnegativeChains F₂ Q).homologyπ q b)) =
      cycleClass (relativeChains F₂ T) j hj
        ((projection (chains F₂) T).f ((p + q : ℕ) : ℤ)
          ((ordinaryNonnegativeIso F₂ F₂ T.space (p + q)).inv
            (shuffleComponent F₂ P.space Q.space p q (c ⊗ₜ[F₂] d)))) hz := by
  obtain ⟨v, hv, hprod⟩ := crossProduct_represented_by_shuffle P Q p q a b c d hc hd
  dsimp only
  rw [hprod]
  apply (ModuleCat.mono_iff_injective (homologyIso F₂ (unionPair P Q) (p + q)).hom).mp inferInstance
  rw [Iso.inv_hom_id_apply, homologyIso_projection_cycleClass _ _ _ _ hv hj hz]

/-- The pair connecting formula with a separately presented source
degree, so the cross product retains its bidegree indexing. -/
private theorem pairConnecting_of_chain_boundary_cast (P : Pair.{u}) (k n : ℕ)
    (hkn : k = n + 1) (c : Chains F₂ P.space k) (d : Chains F₂ P.sub n)
    (hd : (chainMap F₂ F₂ P.inclusion).f n d =
      boundary F₂ F₂ P.space n (castChains F₂ hkn c)) :
    let S := sequence (chains F₂) P
    let hS := P202.RelativeSingularChains.sequence_shortExact (chains F₂) P
    let c' := (ordinaryNonnegativeIso F₂ F₂ P.space k).inv c
    let d' := (ordinaryNonnegativeIso F₂ F₂ P.sub n).inv d
    ∃ (hc : S.X₃.d (k : ℤ) (n : ℤ) (S.g.f (k : ℤ) c') = 0)
      (hd' : S.X₁.d (n : ℤ) ((ComplexShape.down ℤ).next (n : ℤ)) d' = 0),
      connecting hS (k : ℤ) (n : ℤ) (by subst k; simp)
        (cycleClass S.X₃ (n : ℤ) (by subst k; simp) (S.g.f (k : ℤ) c') hc) =
      cycleClass S.X₁ ((ComplexShape.down ℤ).next (n : ℤ)) rfl d' hd' := by
  subst k
  exact pairConnecting_of_chain_boundary P n c d hd

/-- On cross products represented by a chain in the first factor and an
absolute cycle in the second factor, the positive boundary is represented
by shuffling the first boundary with that cycle. -/
theorem pairConnecting_crossProduct_of_chain_boundary (P : Pair.{u}) (Y : TopCat.{u})
    (p q : ℕ)
    (a : (nonnegativeChains F₂ P).cycles (p + 1))
    (b : (nonnegativeChains F₂ (emptyPair Y)).cycles q)
    (c : Chains F₂ P.space (p + 1)) (d : Chains F₂ Y q) (s : Chains F₂ P.sub p)
    (hc : (nonnegativeChains F₂ P).iCycles (p + 1) a =
      (projection (chainFunctor F₂ F₂) P).f (p + 1) c)
    (hd : (nonnegativeChains F₂ (emptyPair Y)).iCycles q b =
      (projection (chainFunctor F₂ F₂) (emptyPair Y)).f q d)
    (hs : (chainMap F₂ F₂ P.inclusion).f p s = boundary F₂ F₂ P.space p c)
    (hdcycle : ∀ (j : ℕ) (h : q = j + 1), boundary F₂ F₂ Y j (h ▸ d) = 0) :
    let T := unionPair P (emptyPair Y)
    let m := p + q
    let w := (ordinaryNonnegativeIso F₂ F₂ T.sub m).inv
      ((chainMap F₂ F₂ (productBoundaryIso P Y).hom).f m
        (shuffleComponent F₂ P.sub Y p q (s ⊗ₜ[F₂] d)))
    ∃ hw : ((chains F₂).obj T.sub).d (m : ℤ) ((ComplexShape.down ℤ).next (m : ℤ)) w = 0,
      connecting (P202.RelativeSingularChains.sequence_shortExact (chains F₂) T)
        (((p + 1) + q : ℕ) : ℤ) (m : ℤ) (by simp [m, Nat.cast_add]; omega)
        (homologyCrossProduct F₂ P (emptyPair Y) (p + 1) q
          ((homologyIso F₂ P (p + 1)).inv ((nonnegativeChains F₂ P).homologyπ (p + 1) a) ⊗ₜ[F₂]
            (homologyIso F₂ (emptyPair Y) q).inv
              ((nonnegativeChains F₂ (emptyPair Y)).homologyπ q b))) =
      cycleClass ((chains F₂).obj T.sub) _ rfl w hw := by
  let T := unionPair P (emptyPair Y)
  let C := shuffleComponent F₂ P.space Y (p + 1) q (c ⊗ₜ[F₂] d)
  let D := (chainMap F₂ F₂ (productBoundaryIso P Y).hom).f (p + q)
    (shuffleComponent F₂ P.sub Y p q (s ⊗ₜ[F₂] d))
  have hbd := (shuffle_boundary_in_subspace P Y p q c d s hs hdcycle).symm
  obtain ⟨hC, hD, H⟩ := pairConnecting_of_chain_boundary_cast T
    ((p + 1) + q) (p + q) (by omega) C D hbd
  refine ⟨hD, ?_⟩
  have hclass := crossProduct_projection_cycleClass P (emptyPair Y) (p + 1) q a b c d hc hd
    (j := ((p + q : ℕ) : ℤ)) (by simp [Nat.cast_add]; omega) hC
  dsimp only
  rw [hclass]
  exact H

open Top03Specs.HomologyCrossProduct
  (unionPair homologyCrossProduct absoluteToRelative)
open Top03.Products.Expected (productPairMap)
open P202Specs.RelativeFundamentalClass.CollarLocalization (subspacePairMap tripleSequenceMap)

/-- Endpoint projection preserves the skeletal pairs. -/
def layerEndpointMap (B : BasedCW.{u}) (p : ℕ) :
    layer (endpoint B) p ⟶ layer (𝟙 B.space) p :=
  subspacePairMap (endpoint B).hom (fun _ h => h) (fun _ h => h)

/-- Prepending a loop preserves the endpoint. -/
def prependLoop (B : BasedCW.{u}) :
    C(pathSpace B × fiber B, pathSpace B) := by
  let γ (x : pathSpace B × fiber B) : Path B.point (endpoint B x.1) :=
    ⟨x.1.val, x.1.property, rfl⟩
  have cγ : Continuous ↿γ :=
    (continuous_subtype_val.comp continuous_fst.fst).eval continuous_snd
  let z (x : pathSpace B × fiber B) : Path B.point B.point := x.2
  have cz : Continuous ↿z :=
    (Path.continuous_uncurry_iff.mpr
      (continuous_id : Continuous (id : Path B.point B.point → Path B.point B.point))).comp
      (continuous_fst.snd.prodMk continuous_snd)
  let a (x : pathSpace B × fiber B) := (z x).trans (γ x)
  have ca : Continuous ↿a := Path.trans_continuous_family z cz γ cγ
  exact ⟨fun x => ⟨(a x).toContinuousMap, (a x).source⟩,
    (ContinuousMap.continuous_of_continuous_uncurry _ ca).subtype_mk _⟩

@[simp] theorem endpoint_prependLoop (B : BasedCW.{u}) (x : pathSpace B) (z : fiber B) :
    endpoint B (prependLoop B (x, z)) = endpoint B x :=
  show ((show Path B.point B.point from z).trans
    (⟨x.val, x.property, rfl⟩ : Path B.point (endpoint B x))) 1 = endpoint B x from
    Path.target _

/-- The loop action is defined on each actual relative skeletal pair. -/
def layerLoopAction (B : BasedCW.{u}) (p : ℕ) :
    unionPair (layer (endpoint B) p) (emptyPair (fiber B)) ⟶ layer (endpoint B) p := by
  let f (x : (layer (endpoint B) p).space × fiber B) := prependLoop B (x.1.val, x.2)
  have hf (x : (layer (endpoint B) p).space × fiber B) :
      f x ∈ stageSet (endpoint B) (p + 1) := by
    change endpoint B (f x) ∈ skeletonBelow B (p + 1)
    rw [show endpoint B (f x) = endpoint B x.1.val from endpoint_prependLoop B _ _]
    exact x.1.property
  refine ⟨TopCat.ofHom ⟨fun x => ⟨f x, hf x⟩,
    ((prependLoop B).continuous.comp (continuous_fst.subtype_val.prodMk continuous_snd)).subtype_mk hf⟩,
    ?_⟩
  intro x hx
  change endpoint B (f x) ∈ skeletonBelow B p
  rw [show endpoint B (f x) = endpoint B x.1.val from endpoint_prependLoop B _ _]
  exact hx.resolve_right (Set.notMem_empty _)

/-- A normalized disk product is the loop action on a section of its
characteristic map. -/
theorem diskLift_factors_through_loopAction (B : BasedCW.{u}) (p : ℕ) (i : Cell B p)
    (l : diskProduct B p ⟶ layer (endpoint B) p) (hl : IsDiskLift B p i l) :
    ∃ sec : disk p ⟶ layer (endpoint B) p,
      sec ≫ layerEndpointMap B p = characteristic B p i ∧
      (productPairMap sec (𝟙 (emptyPair (fiber B)))).unionMap ≫ layerLoopAction B p = l := by
  obtain ⟨s, cs, hs⟩ := exists_continuous_diskLift_paths B p i l hl
  let g (x : (disk p).space) : pathSpace B :=
    ⟨(s x).toContinuousMap, (s x).source⟩
  have cg : Continuous g := (ContinuousMap.continuous_of_continuous_uncurry _ cs).subtype_mk _
  have hg (x : (disk p).space) : endpoint B (g x) = ((characteristic B p i).map x).val :=
    (s x).target
  have hu (x : (disk p).space) : g x ∈ stageSet (endpoint B) (p + 1) := by
    change endpoint B (g x) ∈ skeletonBelow B (p + 1)
    rw [hg]
    exact ((characteristic B p i).map x).property
  let sec : disk p ⟶ layer (endpoint B) p :=
    ⟨TopCat.ofHom ⟨fun x => ⟨g x, hu x⟩, cg.subtype_mk hu⟩, fun x hx => by
      change endpoint B (g x) ∈ skeletonBelow B p
      rw [hg]
      exact (characteristic B p i).mapsTo hx⟩
  refine ⟨sec, ?_, ?_⟩
  · apply PairMap.ext
    exact TopCat.ext (fun x => Subtype.ext (hg x))
  · apply PairMap.ext
    exact TopCat.ext (fun x => Subtype.ext (Subtype.ext (ContinuousMap.ext fun t => (hs x.1 x.2 t).symm)))

/-- Action on relative layer homology by a fixed class of based loops. -/
def loopActionHomology (B : BasedCW.{u}) (p q : ℕ) (z : H F₂ (fiber B) q) :
    HR F₂ (layer (endpoint B) p) p →ₗ[F₂]
      HR F₂ (layer (endpoint B) p) ((p + q : ℕ) : ℤ) :=
  ((relativeHomologyFunctor F₂ ((p + q : ℕ) : ℤ)).map (layerLoopAction B p)).hom.comp
    ((homologyCrossProduct F₂ (layer (endpoint B) p) (emptyPair (fiber B)) p q).comp
      ((TensorProduct.mk F₂ _ _).flip (absoluteToRelative F₂ (emptyPair (fiber B)) q z)))

theorem loopActionHomology_disk (B : BasedCW.{u}) (p q : ℕ)
    (sec : disk p ⟶ layer (endpoint B) p) (g : HR F₂ (disk p) p) (z : H F₂ (fiber B) q) :
    loopActionHomology B p q z ((relativeHomologyFunctor F₂ p).map sec g) =
      cellProbe B p q g
        ((productPairMap sec (𝟙 (emptyPair (fiber B)))).unionMap ≫ layerLoopAction B p) z := by
  let Q := emptyPair (fiber B)
  let F := relativeHomologyFunctor F₂ ((p + q : ℕ) : ℤ)
  let y := absoluteToRelative F₂ Q q z
  have h := LinearMap.congr_fun
    (Top03.Products.homologyCrossProduct_natural F₂ sec (𝟙 Q) p q) (g ⊗ₜ[F₂] y)
  change F.map (productPairMap sec (𝟙 Q)).unionMap
      (homologyCrossProduct F₂ (disk p) Q p q (g ⊗ₜ[F₂] y)) =
    homologyCrossProduct F₂ (layer (endpoint B) p) Q p q
      (((relativeHomologyFunctor F₂ p).map sec) g ⊗ₜ[F₂]
        ((relativeHomologyFunctor F₂ q).map (𝟙 Q)) y) at h
  rw [(relativeHomologyFunctor F₂ (q : ℤ)).map_id, ModuleCat.id_apply] at h
  change (F.map (layerLoopAction B p))
      (homologyCrossProduct F₂ (layer (endpoint B) p) Q p q
        (((relativeHomologyFunctor F₂ p).map sec) g ⊗ₜ[F₂] y)) = _
  rw [← h]
  simp only [cellProbe, Functor.map_comp, ModuleCat.comp_apply]
  rfl

/-- Projecting the positive layer boundary gives the positive base boundary. -/
theorem layerEndpointMap_boundary (B : BasedCW.{u}) (p : ℕ)
    (hb : DegreewiseShortExact (tripleChains (𝟙 B.space) p))
    (hp : DegreewiseShortExact (tripleChains (endpoint B) p)) :
    layerBoundary (endpoint B) p hp ≫
        (relativeHomologyFunctor F₂ p).map (layerEndpointMap B p) =
      (relativeHomologyFunctor F₂ (p + 1 : ℤ)).map (layerEndpointMap B (p + 1)) ≫
        layerBoundary (𝟙 B.space) p hb := by
  let f : C(stage (endpoint B) (p + 2), stage (𝟙 B.space) (p + 2)) :=
    (layerEndpointMap B (p + 1)).map.hom
  let A : Set (stage (endpoint B) (p + 2)) :=
    Subtype.val ⁻¹' stageSet (endpoint B) p
  let D : Set (stage (endpoint B) (p + 2)) :=
    Subtype.val ⁻¹' stageSet (endpoint B) (p + 1)
  let A' : Set (stage (𝟙 B.space) (p + 2)) :=
    Subtype.val ⁻¹' stageSet (𝟙 B.space) p
  let D' : Set (stage (𝟙 B.space) (p + 2)) :=
    Subtype.val ⁻¹' stageSet (𝟙 B.space) (p + 1)
  have h : A ⊆ D :=
    Set.preimage_mono (Set.preimage_mono (skeletonBelow_mono B (Nat.le_succ p)))
  have h' : A' ⊆ D' :=
    Set.preimage_mono (Set.preimage_mono (skeletonBelow_mono B (Nat.le_succ p)))
  have hfA : Set.MapsTo f A A' := fun _ h => h
  have hfD : Set.MapsTo f D D' := fun _ h => h
  let φ : tripleChains (endpoint B) p ⟶ tripleChains (𝟙 B.space) p :=
    tripleSequenceMap (chains F₂) f h h' hfA hfD
  have hmap :
      tripleLowerMap (endpoint B) p ≫ layerEndpointMap B p =
        subspacePairMap f hfA hfD ≫ tripleLowerMap (𝟙 B.space) p := by
    apply PairMap.ext
    rfl
  have hn := (P202.ChainLES.naturality φ hp hb).2.2 (p + 1 : ℤ) (p : ℤ) (by simp)
  let F := relativeHomologyFunctor F₂ (p : ℤ)
  change (connecting hp (p + 1 : ℤ) (p : ℤ) (by simp) ≫
      F.map (tripleLowerMap (endpoint B) p)) ≫ F.map (layerEndpointMap B p) = _
  rw [Category.assoc, ← F.map_comp, hmap, F.map_comp, ← Category.assoc]
  change (connecting hp (p + 1 : ℤ) (p : ℤ) (by simp) ≫
      homologyMap φ.τ₁ (p : ℤ)) ≫ _ = _
  rw [hn, Category.assoc]
  rfl

/-- A surjective diagonal map on freely generated rows is injective when
each diagonal entry acts on a one-dimensional vector space. -/
private theorem injective_of_surjective_on_basis {ι V W : Type*}
    [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
    (a : Module.Basis ι F₂ V) (b : Module.Basis ι F₂ W) (π : V →ₗ[F₂] W)
    (c : ι → F₂) (hc : ∀ i, π (a i) = c i • b i) (hs : Function.Surjective π) :
    Function.Injective π := by
  classical
  have hcoord (x : V) (i : ι) : b.repr (π x) i = a.repr x i * c i := by
    let L : V →ₗ[F₂] F₂ := (Finsupp.lapply i).comp (b.repr.toLinearMap.comp π)
    let R : V →ₗ[F₂] F₂ := c i • (Finsupp.lapply i).comp a.repr.toLinearMap
    have hLR : L = R := by
      apply a.ext
      intro j
      change b.repr (π (a j)) i = c i * a.repr (a j) i
      rw [hc, map_smul, b.repr_self, a.repr_self]
      by_cases hij : j = i
      · subst j
        simp
      · simp [Ne.symm hij]
    exact (LinearMap.congr_fun hLR x).trans (mul_comm _ _)
  have hne (i : ι) : c i ≠ 0 := by
    obtain ⟨x, hx⟩ := hs (b i)
    intro h
    have he := hcoord x i
    rw [hx, b.repr_self, Finsupp.single_eq_same, h, mul_zero] at he
    exact one_ne_zero he
  intro x y hxy
  apply a.repr.injective
  ext i
  exact mul_right_cancel₀ (hne i) ((hcoord x i).symm.trans
    ((congrArg (fun w => b.repr w i) hxy).trans (hcoord y i)))

/-- A reference section gives a lift of each base basis vector. -/
theorem layerEndpointMap_surjective (B : BasedCW.{u}) (p : ℕ)
    (g : HR F₂ (disk p) p)
    (b : Module.Basis (Cell B p) F₂ (HR F₂ (layer (𝟙 B.space) p) p))
    (sec : Cell B p → (disk p ⟶ layer (endpoint B) p))
    (hb : ∀ i, b i = (relativeHomologyFunctor F₂ p).map (characteristic B p i) g)
    (hsec : ∀ i, sec i ≫ layerEndpointMap B p = characteristic B p i) :
    Function.Surjective ((relativeHomologyFunctor F₂ p).map (layerEndpointMap B p)) := by
  classical
  let F := relativeHomologyFunctor F₂ (p : ℤ)
  have hi (i : Cell B p) : F.map (layerEndpointMap B p) (F.map (sec i) g) = b i := by
    rw [hb, ← hsec, F.map_comp]
    rfl
  intro y
  refine ⟨(b.repr y).sum (fun i c => c • F.map (sec i) g), ?_⟩
  change (F.map (layerEndpointMap B p)).hom _ = _
  simp only [Finsupp.sum, map_sum, map_smul]
  change Finset.sum (b.repr y).support (fun i => b.repr y i •
    F.map (layerEndpointMap B p) (F.map (sec i) g)) = y
  simp only [hi]
  exact b.linearCombination_repr y

/-- The projection of any probe in the lowest row is in the line of its
characteristic basis vector. -/
theorem project_cellProbe_zero (B : BasedCW.{u}) (p : ℕ) (i : Cell B p)
    (g : HR F₂ (disk p) p) (hg : g ≠ 0)
    (l : diskProduct B p ⟶ layer (endpoint B) p) (hl : IsDiskLift B p i l)
    (z : H F₂ (fiber B) 0) :
    ∃ c : F₂,
      (relativeHomologyFunctor F₂ p).map (layerEndpointMap B p) (cellProbe B p 0 g l z) =
        c • (relativeHomologyFunctor F₂ p).map (characteristic B p i) g := by
  let r : diskProduct B p ⟶ disk p :=
    ⟨TopCat.ofHom ⟨Prod.fst, continuous_fst⟩, fun _ h => h.resolve_right (Set.notMem_empty _)⟩
  obtain ⟨s, hs⟩ := hl
  have hcomp : l ≫ layerEndpointMap B p = r ≫ characteristic B p i := by
    apply PairMap.ext
    exact TopCat.ext fun x => Subtype.ext ((hs x.1 x.2 1).trans (Path.target _))
  let F := relativeHomologyFunctor F₂ (p : ℤ)
  let w := homologyCrossProduct F₂ (disk p) (emptyPair (fiber B)) p 0
    (g ⊗ₜ[F₂] absoluteToRelative F₂ (emptyPair (fiber B)) 0 z)
  obtain ⟨d⟩ := (disk_homology.{u} p p).1 rfl
  have hd : d g ≠ 0 := fun he => hg (d.injective (he.trans d.map_zero.symm))
  let c := d (F.map r w) / d g
  have hc : F.map r w = c • g := by
    apply d.injective
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hd]
  refine ⟨c, ?_⟩
  change F.map (layerEndpointMap B p) (F.map l w) = _
  rw [← ModuleCat.comp_apply, ← F.map_comp, hcomp, F.map_comp, ModuleCat.comp_apply, hc]
  exact (F.map (characteristic B p i)).hom.map_smul _ _

/-- For connected loop fiber, the endpoint projection in the lowest
nonvanishing layer degree is injective. -/
theorem layerEndpointMap_injective (B : BasedCW.{u}) (p : ℕ)
    (g : HR F₂ (disk p) p) (hg : g ≠ 0)
    (b : Module.Basis (Cell B p) F₂ (HR F₂ (layer (𝟙 B.space) p) p))
    (l : Cell B p → (diskProduct B p ⟶ layer (endpoint B) p))
    (e : (Cell B p →₀ H F₂ (fiber B) 0) ≃ₗ[F₂] HR F₂ (layer (endpoint B) p) p)
    (d : H F₂ (fiber B) 0 ≃ₗ[F₂] F₂)
    (hb : ∀ i, b i = (relativeHomologyFunctor F₂ p).map (characteristic B p i) g)
    (hl : ∀ i, IsDiskLift B p i (l i))
    (he : ∀ i z, e (Finsupp.single i z) = cellProbe B p 0 g (l i) z) :
    Function.Injective ((relativeHomologyFunctor F₂ p).map (layerEndpointMap B p)) := by
  classical
  let F := relativeHomologyFunctor F₂ (p : ℤ)
  let π := (F.map (layerEndpointMap B p)).hom
  let a := Module.Basis.ofRepr (e.symm.trans (Finsupp.mapRange.linearEquiv d))
  have ha (i : Cell B p) : a i = cellProbe B p 0 g (l i) (d.symm 1) := by
    change e ((Finsupp.mapRange.linearEquiv d).symm (Finsupp.single i 1)) = _
    simpa using he i (d.symm 1)
  have hdiag (i : Cell B p) : ∃ c : F₂, π (a i) = c • b i := by
    rw [ha, hb]
    exact project_cellProbe_zero B p i g hg (l i) (hl i) (d.symm 1)
  choose c hc using hdiag
  choose sec hsec using fun i => diskLift_factors_through_loopAction B p i (l i) (hl i)
  exact injective_of_surjective_on_basis a b π c hc
    (layerEndpointMap_surjective B p g b sec hb (fun i => (hsec i).1))

open P202Specs.SingularChains (complex)
open P202Specs.EilenbergZilber (ordinaryHomologyIso)
open Top03Specs.HomologyCrossProduct (absoluteCrossProduct)
open private cyclesMap_i_apply from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.EilenbergZilber
open private absoluteClass_surjective project_absoluteClass from
  MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.HomologyCrossProduct

private abbrev ordinaryClass (X : TopCat.{u}) (n : ℕ) (a : (complex F₂ F₂ X).cycles n) :
    H F₂ X n :=
  (ordinaryHomologyIso F₂ X n).inv ((complex F₂ F₂ X).homologyπ n a)

/-- Convert a nonnegative cycle representative to the integer-graded
ordinary cycle class. -/
private theorem ordinaryClass_cycleClass (X : TopCat.{u}) (n : ℕ)
    (a : (complex F₂ F₂ X).cycles n) (c : Chains F₂ X n)
    (ha : (complex F₂ F₂ X).iCycles n a = c)
    (hc : ((chains F₂).obj X).d (n : ℤ) ((ComplexShape.down ℤ).next (n : ℤ))
      ((ordinaryNonnegativeIso F₂ F₂ X n).inv c) = 0) :
    ordinaryClass X n a = cycleClass ((chains F₂).obj X) _ rfl
      ((ordinaryNonnegativeIso F₂ F₂ X n).inv c) hc := by
  let K := complex F₂ F₂ X
  let C := (chains F₂).obj X
  let E := P202Specs.SingularChains.degreeEmbedding 0
  let v := C.cyclesMk ((ordinaryNonnegativeIso F₂ F₂ X n).inv c) _ rfl hc
  let J := K.extendCyclesIso E (j := n) (j' := (n : ℤ)) (by simp [E, degreeEmbedding])
  have hv : J.hom v = a := by
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
    have h := CategoryTheory.congr_fun (K.extendCyclesIso_hom_iCycles E (j := n) (j' := (n : ℤ)) (by simp [E, degreeEmbedding])) v
    change K.iCycles n (J.hom v) = (ordinaryNonnegativeIso F₂ F₂ X n).hom (C.iCycles (n : ℤ) v) at h
    rw [h, show C.iCycles (n : ℤ) v = (ordinaryNonnegativeIso F₂ F₂ X n).inv c from
      C.i_cyclesMk _ _ rfl hc, Iso.inv_hom_id_apply, ha]
  apply (ModuleCat.mono_iff_injective (ordinaryHomologyIso F₂ X n).hom).mp inferInstance
  rw [show ordinaryClass X n a = (ordinaryHomologyIso F₂ X n).inv (K.homologyπ n a) from rfl,
    Iso.inv_hom_id_apply]
  have h := CategoryTheory.congr_fun (K.homologyπ_extendHomologyIso_hom E (j := n) (j' := (n : ℤ)) (by simp [E, degreeEmbedding])) v
  change (ordinaryHomologyIso F₂ X n).hom (C.homologyπ (n : ℤ) v) =
      K.homologyπ n (J.hom v) at h
  exact (h.trans (congrArg (fun x => K.homologyπ n x) hv)).symm

private theorem pairConnecting_product_on_representatives (P : Pair.{u}) (Y : TopCat.{u})
    (p q : ℕ)
    (a : (nonnegativeChains F₂ P).cycles (p + 1))
    (b : (complex F₂ F₂ Y).cycles q)
    (c : Chains F₂ P.space (p + 1)) (s : Chains F₂ P.sub p)
    (hc : (nonnegativeChains F₂ P).iCycles (p + 1) a =
      (projection (chainFunctor F₂ F₂) P).f (p + 1) c)
    (hs : (chainMap F₂ F₂ P.inclusion).f p s = boundary F₂ F₂ P.space p c) :
    let T := unionPair P (emptyPair Y)
    let x := (homologyIso F₂ P (p + 1)).inv ((nonnegativeChains F₂ P).homologyπ (p + 1) a)
    let y := ordinaryClass Y q b
    let dx := connecting (P202.RelativeSingularChains.sequence_shortExact (chains F₂) P)
      ((p + 1 : ℕ) : ℤ) (p : ℤ) (by simp) x
    connecting (P202.RelativeSingularChains.sequence_shortExact (chains F₂) T)
      (((p + 1) + q : ℕ) : ℤ) ((p + q : ℕ) : ℤ) (by simp [Nat.cast_add]; omega)
      (homologyCrossProduct F₂ P (emptyPair Y) (p + 1) q
        (x ⊗ₜ[F₂] absoluteToRelative F₂ (emptyPair Y) q y)) =
      (homologyFunctor F₂ ((p + q : ℕ) : ℤ)).map (productBoundaryIso P Y).hom
        (absoluteCrossProduct F₂ P.sub Y p q (dx ⊗ₜ[F₂] y)) := by
  dsimp only
  let d := (complex F₂ F₂ Y).iCycles q b
  have hd (j : ℕ) (h : q = j + 1) : boundary F₂ F₂ Y j (h ▸ d) = 0 := by
    subst q
    exact CategoryTheory.congr_fun ((complex F₂ F₂ Y).iCycles_d (j + 1) j) b
  obtain ⟨hC, hS, hbd⟩ := pairConnecting_of_chain_boundary P p c s hs
  dsimp only at hC hS hbd
  have hclass := homologyIso_projection_cycleClass P (p + 1) c a hc
    (j := (p : ℤ)) (by simp) hC
  have hclass' : (homologyIso F₂ P (p + 1)).inv ((nonnegativeChains F₂ P).homologyπ (p + 1) a) =
      cycleClass (relativeChains F₂ P) (p : ℤ) (by simp)
        ((projection (chains F₂) P).f ((p + 1 : ℕ) : ℤ)
          ((ordinaryNonnegativeIso F₂ F₂ P.space (p + 1)).inv c)) hC := by
    rw [← hclass, Iso.hom_inv_id_apply]
  have hdx := (congrArg (fun x : HR F₂ P (p + 1 : ℕ) =>
    connecting (P202.RelativeSingularChains.sequence_shortExact (chains F₂) P)
      ((p + 1 : ℕ) : ℤ) (p : ℤ) (by simp) x) hclass').trans hbd
  let C := (chains F₂).obj P.sub
  change _ = cycleClass C ((ComplexShape.down ℤ).next (p : ℤ)) rfl
    ((ordinaryNonnegativeIso F₂ F₂ P.sub p).inv s) hS at hdx
  rw [hdx]
  let v := C.cyclesMk ((ordinaryNonnegativeIso F₂ F₂ P.sub p).inv s) _ rfl hS
  let e := (complex F₂ F₂ P.sub).extendCyclesIso
    (P202Specs.SingularChains.degreeEmbedding 0) (j := p) (j' := (p : ℤ)) (by simp [degreeEmbedding])
  let a' := e.hom v
  have ha' : (complex F₂ F₂ P.sub).iCycles p a' = s := by
    have h := CategoryTheory.congr_fun ((complex F₂ F₂ P.sub).extendCyclesIso_hom_iCycles
      (P202Specs.SingularChains.degreeEmbedding 0) (j := p) (j' := (p : ℤ)) (by simp [degreeEmbedding])) v
    change (complex F₂ F₂ P.sub).iCycles p a' =
      (ordinaryNonnegativeIso F₂ F₂ P.sub p).hom (C.iCycles (p : ℤ) v) at h
    rw [h, show C.iCycles (p : ℤ) v = _ from C.i_cyclesMk _ _ rfl hS, Iso.inv_hom_id_apply]
  rw [← ordinaryClass_cycleClass P.sub p a' s ha' hS]
  let b' := cyclesMap (projection (chainFunctor F₂ F₂) (emptyPair Y)) q b
  have hb' : (nonnegativeChains F₂ (emptyPair Y)).iCycles q b' =
      (projection (chainFunctor F₂ F₂) (emptyPair Y)).f q d := cyclesMap_i_apply ..
  have hz := project_absoluteClass F₂ (emptyPair Y) q b
  change absoluteToRelative F₂ (emptyPair Y) q (ordinaryClass Y q b) =
    (homologyIso F₂ (emptyPair Y) q).inv ((nonnegativeChains F₂ (emptyPair Y)).homologyπ q b') at hz
  rw [hz]
  obtain ⟨hw, H⟩ := pairConnecting_crossProduct_of_chain_boundary P Y p q a b' c d s hc hb' hs hd
  rw [H]
  obtain ⟨w, hw', hp⟩ :=
    (P202.EilenbergZilber.externalProductData F₂).represents P.sub Y p q a' b
  have hprod : absoluteCrossProduct F₂ P.sub Y p q
      (ordinaryClass P.sub p a' ⊗ₜ[F₂] ordinaryClass Y q b) =
        ordinaryClass (productSpace P.sub Y) (p + q) w := by
    unfold absoluteCrossProduct
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul]
    change (ordinaryHomologyIso F₂ (productSpace P.sub Y) (p + q)).inv
      ((P202.EilenbergZilber.externalProductData F₂).map P.sub Y p q
        ((ordinaryHomologyIso F₂ P.sub p).hom (ordinaryClass P.sub p a') ⊗ₜ[F₂]
         (ordinaryHomologyIso F₂ Y q).hom (ordinaryClass Y q b))) = _
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply, hp]
  rw [hprod]
  let f := (productBoundaryIso P Y).hom
  let w' := cyclesMap (chainMap F₂ F₂ f) (p + q) w
  have hi : (complex F₂ F₂ (unionPair P (emptyPair Y)).sub).iCycles (p + q) w' =
      (chainMap F₂ F₂ f).f (p + q) (shuffleComponent F₂ P.sub Y p q (s ⊗ₜ[F₂] d)) := by
    rw [cyclesMap_i_apply, hw', ha']
  have hnat := CategoryTheory.congr_fun (P202.EilenbergZilber.ordinaryHomologyIso_natural F₂ f (p + q))
    (ordinaryClass (productSpace P.sub Y) (p + q) w)
  apply (ModuleCat.mono_iff_injective (ordinaryHomologyIso F₂ _ (p + q)).hom).mp inferInstance
  rw [← ordinaryClass_cycleClass _ _ w' _ hi hw]
  change _ = (ordinaryHomologyIso F₂ _ (p + q)).hom
      ((P202Specs.SingularChains.homologyFunctor F₂ F₂ ((p + q : ℕ) : ℤ)).map f (ordinaryClass _ _ w))
  simp only [ModuleCat.comp_apply] at hnat
  refine Eq.trans ?_ hnat.symm
  change (ordinaryHomologyIso F₂ _ (p + q)).hom
      ((ordinaryHomologyIso F₂ _ (p + q)).inv (_)) =
    homologyMap (chainMap F₂ F₂ f) (p + q)
      ((ordinaryHomologyIso F₂ _ (p + q)).hom ((ordinaryHomologyIso F₂ _ (p + q)).inv (_)))
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  exact (CategoryTheory.congr_fun (homologyπ_naturality (chainMap F₂ F₂ f) (p + q)) w).symm

/-- The boundary of a relative product with a fixed ordinary class is
the ordinary product of the first boundary and that same class. -/
theorem pairConnecting_crossProduct (P : Pair.{u}) (Y : TopCat.{u}) (p q : ℕ)
    (x : HR F₂ P (p + 1 : ℕ)) (y : H F₂ Y q) :
    let T := unionPair P (emptyPair Y)
    let dx := connecting (P202.RelativeSingularChains.sequence_shortExact (chains F₂) P)
      ((p + 1 : ℕ) : ℤ) (p : ℤ) (by simp) x
    connecting (P202.RelativeSingularChains.sequence_shortExact (chains F₂) T)
      (((p + 1) + q : ℕ) : ℤ) ((p + q : ℕ) : ℤ) (by simp [Nat.cast_add]; omega)
      (homologyCrossProduct F₂ P (emptyPair Y) (p + 1) q
        (x ⊗ₜ[F₂] absoluteToRelative F₂ (emptyPair Y) q y)) =
      (homologyFunctor F₂ ((p + q : ℕ) : ℤ)).map (productBoundaryIso P Y).hom
        (absoluteCrossProduct F₂ P.sub Y p q (dx ⊗ₜ[F₂] y)) := by
  let K := nonnegativeChains F₂ P
  let S := sequence (chainFunctor F₂ F₂) P
  have hS := P202.RelativeSingularChains.sequence_shortExact (chainFunctor F₂ F₂) P
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (p + 1))).mp
    inferInstance ((homologyIso F₂ P (p + 1)).hom x)
  have hx : (homologyIso F₂ P (p + 1)).inv (K.homologyπ (p + 1) a) = x := by
    rw [ha, Iso.hom_inv_id_apply]
  obtain ⟨b, rfl⟩ := absoluteClass_surjective F₂ Y q y
  have : Epi (S.g.f (p + 1)) :=
    (hS (p + 1)).epi_g
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective (S.g.f (p + 1))).mp
    inferInstance (K.iCycles (p + 1) a)
  have hg : S.g.f p (S.X₂.d (p + 1) p c) = 0 := by
    rw [← ModuleCat.comp_apply, ← S.g.comm, ModuleCat.comp_apply, hc]
    exact CategoryTheory.congr_fun (K.iCycles_d (p + 1) p) a
  have ht := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (hS p).exact (S.X₂.d (p + 1) p c)
  obtain ⟨s, hs⟩ := ht.mp hg
  rw [← hx]
  exact pairConnecting_product_on_representatives P Y p q a b c s hc.symm hs

private theorem project_homology_after_map {P Q : Pair.{u}} (f : P ⟶ Q) (k : ℕ)
    (x : H F₂ P.space k) :
    (relativeHomologyFunctor F₂ k).map f (absoluteToRelative F₂ P k x) =
      absoluteToRelative F₂ Q k ((homologyFunctor F₂ k).map f.map x) := by
  change (homologyMap (relativeMap (chains F₂) f) (k : ℤ))
    (homologyMap (projection (chains F₂) P) (k : ℤ) x) =
      (homologyMap (projection (chains F₂) Q) (k : ℤ))
        (homologyMap ((chains F₂).map f.map) (k : ℤ) x)
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← homologyMap_comp, ← homologyMap_comp,
    P202Specs.RelativeSingularChains.projection_map]

/-- Prepending loops commutes with the positive connecting map of the
actual skeletal triples. -/
theorem loopActionHomology_boundary (B : BasedCW.{u}) (p q : ℕ)
    (hp : DegreewiseShortExact (tripleChains (endpoint B) p))
    (x : HR F₂ (layer (endpoint B) (p + 1)) (p + 1 : ℕ))
    (z : H F₂ (fiber B) q) :
    Expected.pathLayerBoundary (endpoint B) p q hp (loopActionHomology B (p + 1) q z x) =
      loopActionHomology B p q z (layerBoundary (endpoint B) p hp x) := by
  let P := layer (endpoint B) (p + 1)
  let Q := emptyPair (fiber B)
  let T := unionPair P Q
  let R := layer (endpoint B) p
  let k := p + q
  let Φ := homologyFunctor F₂ (k : ℤ)
  let F := relativeHomologyFunctor F₂ (k : ℤ)
  let A := homologyCrossProduct F₂ P Q (p + 1) q
    (x ⊗ₜ[F₂] absoluteToRelative F₂ Q q z)
  let dx := connecting (P202.RelativeSingularChains.sequence_shortExact (chains F₂) P)
    ((p + 1 : ℕ) : ℤ) (p : ℤ) (by simp) x
  let v : emptyPair P.sub ⟶ R :=
    ⟨upperLayerSubToLower (endpoint B) p, fun _ h => h.elim⟩
  let u : unionPair (emptyPair P.sub) Q ⟶ R :=
    (productPairMap v (𝟙 Q)).unionMap ≫ layerLoopAction B p
  have hu : (productBoundaryIso P (fiber B)).hom ≫ (layerLoopAction B (p + 1)).restrict ≫
      upperLayerSubToLower (endpoint B) p = u.map := by
    apply TopCat.ext
    intro a
    rfl
  have h := CategoryTheory.congr_fun (tripleConnecting_of_pair (endpoint B) p
    (layerLoopAction B (p + 1)) hp
    (((p + 1) + q : ℕ) : ℤ) (k : ℤ) (by dsimp [k]; simp; omega)) A
  simp only [ModuleCat.comp_apply] at h
  change Expected.pathLayerBoundary (endpoint B) p q hp (loopActionHomology B (p + 1) q z x) =
    _ at h
  let D := connecting (P202.RelativeSingularChains.sequence_shortExact (chains F₂) T)
    (((p + 1) + q : ℕ) : ℤ) (k : ℤ) (by simp [k, Nat.cast_add]; omega)
  let w := absoluteCrossProduct F₂ P.sub (fiber B) p q (dx ⊗ₜ[F₂] z)
  have hcross : D A = Φ.map (productBoundaryIso P (fiber B)).hom w :=
    pairConnecting_crossProduct P (fiber B) p q x z
  have hh := h.trans (congrArg (fun t : H F₂ T.sub k =>
    absoluteToRelative F₂ R k
      (Φ.map ((layerLoopAction B (p + 1)).restrict ≫ upperLayerSubToLower (endpoint B) p) t)) hcross)
  refine hh.trans ?_
  change absoluteToRelative F₂ R k
      (Φ.map ((layerLoopAction B (p + 1)).restrict ≫ upperLayerSubToLower (endpoint B) p)
        (Φ.map (productBoundaryIso P (fiber B)).hom w)) = _
  rw [← ModuleCat.comp_apply, ← Φ.map_comp, hu]
  refine (project_homology_after_map u k w).symm.trans ?_
  have hproj := LinearMap.congr_fun
    (Top03.Products.homologyCrossProduct_absolute F₂ (emptyPair P.sub) Q p q)
    (dx ⊗ₜ[F₂] z)
  change absoluteToRelative F₂ (unionPair (emptyPair P.sub) Q) k w =
      homologyCrossProduct F₂ (emptyPair P.sub) Q p q
        (absoluteToRelative F₂ (emptyPair P.sub) p dx ⊗ₜ[F₂] absoluteToRelative F₂ Q q z) at hproj
  rw [hproj]
  have hnat := LinearMap.congr_fun
    (Top03.Products.homologyCrossProduct_natural F₂ v (𝟙 Q) p q)
    (absoluteToRelative F₂ (emptyPair P.sub) p dx ⊗ₜ[F₂] absoluteToRelative F₂ Q q z)
  change F.map (productPairMap v (𝟙 Q)).unionMap
      (homologyCrossProduct F₂ (emptyPair P.sub) Q p q
        (absoluteToRelative F₂ (emptyPair P.sub) p dx ⊗ₜ[F₂] absoluteToRelative F₂ Q q z)) =
    homologyCrossProduct F₂ R Q p q
      (((relativeHomologyFunctor F₂ p).map v) (absoluteToRelative F₂ (emptyPair P.sub) p dx)
        ⊗ₜ[F₂] ((relativeHomologyFunctor F₂ q).map (𝟙 Q)) (absoluteToRelative F₂ Q q z)) at hnat
  rw [(relativeHomologyFunctor F₂ (q : ℤ)).map_id, ModuleCat.id_apply,
    project_homology_after_map] at hnat
  have hbase := CategoryTheory.congr_fun (tripleConnecting_of_pair (endpoint B) p (𝟙 P)
    hp ((p + 1 : ℕ) : ℤ) (p : ℤ) (by simp)) x
  simp only [ModuleCat.comp_apply] at hbase
  rw [(relativeHomologyFunctor F₂ ((p + 1 : ℕ) : ℤ)).map_id, ModuleCat.id_apply] at hbase
  have hm : (𝟙 P : P ⟶ P).restrict ≫ upperLayerSubToLower (endpoint B) p = v.map := rfl
  rw [hm] at hbase
  change layerBoundary (endpoint B) p hp x =
    absoluteToRelative F₂ R p ((homologyFunctor F₂ p).map v.map dx) at hbase
  change F.map u _ = _
  rw [show u = (productPairMap v (𝟙 Q)).unionMap ≫ layerLoopAction B p from rfl,
    F.map_comp, ModuleCat.comp_apply, hnat, ← hbase]
  rfl

/-- Simple connectivity makes the actual compact-open based loop space
path connected. -/
theorem fiber_pathConnected (B : BasedCW.{u}) [SimplyConnectedSpace B.toBasedSpace] :
    PathConnectedSpace (fiber B) := by
  refine ⟨⟨show fiber B from Path.refl B.point⟩, ?_⟩
  intro x y
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic
    (show Path B.point B.point from x) (show Path B.point B.point from y)
  have hcont : Continuous H.eval := Path.continuous_uncurry_iff.mp H.continuous
  exact ⟨⟨⟨H.eval, hcont⟩, H.eval_zero, H.eval_one⟩⟩

/-- With the prescribed pairing, the cohomology coordinates determine
the dual homology coordinates even for infinitely many cells. -/
private theorem homologyRow_of_pairedCohomology (B : BasedCW.{u}) (p q : ℕ)
    (g : HR F₂ (disk p) p)
    (l : Cell B p → (diskProduct B p ⟶ layer (endpoint B) p))
    (e : HCR F₂ (layer (endpoint B) p) ((p + q : ℕ) : ℤ) ≃ₗ[F₂]
      (Cell B p → HC F₂ (fiber B) q))
    (he : ∀ x i z, fiberEval B q (e x i) z =
      layerEval (layer (endpoint B) p) ((p + q : ℕ) : ℤ) x (cellProbe B p q g (l i) z)) :
    ∃ d : (Cell B p →₀ H F₂ (fiber B) q) ≃ₗ[F₂]
      HR F₂ (layer (endpoint B) p) ((p + q : ℕ) : ℤ),
      ∀ i z, d (Finsupp.single i z) = cellProbe B p q g (l i) z := by
  classical
  let k := (p + q : ℕ)
  let P := layer (endpoint B) p
  let L := LinearEquiv.ofBijective (layerEval P k)
    (P202.UniversalCoefficients.evaluation_bijective F₂ (relativeChains F₂ P) k)
  let E := LinearEquiv.ofBijective (fiberEval B q)
    (P202.UniversalCoefficients.evaluation_bijective F₂ ((chains F₂).obj (fiber B)) q)
  let u (i : Cell B p) : H F₂ (fiber B) q →ₗ[F₂] HR F₂ P k := by
    let F := relativeHomologyFunctor F₂ (k : ℤ)
    let Q := emptyPair (fiber B)
    exact (F.map (l i)).hom.comp ((homologyCrossProduct F₂ (disk p) Q p q).comp
      (((TensorProduct.mk F₂ _ _) g).comp (absoluteToRelative F₂ Q q).hom))
  let m := Finsupp.lsum F₂ u
  have hm (i : Cell B p) (z : H F₂ (fiber B) q) :
      m (Finsupp.single i z) = cellProbe B p q g (l i) z := by
    rw [Finsupp.lsum_single]
    rfl
  let e' := e.trans ((LinearEquiv.piCongrRight fun _ => E).trans
    (Finsupp.lsum F₂ : (Cell B p → H F₂ (fiber B) q →ₗ[F₂] F₂) ≃ₗ[F₂] _))
  have hd (x : HCR F₂ P k) : m.dualMap (L x) = e' x := by
    apply Finsupp.lhom_ext
    intro i z
    change L x (m (Finsupp.single i z)) = (Finsupp.lsum F₂ fun j => E (e x j)) (Finsupp.single i z)
    rw [hm, Finsupp.lsum_single]
    exact (he x i z).symm
  have hbij : Function.Bijective m.dualMap := by
    have h : (m.dualMap : Module.Dual F₂ (HR F₂ P k) → _) = e' ∘ L.symm := by
      funext y
      rw [Function.comp_apply, ← hd, L.apply_symm_apply]
    rw [h]
    exact e'.bijective.comp L.symm.bijective
  exact ⟨LinearEquiv.ofBijective m (LinearMap.dualMap_bijective_iff.mp hbij), hm⟩

theorem exists_incidenceCoordinates : IncidenceSpecs.exists_incidenceCoordinates.{u} := by
  classical
  intro n hn B hB
  let : SimplyConnectedSpace B.toBasedSpace := transportCore n hn B hB
  have : PathConnectedSpace (fiber B) := fiber_pathConnected B
  let d : H F₂ (fiber B) 0 ≃ₗ[F₂] F₂ :=
    P202.PoincareDuality.DegreeZero.augmentationH0Equiv F₂ (fiber B)
  choose g b l e hg hb hl he using exists_cohomologyRowCoordinates B
  choose sec hs using fun p i => diskLift_factors_through_loopAction B p i (l p i) (hl p i)
  have hproj (p : ℕ) : Function.Injective
      ((relativeHomologyFunctor F₂ p).map (layerEndpointMap B p)) := by
    obtain ⟨a, ha⟩ := homologyRow_of_pairedCohomology B p 0 (g p) (l p) (e p 0) (he p 0)
    exact layerEndpointMap_injective B p (g p) (hg p) (b p) (l p) a d (hb p) (hl p) ha
  refine ⟨g, b, l, e, hg, hb, hl, he, ?_⟩
  intro p q hbase hp i z
  let y (r : ℕ) (j : Cell B r) := (relativeHomologyFunctor F₂ r).map (sec r j) (g r)
  have hy (r : ℕ) (j : Cell B r) :
      (relativeHomologyFunctor F₂ r).map (layerEndpointMap B r) (y r j) = b r j := by
    let F := relativeHomologyFunctor F₂ (r : ℤ)
    change F.map (layerEndpointMap B r) (F.map (sec r j) (g r)) = _
    rw [← ModuleCat.comp_apply, ← F.map_comp, (hs r j).1, hb]
  have hprobe (r : ℕ) (j : Cell B r) :
      loopActionHomology B r q z (y r j) = cellProbe B r q (g r) (l r j) z := by
    rw [← (hs r j).2]
    exact loopActionHomology_disk B r q (sec r j) (g r) z
  let a := (b p).repr (layerBoundary (𝟙 B.space) p hbase (b (p + 1) i))
  have hlow : layerBoundary (endpoint B) p hp (y (p + 1) i) =
      a.sum (fun j c => c • y p j) := by
    apply hproj p
    have hnat := CategoryTheory.congr_fun (layerEndpointMap_boundary B p hbase hp) (y (p + 1) i)
    change (relativeHomologyFunctor F₂ p).map (layerEndpointMap B p)
        (layerBoundary (endpoint B) p hp (y (p + 1) i)) =
      layerBoundary (𝟙 B.space) p hbase
        ((relativeHomologyFunctor F₂ (p + 1 : ℕ)).map (layerEndpointMap B (p + 1)) (y (p + 1) i)) at hnat
    rw [hy] at hnat
    refine hnat.trans ?_
    change _ = ((relativeHomologyFunctor F₂ p).map (layerEndpointMap B p)).hom _
    simp only [Finsupp.sum, map_sum, map_smul]
    change _ = Finset.sum a.support (fun j => a j •
      (relativeHomologyFunctor F₂ p).map (layerEndpointMap B p) (y p j))
    simp only [hy]
    exact ((b p).linearCombination_repr _).symm
  change _ = a.sum _
  rw [← hprobe, loopActionHomology_boundary, hlow]
  simp only [Finsupp.sum, map_sum, map_smul, hprobe]

end JointGeometry.PathLayers
