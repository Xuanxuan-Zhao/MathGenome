import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSmoothGrass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSmoothFrames
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPrincipal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameMatrixModels
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.ClosedSubgroup
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch08.FreeProperQuotient
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFiniteSmooth
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.SmoothMaps
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFlagTower

noncomputable section
namespace JointTopology.Bundles.FiniteSmooth
open Grass Frames SmoothGrass
variable {m N : ℕ}

def slots (m : ℕ) : Fin m × Fin 2 ≃ Fin (2*m) where
  toFun p := slot p.1 p.2
  invFun k := (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  left_inv := by
    rintro ⟨i,j⟩
    apply Prod.ext <;> apply Fin.ext <;> simp [slot] <;> omega
  right_inv := by intro k; apply Fin.ext; simp [slot]; omega

def insertPair (i : Fin m) : Std ℝ 2 →ₗ[ℝ] Std ℝ (2*m) where
  toFun x k := if ((slots m).symm k).1 = i then x ((slots m).symm k).2 else 0
  map_add' := by intros; ext; simp; split <;> simp
  map_smul' := by intros; ext; simp

@[simp] lemma insert_slot (i l : Fin m) (x : Std ℝ 2) (j : Fin 2) :
    insertPair i x (slot l j) = if l = i then x j else 0 := by
  change (if ((slots m).symm (slots m (l,j))).1 = i then
    x ((slots m).symm (slots m (l,j))).2 else 0) = _
  simp

lemma pair_inner (i l : Fin m) (x y : Std ℝ 2) :
    pairing (insertPair i x) (insertPair l y) = if i = l then pairing x y else 0 := by
  unfold pairing
  rw [← Equiv.sum_comp (slots m), Fintype.sum_prod_type]
  change (∑ a : Fin m, ∑ b : Fin 2, star (insertPair i x (slot a b)) *
    insertPair l y (slot a b)) = _
  rw [Finset.sum_eq_single i]
  · by_cases h : i = l <;> simp [h]
  · intro a _ ha; simp [ha]
  · simp

def subframe (a : Stiefel ℝ (2*m) ↑N) (i : Fin m) : Stiefel ℝ 2 ↑N where
  eval := a.eval.comp (insertPair i)
  inj := a.inj.comp (by
    intro x y h
    funext j
    simpa using congrFun h (slot i j))
  orth := by
    obtain ⟨n,hn,hz,h⟩ := a.orth
    exact ⟨n,hn,fun x => hz _,fun x y => (h _ _).trans (by simp [pair_inner])⟩

lemma column_pair (a : Stiefel ℝ (2*m) ↑N) (i : Fin m) (j : Fin 2) :
    columns (subframe a i) j = columns a (slot i j) := by
  apply congrArg a.eval
  funext k
  obtain ⟨⟨l,b⟩,rfl⟩ := (slots m).surjective k
  change insertPair i (Pi.single j 1) (slot l b) =
    (Pi.single (slot i j) 1 : Std ℝ (2*m)) (slot l b)
  have e : slot l b = slot i j ↔ l = i ∧ b = j :=
    by change slots m (l,b) = slots m (i,j) ↔ _; simp
  simp [Pi.single_apply,e,ite_and]

def blockPlane (a : Stiefel ℝ (2*m) ↑N) (i : Fin m) := orientedSpan (subframe a i)

lemma block_sum (a : Stiefel ℝ (2*m) ↑N) :
    (⨆ i, (forget (blockPlane a i)).space) = (forget (orientedSpan a)).space := by
  change (⨆ i, LinearMap.range (a.eval.comp (insertPair i))) = LinearMap.range a.eval
  apply le_antisymm (iSup_le fun i => LinearMap.range_comp_le_range _ _)
  rintro _ ⟨v,rfl⟩
  have hv : (∑ i : Fin m, insertPair i (fun j => v (slot i j))) = v := by
    funext k
    obtain ⟨⟨l,b⟩,rfl⟩ := (slots m).surjective k
    rw [Finset.sum_apply]
    change (∑ i : Fin m, insertPair i (fun j => v (slot i j)) (slot l b)) = v (slot l b)
    simp
  rw [← hv,map_sum]
  exact Submodule.sum_mem _ fun i _ => (le_iSup
    (fun j => LinearMap.range (a.eval.comp (insertPair j))) i : _ ≤ _) ⟨_,rfl⟩

lemma block_orthogonal (a : Stiefel ℝ (2*m) ↑N) (i l : Fin m) (h : i ≠ l)
    (v : ℕ → ℝ) (hv : v ∈ (forget (blockPlane a i)).space)
    (w : ℕ → ℝ) (hw : w ∈ (forget (blockPlane a l)).space) :
    pairing (n := N) (fun k => v k.val) (fun k => w k.val) = 0 := by
  obtain ⟨x,rfl⟩ := hv
  obtain ⟨y,rfl⟩ := hw
  obtain ⟨r,hr,hz,hp⟩ := a.orth
  let u := insertPair i x
  let z := insertPair l y
  let f := fun k => star (a.eval u k) * a.eval z k
  have eq : ∑ k ∈ Finset.range r, f k = ∑ k ∈ Finset.range N, f k := by
    apply Finset.sum_subset (Finset.range_mono (WithTop.coe_le_coe.mp hr))
    intro k _ hk
    simp [f,hz u k (by simpa using hk)]
  rw [Finset.sum_range, Finset.sum_range] at eq
  exact eq.symm.trans ((hp u z).trans ((pair_inner i l x y).trans (ite_eq_right h)))

open SmoothManifolds.ModelData
lemma smooth_block_plot {D : SmoothGrass.Geometry ℝ N (2*m)} (O : OrientedGeometry D)
    {E : SmoothGrass.Geometry ℝ N 2} (P : OrientedGeometry E) (i : Fin m)
    {d : ℕ} {Y : Type} [TopologicalSpace Y] (S : Manifold d .euclidean Y)
    (f : Y → Stiefel ℝ (2*m) ↑N) (hf : IsSmooth S O.charts.bundle.totalManifold f) :
    IsSmooth S P.model (fun y => blockPlane (f y) i) := by
  have hs := P.charts.bundle.smooth_proj
  rw [P.charts.projection] at hs
  have ht : IsSmooth S P.charts.bundle.totalManifold (fun y => subframe (f y) i) := by
    apply (P.charts.test S _).mpr
    intro k j
    simpa only [entries,Matrix.of_apply,column_pair] using (O.charts.test S f).mp hf k (slot i j)
  exact SmoothManifolds.manifoldContDiff_comp _ _ _ _
    P.charts.bundle.totalManifold.smoothStructure.property.1.1 _ _ ht hs

def regroup (m : ℕ) : Std ℝ (2*m) ≃ₗ[ℝ] (Fin m → Std ℝ 2) where
  toFun x i j := x (slot i j)
  invFun y k := y ((slots m).symm k).1 ((slots m).symm k).2
  left_inv x := by
    funext k
    exact congrArg x ((slots m).apply_symm_apply k)
  right_inv y := by
    funext i j
    exact congrArg (fun p : Fin m × Fin 2 => y p.1 p.2) ((slots m).symm_apply_apply (i,j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def diagonal (g : Torus m) : GeneralLinear ℝ (2*m) :=
  ((regroup m).trans (LinearEquiv.piCongrRight fun i => (g i).val.val)).trans (regroup m).symm

lemma diagonal_apply (g : Torus m) (v : Std ℝ (2*m)) (i : Fin m) (j : Fin 2) :
    diagonal g v (slot i j) = (g i).val.val (fun k => v (slot i k)) j := by
  exact congrFun (congrFun ((regroup m).apply_symm_apply
    (fun l => (g l).val.val (regroup m v l))) i) j

lemma regroup_pairing (x y : Std ℝ (2*m)) :
    pairing x y = ∑ i, pairing (regroup m x i) (regroup m y i) := by
  unfold pairing
  rw [← Equiv.sum_comp (slots m), Fintype.sum_prod_type]
  rfl

lemma diagonal_orth (g : Torus m) : diagonal g ∈ isometryGroup ℝ (2*m) := by
  intro v w
  rw [regroup_pairing,regroup_pairing v w]
  apply Finset.sum_congr rfl
  intro i _
  have he (x : Std ℝ (2*m)) : regroup m (diagonal g x) i = (g i).val.val (regroup m x i) :=
    funext (diagonal_apply g x i)
  rw [he,he]
  exact (g i).val.property _ _

lemma diagonal_det (g : Torus m) : LinearEquiv.det (diagonal g) = 1 := by
  let f := fun i => (g i).val.val.toLinearMap
  let F := LinearMap.pi (fun i => (f i).comp (LinearMap.proj i))
  apply Units.ext
  rw [LinearEquiv.coe_det]
  change LinearMap.det ((regroup m).symm.toLinearMap.comp (F.comp (regroup m).symm.symm.toLinearMap)) = 1
  rw [LinearMap.det_conj F (regroup m).symm, LinearMap.det_pi f]
  apply Finset.prod_eq_one
  intro i _
  rw [show f i = (g i).val.val.toLinearMap from rfl, ← LinearEquiv.coe_det]
  exact congrArg Units.val (show LinearEquiv.det (g i).val.val = 1 from (g i).property)

def rotations (m : ℕ) : Torus m →* rotationGroup (2*m) where
  toFun g := ⟨⟨diagonal g,diagonal_orth g⟩,diagonal_det g⟩
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    apply (regroup m).injective
    exact (regroup m).apply_symm_apply (regroup m v)
  map_mul' g h := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    funext k
    obtain ⟨⟨i,j⟩,rfl⟩ := (slots m).surjective k
    change diagonal (g*h) v (slot i j) = diagonal g (diagonal h v) (slot i j)
    simp only [diagonal_apply]
    rfl


lemma rotations_injective : Function.Injective (rotations m) := by
  intro g h e
  funext i
  apply Subtype.ext
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  funext j
  have he : diagonal g (insertPair i v) (slot i j) =
      diagonal h (insertPair i v) (slot i j) :=
    congrArg (fun a : rotationGroup (2*m) => a.val.val (insertPair i v) (slot i j)) e
  simpa only [diagonal_apply,insert_slot,ite_true] using he

lemma rotation_eval {r : ℕ} (v : Std ℝ r) :
    Continuous (fun a : rotationGroup r => a.val.val v) := by
  have hc : Continuous (fun a : rotationGroup r =>
      LinearMap.toMatrix' a.val.val.toLinearMap) :=
    (continuous_induced_dom : Continuous (fun g : GeneralLinear ℝ r =>
      LinearMap.toMatrix' g.toLinearMap)).comp
        (continuous_subtype_val.comp continuous_subtype_val)
  simpa only [LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe] using
    hc.matrix_mulVec (continuous_const (y := v))

lemma rotations_continuous : Continuous (rotations m) := by
  suffices h : Continuous (diagonal (m := m)) from
    (h.subtype_mk (fun g => diagonal_orth g)).subtype_mk (fun g => diagonal_det g)
  apply gl_cont
  intro v
  apply continuous_pi
  intro k
  obtain ⟨⟨i,j⟩,rfl⟩ := (slots m).surjective k
  change Continuous (fun g : Torus m => diagonal g v (slot i j))
  simp only [diagonal_apply]
  exact (continuous_apply j).comp ((rotation_eval (fun k => v (slot i k))).comp
    (continuous_apply i))
lemma invariant (a : Stiefel ℝ (2*m) ↑N) (g : Torus m) (i : Fin m) :
    blockPlane (Grass.right a (rotations m g).val) i = blockPlane a i := by
  symm
  apply Quotient.sound (s := rotationRel 2 ↑N)
  refine ⟨g i,?_⟩
  have e (x : Std ℝ 2) :
      insertPair i ((g i).val.val x) = diagonal g (insertPair i x) := by
    funext k
    obtain ⟨⟨l,j⟩,rfl⟩ := (slots m).surjective k
    change insertPair i _ (slot l j) = diagonal g _ (slot l j)
    rw [diagonal_apply]
    by_cases h : l = i
    · subst l; simp
    · simp [h, show (fun _ : Fin 2 => (0 : ℝ)) = 0 from rfl]
  have he : (Grass.right (subframe a i) (g i).val).eval =
      (subframe (Grass.right a (rotations m g).val) i).eval :=
    LinearMap.ext fun x => congrArg a.eval (e x)
  exact (Stiefel.mk.injEq _ _ _ _ _ _).mpr he

def relation (N m : ℕ) : Setoid (Stiefel ℝ (2*m) ↑N) where
  r a b := ∃ g : Torus m, Grass.right a (rotations m g).val = b
  iseqv := by
    have comp (a : Stiefel ℝ (2*m) ↑N) (g h : Torus m) :
        Grass.right (Grass.right a (rotations m g).val) (rotations m h).val =
          Grass.right a (rotations m (g*h)).val := by rw [map_mul]; rfl
    constructor
    · intro a; exact ⟨1, by rw [map_one]; rfl⟩
    · rintro a _ ⟨g,rfl⟩
      exact ⟨g⁻¹, by rw [comp,mul_inv_cancel,map_one]; rfl⟩
    · rintro a _ _ ⟨g,rfl⟩ ⟨h,rfl⟩
      exact ⟨g*h, (comp a g h).symm⟩

abbrev PlaneFlags (N m : ℕ) := Quotient (relation N m)

def project : PlaneFlags N m → Oriented (2*m) ↑N :=
  Quotient.lift orientedSpan (by
    rintro a _ ⟨g,rfl⟩
    exact Quotient.sound (s := rotationRel _ _) ⟨rotations m g,rfl⟩)

def component (i : Fin m) : PlaneFlags N m → Oriented 2 ↑N :=
  Quotient.lift (fun a => blockPlane a i) (by
    rintro a _ ⟨g,rfl⟩
    exact (invariant a g i).symm)

lemma component_sum (q : PlaneFlags N m) :
    (⨆ i, (forget (component i q)).space) = (forget (project q)).space :=
  Quotient.inductionOn q block_sum

lemma component_orthogonal (q : PlaneFlags N m) (i j : Fin m) (h : i ≠ j) :
    ∀ v ∈ (forget (component i q)).space, ∀ w ∈ (forget (component j q)).space,
      pairing (n := N) (fun k => v k.val) (fun k => w k.val) = 0 :=
  Quotient.inductionOn q (fun a => block_orthogonal a i j h)

lemma continuous_project : Continuous (project (N := N) (m := m)) :=
  continuous_quot_lift _ (continuous_coinduced_rng : Continuous
    (orientedSpan (r := 2*m) (s := ↑N)))

lemma continuous_component (i : Fin m) : Continuous (component (N := N) i) := by
  have h : Continuous (fun a : Stiefel ℝ (2*m) ↑N => subframe a i) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro j
    simp only [Function.comp_def,column_pair]
    exact (continuous_apply (A := fun _ : Fin (2*m) => ℕ → ℝ) (slot i j)).comp
      (continuous_induced_dom : Continuous (columns (𝕜 := ℝ) (r := 2*m) (s := ↑N)))
  exact continuous_quot_lift _ (continuous_coinduced_rng.comp h)

open FlagTower
variable {X : Type} [TopologicalSpace X] {V : VBundle ℂ X} (g : V.Metric)

lemma full_sum (a : Levels g V.rank) : initial a.lines V.rank = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  exact (dims g a V.rank le_rfl).trans
    (VectorBundle.continuousLinearEquivAt ℂ V.F V.E a.base).toLinearEquiv.finrank_eq.symm

lemma flag_incidence (a : Flag V) : ∃ (L : Fin V.rank → Line ℂ (V.E a.base)) (u : _),
    original g a = ⟨a.base,L,u⟩ ∧ ∀ j, a.flag.spaces j = initial L j.val :=
  ⟨sequence g (identityFlags V a), (original g a).allowed, rfl, recover g (identityFlags V a)⟩

end JointTopology.Bundles.FiniteSmooth
end
noncomputable section
namespace JointTopology.Bundles.FiniteSmooth
open Grass Frames SmoothGrass SmoothFrames SmoothManifolds.ModelData Topology
open Specs.Geo0702.Core.Principal
open SmoothManifolds.FreeProperSliceData SmoothManifolds.FreeProperQuotientData
open private smooth_comp smooth_to_open smooth_of_restrictions smooth_pair lieGroup_topological from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private SmoothManifolds.QuotientBundles.transportManifold from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles
variable {m N : ℕ}

open Topology
variable {r : ℕ}

def rotationMatrix (a : rotationGroup r) := LinearMap.toMatrix' a.val.val.toLinearMap

lemma rotationMatrix_embedding : IsEmbedding (rotationMatrix (r := r)) := by
  have t : IsInducing (fun g : GeneralLinear ℝ r => LinearMap.toMatrix' g.toLinearMap) := ⟨rfl⟩
  refine ⟨(t.comp IsInducing.subtypeVal).comp IsInducing.subtypeVal,?_⟩
  intro a b e
  apply Subtype.ext
  apply Subtype.ext
  exact LinearEquiv.toLinearMap_injective (LinearMap.toMatrix'.injective e)

lemma rotation_range :
    Set.range (rotationMatrix (r := r)) =
      {A : Matrix (Fin r) (Fin r) ℝ | A.det = 1 ∧
        ∀ v w, pairing (A.mulVec v) (A.mulVec w) = pairing v w} := by
  ext A
  constructor
  · rintro ⟨a,rfl⟩
    constructor
    · rw [← LinearMap.det_toLin', rotationMatrix, Matrix.toLin'_toMatrix', ← LinearEquiv.coe_det]
      exact congrArg Units.val (show LinearEquiv.det a.val.val = 1 from a.property)
    · intro v w
      rw [rotationMatrix,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
      exact a.val.property _ _
  · rintro ⟨hd,h⟩
    have he : (Matrix.toLin' A).det = 1 := by simpa using hd
    let e := LinearMap.equivOfIsUnitDet (f := Matrix.toLin' A) (he.symm ▸ isUnit_one)
    have ee : e.toLinearMap = Matrix.toLin' A :=
      LinearMap.ext fun v => LinearMap.equivOfIsUnitDet_apply _ v
    have iso : e ∈ isometryGroup ℝ r := by
      intro v w
      change pairing (e.toLinearMap v) (e.toLinearMap w) = _
      rw [ee]; exact h _ _
    have det : LinearEquiv.det e = 1 := by
      apply Units.ext
      rw [LinearEquiv.coe_det, ee, he]; rfl
    refine ⟨⟨⟨e,iso⟩,det⟩,?_⟩
    change LinearMap.toMatrix' e.toLinearMap = A
    rw [ee, LinearMap.toMatrix'_toLin']

lemma compact_rotations (r : ℕ) : CompactSpace (rotationGroup r) := by
  rw [← isCompact_univ_iff, rotationMatrix_embedding.isInducing.isCompact_iff,
    Set.image_univ]
  have box : IsCompact {A : Matrix (Fin r) (Fin r) ℝ |
      ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  apply box.of_isClosed_subset
  · rw [rotation_range]
    apply IsClosed.inter (isClosed_eq continuous_id.matrix_det continuous_const)
    change IsClosed {A : Matrix (Fin r) (Fin r) ℝ | ∀ v w, pairing (A.mulVec v) (A.mulVec w) = pairing v w}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun v => isClosed_iInter fun w => isClosed_eq ?_ continuous_const
    unfold pairing
    exact continuous_finsetSum _ fun i _ =>
      (((continuous_apply (A := fun _ : Fin r => ℝ) i).comp (continuous_id.matrix_mulVec (continuous_const (y := v)))).star.mul
        ((continuous_apply (A := fun _ : Fin r => ℝ) i).comp (continuous_id.matrix_mulVec (continuous_const (y := w)))))
  · rintro _ ⟨a,rfl⟩ i j
    rw [rotationMatrix,LinearMap.toMatrix'_apply]
    apply abs_le.mp
    apply (sq_le_one_iff_abs_le_one _).mp
    let v : Std ℝ r := Pi.single j 1
    have h : pairing (a.val.val v) (a.val.val v) = 1 :=
      (a.val.property v v).trans (by simp [v,pairing,Pi.single_apply])
    simp only [pairing,star_trivial,← sq] at h
    exact (Finset.single_le_sum (f := fun k => (a.val.val v k)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq h

lemma closed_blocks (m : ℕ) : IsClosedEmbedding (rotations m) := by
  let := compact_rotations 2
  let : T2Space (rotationGroup (2*m)) := rotationMatrix_embedding.t2Space
  exact rotations_continuous.isClosedEmbedding rotations_injective

open scoped Manifold ContDiff
open GeoEleven.GenomeAtlas
open private transportLie from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameMatrixModels

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
theorem closedModel {G H : Type} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] {K : Type} [RCLike K] {ρ : G →* GeneralLinear K r}
    (C : MatrixModel ρ) (j : H →* G) (hj : IsClosedEmbedding j) :
    Nonempty (MatrixModel (ρ.comp j)) := by
  obtain ⟨t,s,c,mg,lg,hg,_⟩ := GeoEleven.GenomeGroup.fromGenome
    (ContinuousLinearEquiv.refl ℝ (Euclidean C.dim)) C.L C.H
  let := t
  let := s
  let := c
  let := mg
  let := lg
  obtain ⟨L,_,d,mh,lh,emb,_,lift,_⟩ :=
    GeoEleven.closedSubgroup.{0,0,0,0,0} (E := Euclidean C.dim) j.range hj.isClosed_range
  let A : Submodule ℝ (Euclidean C.dim) := L.toSubmodule
  let : ChartedSpace A j.range := d
  let : IsManifold 𝓘(ℝ,A) ∞ j.range := mh
  let : LieGroup 𝓘(ℝ,A) ∞ j.range := lh
  let e : H ≃ₜ j.range := hj.isEmbedding.toHomeomorph
  have mul (x y : H) : e (x*y) = e x * e y := Subtype.ext (map_mul j x y)
  have back (x y : j.range) : e.symm (x*y) = e.symm x * e.symm y := by
    apply e.injective
    rw [mul, e.apply_symm_apply, e.apply_symm_apply,e.apply_symm_apply]
  let : SecondCountableTopology j.range := (IsEmbedding.subtypeVal (p := fun x => x ∈ j.range)).secondCountableTopology
  obtain ⟨ch,man,lie,he,hi⟩ := transportLie (E := A) e.symm back
  let := t
  let := s
  let := ch
  let := man
  let := lie
  let := e.isEmbedding.t2Space
  let := e.secondCountableTopology
  obtain ⟨a⟩ := coordinates A
  obtain ⟨S,B,hS,_⟩ := GeoEleven.GenomeGroup.toGenome (G := H) a
  refine ⟨⟨_,S,B,?_⟩⟩
  intro n X _ M f
  obtain ⟨u,hu,ht⟩ := fromGenome (ContinuousLinearEquiv.refl ℝ (Euclidean n)) M
  let := u
  let := hu
  let := M.topologicalManifold.hausdorff
  let := M.topologicalManifold.secondCountable
  change IsSmooth M S f ↔ ∀ v, SmoothManifolds.BundleData.SmoothOnBase M
    (fun x => ρ ((j ∘ f) x) v) Set.univ
  rw [← C.test M (j ∘ f)]
  refine (smoothMaps ht hS f).1.symm.trans (Iff.trans ?_ (smoothMaps ht hg (j ∘ f)).1)
  constructor
  · intro hf
    exact emb.1.1.comp (hi.comp hf)
  · intro hf
    have hh : ContMDiff 𝓘(ℝ,Euclidean n) 𝓘(ℝ,A) ∞ (e ∘ f) :=
      lift (j ∘ f) (fun x => ⟨f x,rfl⟩) hf
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using he.comp hh

abbrev blockRepresentation (m : ℕ) :=
  (isometryGroup ℝ (2*m)).subtype.comp ((rotationGroup (2*m)).subtype.comp (rotations m))

theorem torusModel {D : SmoothGrass.Geometry ℝ N (2*m)} (O : OrientedGeometry D) :
    Nonempty (MatrixModel (blockRepresentation m)) :=
  closedModel O.charts.groupModel (rotations m) (closed_blocks m)
end JointTopology.Bundles.FiniteSmooth
end
noncomputable section
namespace JointTopology.Bundles.FiniteSmooth
open Grass Frames SmoothGrass SmoothFrames SmoothManifolds.ModelData Topology
open Specs.Geo0702.Core.Principal
open SmoothManifolds.FreeProperSliceData SmoothManifolds.FreeProperQuotientData
open private smooth_comp smooth_to_open smooth_of_restrictions smooth_pair lieGroup_topological from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private SmoothManifolds.QuotientBundles.transportManifold from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles
variable {m N d n t : ℕ} {G H P X Y : Type} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace P] [TopologicalSpace X]
  [TopologicalSpace Y]

lemma smoothId (S : Manifold n .euclidean X) : IsSmooth S S id :=
  SmoothManifolds.manifoldContDiff_id _ _ S.smoothStructure.property.1

lemma smoothIncl (S : Manifold n .euclidean X) {U : Set X} (ho : IsOpen U) :
    IsSmooth (openManifold S U ho) S Subtype.val :=
  (SmoothManifolds.exists_openSubset_smoothManifold S _ ho).choose_spec.2.2

def prodModel (S : Manifold n .euclidean X) (T : Manifold d .euclidean Y) :
    PrincipalProduct (c := .euclidean) S T :=
  principalProduct S T (SmoothManifolds.exists_euclidean_productCoordinates n d).some

def bprod {S : Manifold n .euclidean X} {T : Manifold d .euclidean Y}
    (A : PrincipalProduct (c := .euclidean) S T) : BoundarylessProduct S T :=
  ⟨S,T,smoothId S,smoothId S,smoothId T,smoothId T,A.coordinates,A.manifold,A.atlas_eq⟩

structure SplitMap (S : Manifold n .euclidean X) (T : Manifold d .euclidean Y)
    (q : X → Y) : Prop where
  smooth : IsSmooth S T q
  sections : ∀ y, ∃ (U : Set Y) (ho : IsOpen U) (s : U → X), y ∈ U ∧
    IsSmooth (openManifold T U ho) S s ∧ ∀ z, q (s z) = z.val

lemma upgradeSections {S : Manifold n .euclidean X} {T : Manifold d .euclidean Y}
    {q : X → Y} (h : IsSmooth S T q)
    (hs : SmoothManifolds.SmoothDescentData.HasSmoothLocalSections S T q) : SplitMap S T q := by
  refine ⟨h,fun y => ?_⟩
  obtain ⟨U,ho,hy,s,sm,eq⟩ := hs y
  refine ⟨U,ho,s,hy,?_,eq⟩
  have C := (SmoothManifolds.exists_openSubset_smoothManifold T U ho).choose_spec.2.1
  have he := S.smoothStructure.property.2 _
    (SmoothManifolds.maximalExtension_isContDiffAtlas S.smoothStructure.property.1)
    (SmoothManifolds.subset_maximalExtension S.smoothStructure.property.1)
  have hh := (SmoothManifolds.manifoldContDiff_maximalExtension_iff _ _ _
    (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ T.smoothStructure.property.1 U ho)
    S.smoothStructure.property.1 s).mpr sm
  rw [he,← C] at hh
  exact hh

lemma splitOrbit {L : Manifold d .euclidean G} (B : LieStructure L)
    (S : Manifold n .euclidean P) [CompactSpace G] [MulAction G P] [Nonempty P]
    (hf : FreeAction G P)
    (ha : IsSmooth (prodModel L S).manifold S (fun z : G × P => z.1 • z.2)) :
    ∃ Q : Manifold (n-d) .euclidean (OrbitSpace G P), SplitMap S Q orbitProjection ∧ n-d+d = n := by
  let R : PrincipalProduct (c := .euclidean) L L :=
    ⟨B.productCoordinates,B.productManifold,B.productAtlas⟩
  let D : SmoothLieAction L S := ⟨SmoothManifolds.intrinsicBoundary_euclidean L,
    SmoothManifolds.intrinsicBoundary_euclidean S,bprod R,bprod (prodModel L S),
    B.multiplication_smooth,B.inversion_smooth,ha⟩
  let := S.topologicalManifold.hausdorff
  have ct : Continuous (actionTransport (G := G) (M := P)) :=
    continuous_snd.prodMk (continuous_iff_continuousAt.mpr fun z => (ha z).1)
  have hp : SmoothManifolds.MapClassData.IsProper (actionTransport (G := G) (M := P)) := by
    intro K hK
    exact (isCompact_univ.prod (hK.image continuous_fst)).of_isClosed_subset
      (hK.isClosed.preimage ct) (fun z hz => ⟨Set.mem_univ _, _, hz, rfl⟩)
  obtain ⟨hd,_,_,_,Q,_,hq,_,hs,_⟩ :=
    SmoothManifolds.FreeProperQuotient.free_proper_quotient.{0,0} L S D hf hp
  exact ⟨Q,upgradeSections hq hs, Nat.sub_add_cancel hd⟩

variable {S : Manifold n .euclidean P} {T : Manifold t .euclidean X}
  {L : Manifold d .euclidean G}

lemma SplitMap.transport {q : P → X} (h : SplitMap S T q) (e : X ≃ₜ Y) :
    SplitMap S (SmoothManifolds.QuotientBundles.transportManifold T e) (e ∘ q) := by
  let R := SmoothManifolds.QuotientBundles.transportManifold T e
  have he : IsSmooth T R e ∧ IsSmooth R T e.symm :=
    SmoothManifolds.transportAtlas_maps _ _ e T.smoothStructure.property.1
  refine ⟨smooth_comp (f := q) (g := e) h.smooth he.1,fun y => ?_⟩
  obtain ⟨U,ho,s,hy,hs,eq⟩ := h.sections (e.symm y)
  have hV := ho.preimage e.symm.continuous
  have hi := smooth_comp (smoothIncl R hV) he.2
  refine ⟨_,hV,_,hy,smooth_comp (smooth_to_open ho _ hi (fun z => z.property)) hs,?_⟩
  intro z
  rw [Function.comp_apply,eq]
  exact e.apply_symm_apply _

lemma SplitMap.descend {q : P → X} (h : SplitMap S T q)
    {Z : Type} [TopologicalSpace Z] {k : ℕ} {M : Manifold k .euclidean Z}
    (f : X → Z) (hf : IsSmooth S M (f ∘ q)) : IsSmooth T M f := by
  choose U ho s hx hs eq using h.sections
  apply smooth_of_restrictions U ho (fun x => ⟨x,hx x⟩)
  intro x
  simpa only [Function.comp_apply,eq] using smooth_comp (hs x) hf

lemma quotientModel [CompactSpace G] (B : LieStructure L) (A : RightAction G P)
    (q : P → X) (hq : IsQuotientMap q)
    (orbit : ∀ a b, q a = q b ↔ ∃ g, A.act a g = b)
    (free : ∀ a g, A.act a g = a → g = 1)
    (ha : IsSmooth (prodModel L S).manifold S (fun z : G × P => A.act z.2 z.1⁻¹)) :
    ∃ (k : ℕ) (Q : Manifold k .euclidean X), SplitMap S Q q ∧ (Nonempty P → k+d=n) := by
  cases isEmpty_or_nonempty P with
  | inl he =>
    let : IsEmpty X := ⟨fun x => by obtain ⟨p,_⟩ := hq.surjective x; exact he.false p⟩
    let R := openManifold S ∅ isOpen_empty
    let e : (∅ : Set P) ≃ₜ X := { Equiv.equivOfIsEmpty _ _ with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
    exact ⟨_,SmoothManifolds.QuotientBundles.transportManifold R e,
      ⟨fun p => isEmptyElim p,fun x => isEmptyElim x⟩,fun ⟨p⟩ => isEmptyElim p⟩
  | inr h =>
    let : MulAction G P := {
      smul := fun g p => A.act p g⁻¹
      one_smul := fun p => by change A.act p (1 : G)⁻¹ = p; rw [inv_one,A.act_one]
      mul_smul := fun g k p => by
        change A.act p (g*k)⁻¹ = A.act (A.act p k⁻¹) g⁻¹
        rw [mul_inv_rev,A.act_mul] }
    have hf : FreeAction G P := fun g p hp => inv_eq_one.mp (free p _ hp)
    obtain ⟨Q,hQ,hd⟩ := splitOrbit B S hf ha
    let π : P → OrbitSpace G P := orbitProjection
    have eq (a b : P) : π a = π b ↔ q a = q b := by
      rw [orbit,show π a = π b ↔ _ from
        SmoothManifolds.FreeProperQuotient.projection_eq_iff (G := G) a b]
      exact ⟨fun ⟨g,hg⟩ => ⟨g⁻¹,hg⟩,fun ⟨g,hg⟩ =>
        ⟨g⁻¹,by change A.act a g⁻¹⁻¹ = b; rwa [inv_inv]⟩⟩
    let f : OrbitSpace G P → X := Quotient.lift q
      (fun a b hab => (eq a b).mp (Quotient.sound hab))
    have hfq : IsQuotientMap f :=
      IsQuotientMap.of_comp_isQuotientMap (f := π) isQuotientMap_quotient_mk' hq
    have hi : Function.Injective f := fun a b => Quotient.inductionOn₂ a b
      (fun p r => (eq p r).mpr)
    let e := IsHomeomorph.homeomorph f
      (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hfq,hi⟩)
    exact ⟨_,_,hQ.transport e,fun _ => hd⟩

section RegularAction

variable {L : Manifold d .euclidean G} {S : Manifold n .euclidean P}
  {T : Manifold t .euclidean X} {q : P → X} {A : RightAction G P}

structure RegularAction (L : Manifold d .euclidean G) (S : Manifold n .euclidean P)
    (A : RightAction G P) : Prop where
  free : ∀ p g, A.act p g = p → g = 1
  act : ∀ {k : ℕ} {Z : Type} [TopologicalSpace Z] (M : Manifold k .euclidean Z)
    (p : Z → P) (g : Z → G), IsSmooth M S p → IsSmooth M L g →
    IsSmooth M S (fun z => A.act (p z) (g z))
  division : ∀ {k : ℕ} {Z : Type} [TopologicalSpace Z] (M : Manifold k .euclidean Z)
    (p : Z → P) (g : Z → G), IsSmooth M S p →
    IsSmooth M S (fun z => A.act (p z) (g z)) → IsSmooth M L g

lemma smoothContinuous {f : P → X} (h : IsSmooth S T f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun p => (h p).1

lemma projections (R : PrincipalProduct (c := .euclidean) T S) :
    IsSmooth R.manifold T Prod.fst ∧ IsSmooth R.manifold S Prod.snd := by
  have h := SmoothManifolds.differential_product T S R.coordinates R.manifold R.atlas_eq
  exact ⟨h.1,h.2.1⟩

lemma RegularAction.cancel (D : RegularAction L S A) (p : P) :
    Function.Injective (A.act p) := by
  intro g h e
  have eq : g * h⁻¹ = 1 := D.free p _ (by rw [← A.act_mul,e,A.act_mul,mul_inv_cancel,A.act_one])
  exact mul_inv_eq_one.mp eq

def ChartSmooth (S : Manifold n .euclidean P) (T : Manifold t .euclidean X)
    (L : Manifold d .euclidean G) (hq : Continuous q) (c : PrincipalChart q A) : Prop :=
  let V := openManifold S (q ⁻¹' c.baseSet) (c.isOpen_baseSet.preimage hq)
  ∃ R : PrincipalProduct (c := .euclidean) (openManifold T _ c.isOpen_baseSet) L,
    IsSmooth V R.manifold c.trivialization ∧ IsSmooth R.manifold V c.trivialization.symm

lemma chartAtSection (D : RegularAction L S A) (H : SplitMap S T q)
    (ho : ∀ a b, q a = q b ↔ ∃ g, A.act a g = b) (x : X) :
    ∃ c : PrincipalChart q A, ChartSmooth S T L (smoothContinuous H.smooth) c ∧
      x ∈ c.baseSet := by
  obtain ⟨U,hU,s,hx,hs,he⟩ := H.sections x
  let V := q ⁻¹' U
  have hv : IsOpen V := hU.preimage (smoothContinuous H.smooth)
  let R := prodModel (openManifold T U hU) L
  let B := openManifold S V hv
  let b : V → U := fun p => ⟨q p.val,p.property⟩
  have hb : IsSmooth B (openManifold T U hU) b :=
    smooth_to_open hU _ (smooth_comp (smoothIncl S hv) H.smooth) (fun z => z.property)
  have ex (p : V) : ∃ g, A.act (s (b p)) g = p.val := (ho _ _).mp (he _)
  choose g hg using ex
  have hG : IsSmooth B L g := D.division B _ g (smooth_comp hb hs) (by
    simp only [hg]; exact smoothIncl S hv)
  let f : V → U × G := fun p => (b p,g p)
  have hf : IsSmooth B R.manifold f := smooth_pair R b g hb hG
  have eq (z : U × G) : q (A.act (s z.1) z.2) = z.1.val :=
    ((ho _ _).mpr ⟨z.2,rfl⟩).symm.trans (he z.1)
  have mem (z : U × G) : A.act (s z.1) z.2 ∈ V := by
    change q _ ∈ U
    rw [eq]; exact z.1.property
  let k : U × G → V := fun z => ⟨_,mem z⟩
  have hk : IsSmooth R.manifold B k := smooth_to_open hv _
    (D.act _ _ _ (smooth_comp (projections R).1 hs) (projections R).2) mem
  have left (p : V) : k (f p) = p := Subtype.ext (hg p)
  have right (z : U × G) : f (k z) = z := by
    have eb : b (k z) = z.1 := Subtype.ext (eq z)
    refine Prod.ext eb (D.cancel (s z.1) ?_)
    have e := hg (k z)
    rw [eb] at e
    exact e
  let e : V ≃ₜ U × G := ⟨⟨f,k,left,right⟩,smoothContinuous hf,smoothContinuous hk⟩
  have equiv (p : V) (a : G) (h : q (A.act p.val a) ∈ U) :
      g ⟨A.act p.val a,h⟩ = g p * a := by
    let z : V := ⟨_,h⟩
    have eb : b z = b p := Subtype.ext ((ho _ _).mpr ⟨a,rfl⟩).symm
    apply D.cancel (s (b p))
    have ez := hg z
    rw [eb] at ez
    rw [← A.act_mul,hg]
    exact ez
  exact ⟨⟨U,hU,e,fun _ => rfl,equiv⟩,⟨R,hf,hk⟩,hx⟩

lemma principalOfSplit {M : Manifold (t+d) .euclidean P} (B : LieStructure L)
    (D : RegularAction L M A) (H : SplitMap M T q)
    (ho : ∀ a b, q a = q b ↔ ∃ g, A.act a g = b) :
    ∃ F : SmoothPrincipalBundle T L B P, F.proj = q ∧ F.action = A ∧
      F.totalManifold = M := by
  let R := prodModel M L
  have ha := D.act R.manifold _ _ (projections R).1 (projections R).2
  let E : PrincipalBundle G X P := {
    group_topology := lieGroup_topological B
    proj := q
    continuous_proj := smoothContinuous H.smooth
    action := A
    continuous_action := smoothContinuous ha
    proj_act := fun a g => ((ho _ _).mpr ⟨g,rfl⟩).symm
    charts := {c | ChartSmooth M T L (smoothContinuous H.smooth) c}
    covers := chartAtSection D H ho }
  exact ⟨⟨E,M,H.smooth,R,ha,fun _ hc => hc⟩,rfl,rfl,rfl⟩

lemma splitPrincipal (B : LieStructure L) (D : RegularAction L S A) (H : SplitMap S T q)
    (ho : ∀ a b, q a = q b ↔ ∃ g, A.act a g = b) (hd : Nonempty P → t+d = n) :
    ∃ F : SmoothPrincipalBundle T L B P, F.proj = q ∧ F.action = A ∧
      IsSmooth F.totalManifold S id ∧ IsSmooth S F.totalManifold id := by
  cases isEmpty_or_nonempty P with
  | inr h =>
    obtain rfl := hd h
    obtain ⟨F,hp,ha,he⟩ := principalOfSplit B D H ho
    refine ⟨F,hp,ha,?_⟩
    rw [he]
    exact ⟨smoothId _,smoothId _⟩
  | inl he =>
    let R := openManifold (prodModel T L).manifold ∅ isOpen_empty
    let e : (∅ : Set (X × G)) ≃ₜ P := { Equiv.equivOfIsEmpty _ _ with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
    let M := SmoothManifolds.QuotientBundles.transportManifold R e
    have DE : RegularAction L M A :=
      ⟨D.free,fun _ p _ _ _ z => isEmptyElim (p z),fun _ p _ _ _ z => isEmptyElim (p z)⟩
    have HE : SplitMap M T q := by
      refine ⟨fun p => isEmptyElim p,fun x => ?_⟩
      obtain ⟨U,_,s,hx,_⟩ := H.sections x
      exact isEmptyElim (s ⟨x,hx⟩)
    obtain ⟨F,hp,ha,_⟩ := principalOfSplit B DE HE ho
    exact ⟨F,hp,ha,fun p => isEmptyElim p,fun p => isEmptyElim p⟩

lemma compactPrincipal [CompactSpace G] (B : LieStructure L) (D : RegularAction L S A)
    (hq : IsQuotientMap q) (ho : ∀ a b, q a = q b ↔ ∃ g, A.act a g = b) :
    ∃ (k : ℕ) (Q : Manifold k .euclidean X) (F : SmoothPrincipalBundle Q L B P),
      SplitMap S Q q ∧ F.proj = q ∧ F.action = A ∧
      IsSmooth F.totalManifold S id ∧ IsSmooth S F.totalManifold id := by
  have R := projections (prodModel L S)
  obtain ⟨k,Q,H,hd⟩ := quotientModel B A q hq ho D.free
    (D.act _ _ _ R.2 (smooth_comp R.1 B.inversion_smooth))
  obtain ⟨F,hf⟩ := splitPrincipal B D H ho hd
  exact ⟨k,Q,F,H,hf⟩

end RegularAction

section Descent
variable {S : Manifold n .euclidean P} {T : Manifold t .euclidean X}
  {R : Manifold d .euclidean Y} {q : P → X}

lemma SplitMap.surjective (h : SplitMap S T q) : Function.Surjective q := by
  intro x
  obtain ⟨U,_,s,hx,_,e⟩ := h.sections x
  exact ⟨s ⟨x,hx⟩,e _⟩

lemma SplitMap.restrict (h : SplitMap S T q) {U : Set X} (hu : IsOpen U) :
    SplitMap (openManifold S _ (hu.preimage (smoothContinuous h.smooth)))
      (openManifold T U hu)
      (fun p : q ⁻¹' U => (⟨q p.val,p.property⟩ : U)) := by
  have hv := hu.preimage (smoothContinuous h.smooth)
  refine ⟨smooth_to_open hu _ (smooth_comp (smoothIncl S hv) h.smooth)
    (fun p => p.property),fun x => ?_⟩
  obtain ⟨W,hw,s,hx,hs,e⟩ := h.sections x.val
  have ho := hw.preimage (continuous_subtype_val (p := fun y => y ∈ U))
  have hi := smooth_comp (smoothIncl _ ho) (smoothIncl T hu)
  have hm := smooth_to_open hw _ hi (fun z => z.property)
  refine ⟨_,ho,_,hx,smooth_to_open hv _ (smooth_comp hm hs) ?_,?_⟩
  · intro z
    change q (s _) ∈ U
    rw [e]
    exact z.val.property
  · intro z
    exact Subtype.ext (e _)

lemma SplitMap.prod (h : SplitMap S T q)
    (A : PrincipalProduct (c := .euclidean) R S)
    (B : PrincipalProduct (c := .euclidean) R T) :
    SplitMap A.manifold B.manifold (fun z : Y × P => (z.1,q z.2)) := by
  refine ⟨smooth_pair B _ _ (projections A).1
    (smooth_comp (projections A).2 h.smooth),fun z => ?_⟩
  obtain ⟨W,hw,s,hx,hs,e⟩ := h.sections z.2
  have ho := hw.preimage (continuous_snd (X := Y))
  have hi := smoothIncl B.manifold ho
  have hm := smooth_to_open hw _ (smooth_comp hi (projections B).2) (fun p => p.property)
  refine ⟨_,ho,_,hx,smooth_pair A _ _ (smooth_comp hi (projections B).1)
    (smooth_comp hm hs),?_⟩
  intro p
  exact Prod.ext rfl (e _)

lemma SplitMap.precompose {f : Y ≃ₜ P} (h : SplitMap S T q)
    (hf : IsSmooth R S f) (hg : IsSmooth S R f.symm) : SplitMap R T (q ∘ f) := by
  refine ⟨smooth_comp (f := f) (g := q) hf h.smooth,fun x => ?_⟩
  obtain ⟨U,ho,s,hx,hs,e⟩ := h.sections x
  refine ⟨U,ho,_,hx,smooth_comp hs hg,?_⟩
  intro z
  simp only [Function.comp_apply,Homeomorph.apply_symm_apply,e]

lemma SplitMap.factor {p : P → Y} (h : SplitMap S T q) (hp : IsSmooth S R p)
    (eq : ∀ a b, q a = q b → p a = p b) :
    ∃ f : X → Y, IsSmooth T R f ∧ ∀ a, f (q a) = p a := by
  choose s hs using h.surjective
  let f := p ∘ s
  have e (a : P) : f (q a) = p a := eq _ _ (hs _)
  exact ⟨f,h.descend f (by rw [show f ∘ q = p from funext e]; exact hp),e⟩

lemma SplitMap.compare {p : P → Y} (h : SplitMap S T q) (g : SplitMap S R p)
    (eq : ∀ a b, q a = q b ↔ p a = p b) :
    ∃ e : X ≃ₜ Y, IsSmooth T R e ∧ IsSmooth R T e.symm ∧ ∀ a, e (q a) = p a := by
  obtain ⟨f,hf,ef⟩ := h.factor g.smooth fun a b => (eq a b).mp
  obtain ⟨k,hk,ek⟩ := g.factor h.smooth fun a b => (eq a b).mpr
  have l : Function.LeftInverse k f := by
    intro x
    obtain ⟨a,rfl⟩ := h.surjective x
    rw [ef,ek]
  have r : Function.RightInverse k f := by
    intro x
    obtain ⟨a,rfl⟩ := g.surjective x
    rw [ek,ef]
  exact ⟨⟨⟨f,k,l,r⟩,smoothContinuous hf,smoothContinuous hk⟩,hf,hk,ef⟩
end Descent

section LocalProduct
variable {S : Manifold n .euclidean P} {T : Manifold t .euclidean X}
  {R : Manifold d .euclidean Y} {q : P → X} {p : X → Y}
  {L : Manifold m .euclidean G} {F : Type} [TopologicalSpace F]
  {k : ℕ} {M : Manifold k .euclidean F} {j : H →* G} {π : G → F}

lemma localProductOfCharts {b : P → Y} (A : RightAction G P)
    (h : SplitMap S T q) (u : SplitMap L M π)
    (eq : b = p ∘ q) (hb : IsSmooth S R b)
    (orb : ∀ a a', q a = q a' ↔ ∃ g, A.act a (j g) = a')
    (cos : ∀ g g', π g = π g' ↔ ∃ a, g * j a = g')
    (cover : ∀ y, ∃ c : PrincipalChart b A, y ∈ c.baseSet ∧
      ChartSmooth S R L (smoothContinuous hb) c) :
    LocallyProduct R T M p := by
  subst b
  have hp := h.descend p hb
  refine ⟨hp,fun y => ?_⟩
  obtain ⟨c,hy,V,hf,hk⟩ := cover y
  let B := prodModel (openManifold R _ c.isOpen_baseSet) M
  have hu := c.isOpen_baseSet.preimage (smoothContinuous hp)
  let W := q ⁻¹' (p ⁻¹' c.baseSet)
  let r : W → p ⁻¹' c.baseSet := fun z => ⟨q z.val,z.property⟩
  let s : W → c.baseSet × F := fun z =>
    ((c.trivialization z).1,π (c.trivialization z).2)
  have g := (u.prod V B).precompose (f := c.trivialization) hf hk
  have same (a a' : W) : r a = r a' ↔ s a = s a' := by
    change (⟨q a.val,a.property⟩ : p ⁻¹' c.baseSet) = ⟨q a'.val,a'.property⟩ ↔ _
    rw [Subtype.mk.injEq,orb]
    constructor
    · rintro ⟨l,hl⟩
      have ha : (p ∘ q) (A.act a.val (j l)) ∈ c.baseSet := by rw [hl]; exact a'.property
      have e : (⟨A.act a.val (j l),ha⟩ : W) = a' := Subtype.ext hl
      refine Prod.ext (Subtype.ext ?_) ((cos _ _).mpr ⟨l,?_⟩)
      · change (c.trivialization a).1.val = (c.trivialization a').1.val
        rw [c.over_base,c.over_base,Function.comp_apply,Function.comp_apply]
        exact congrArg p ((orb _ _).mpr ⟨l,hl⟩)
      · exact (c.equivariant a (j l) ha).symm.trans
          (congrArg (fun z => (c.trivialization z).2) e)
    · intro e
      obtain ⟨l,hl⟩ := (cos (c.trivialization a).2 (c.trivialization a').2).mp
        (congrArg Prod.snd e)
      have ee : q a.val = q (A.act a.val (j l)) := (orb _ _).mpr ⟨l,rfl⟩
      have hm : (p ∘ q) (A.act a.val (j l)) ∈ c.baseSet := by
        rw [Function.comp_apply,← ee]; exact a.property
      let z : W := ⟨_,hm⟩
      have ez : z = a' := by
        apply c.trivialization.injective
        refine Prod.ext (Eq.trans (b := (c.trivialization a).1) (Subtype.ext ?_)
          (congrArg (fun v : c.baseSet × F => v.1) e)) ((c.equivariant a (j l) hm).trans hl)
        rw [c.over_base,c.over_base]
        exact congrArg p ee.symm
      exact ⟨l,congrArg Subtype.val ez⟩
  obtain ⟨e,he,hi,ef⟩ := (h.restrict hu).compare g same
  refine ⟨_,c.isOpen_baseSet,smoothContinuous hp,e,B,hy,?_,he,hi⟩
  intro z
  obtain ⟨a,rfl⟩ := (h.restrict hu).surjective z
  rw [ef]
  exact c.over_base a

lemma principalProductQuotient {J : LieStructure L} (D : SmoothPrincipalBundle R L J P)
    (h : SplitMap D.totalManifold T q) (u : SplitMap L M π)
    (eq : D.proj = p ∘ q)
    (orb : ∀ a a', q a = q a' ↔ ∃ g, D.action.act a (j g) = a')
    (cos : ∀ g g', π g = π g' ↔ ∃ a, g * j a = g') :
    LocallyProduct R T M p := by
  apply localProductOfCharts D.action h u eq D.smooth_proj orb cos
  intro y
  obtain ⟨c,hc,hy⟩ := D.covers y
  exact ⟨c,hy,D.smooth_charts c hc⟩
end LocalProduct

section Restriction
variable {L : Manifold d .euclidean G} {M : Manifold m .euclidean H}
  {S : Manifold n .euclidean P} {T : Manifold t .euclidean X}
  {A : RightAction G P} {J : LieStructure L}

lemma smoothMul (B : LieStructure L) {f g : P → G} (hf : IsSmooth S L f)
    (hg : IsSmooth S L g) : IsSmooth S L (fun z => f z * g z) := by
  let R : PrincipalProduct (c := .euclidean) L L :=
    ⟨B.productCoordinates,B.productManifold,B.productAtlas⟩
  exact smooth_comp (f := fun z => (f z,g z)) (g := fun z => z.1 * z.2)
    (smooth_pair R f g hf hg) B.multiplication_smooth

def rightMul (G : Type) [Group G] : RightAction G G :=
  ⟨fun g h => g*h,mul_one,mul_assoc⟩

lemma groupRegular (B : LieStructure L) : RegularAction L L (rightMul G) := by
  refine ⟨fun p g e => mul_left_cancel (show p*g = p*1 from e.trans (mul_one p).symm),
    fun _ _ _ hf hg => smoothMul B hf hg,?_⟩
  intro k Z _ R f g hf hg
  have h := smoothMul B (smooth_comp hf B.inversion_smooth) hg
  change IsSmooth R L (fun z => (f z)⁻¹ * (f z * g z)) at h
  simpa using h

def restrictAction (A : RightAction G P) (j : H →* G) : RightAction H P where
  act p g := A.act p (j g)
  act_one p := by rw [map_one,A.act_one]
  act_mul p g h := by rw [map_mul,A.act_mul]

lemma RegularAction.restrict (D : RegularAction L S A) (j : H →* G) (hi : Function.Injective j)
    (hj : ∀ {k : ℕ} {Z : Type} [TopologicalSpace Z] (R : Manifold k .euclidean Z)
      (f : Z → H), IsSmooth R M f ↔ IsSmooth R L (j ∘ f)) :
    RegularAction M S (restrictAction A j) := by
  refine ⟨fun p g h => hi ((D.free p (j g) h).trans (map_one j).symm),?_,?_⟩
  · intro k Z _ R f g hf hg
    exact D.act R f (j ∘ g) hf ((hj R g).mp hg)
  · intro k Z _ R f g hf hg
    exact (hj R g).mpr (D.division R f (j ∘ g) hf hg)

lemma principalRegular (D : SmoothPrincipalBundle T L J P) :
    RegularAction L D.totalManifold D.action := by
  constructor
  · intro p g e
    obtain ⟨c,_,hp⟩ := D.covers (D.proj p)
    have h : D.proj (D.action.act p g) ∈ c.baseSet := e.symm ▸ hp
    let a : D.proj ⁻¹' c.baseSet := ⟨p,hp⟩
    have eq : (⟨D.action.act p g,h⟩ : D.proj ⁻¹' c.baseSet) = a := Subtype.ext e
    exact mul_left_cancel ((c.equivariant a g h).symm.trans
      ((congrArg (fun z => (c.trivialization z).2) eq).trans (mul_one _).symm))
  · intro k Z _ R p g hp hg
    exact smooth_comp (f := fun z => (p z,g z)) (g := fun z => D.action.act z.1 z.2)
      (smooth_pair D.actionProduct p g hp hg) D.smooth_action
  · intro k Z _ R p g hp hg
    let V := fun i : D.charts => (D.proj ∘ p) ⁻¹' i.val.baseSet
    have ho (i : D.charts) : IsOpen (V i) :=
      i.val.isOpen_baseSet.preimage (D.continuous_proj.comp (smoothContinuous hp))
    have cover (z) : ∃ i, z ∈ V i := by
      obtain ⟨c,hc,hz⟩ := D.covers (D.proj (p z))
      exact ⟨⟨c,hc⟩,hz⟩
    apply smooth_of_restrictions V ho cover
    intro i
    have inc := smoothIncl R (ho i)
    have h₁ := Geo0702.Holonomy.Induced.smooth_group_coordinate D i _
      (smooth_comp inc hp) (fun z => z.property)
    have mem (z : V i) : D.proj (D.action.act (p z.val) (g z.val)) ∈ i.val.baseSet := by
      rw [D.proj_act]; exact z.property
    have h₂ := Geo0702.Holonomy.Induced.smooth_group_coordinate D i _
      (smooth_comp inc hg) mem
    have h := smoothMul J (smooth_comp h₁ J.inversion_smooth) h₂
    have eq (z : V i) := i.val.equivariant ⟨p z.val,z.property⟩ (g z.val) (mem z)
    simpa only [eq,inv_mul_cancel_left] using h
end Restriction

lemma coset_orbit (j : H →* G) (a b : G) :
    (QuotientGroup.mk a : G ⧸ j.range) = QuotientGroup.mk b ↔ ∃ h, a * j h = b := by
  rw [QuotientGroup.eq]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,by rw [hx,mul_inv_cancel_left]⟩,
    fun ⟨x,hx⟩ => ⟨x,by rw [← hx,inv_mul_cancel_left]⟩⟩

section
variable {r : ℕ} {K : Type} [RCLike K] {ρ : G →* GeneralLinear K r}

lemma restrictedRegular {S : Manifold n .euclidean P} {A : RightAction G P}
    (C : MatrixModel ρ) (D : RegularAction C.L S A) (j : H →* G)
    (hi : Function.Injective j) (B : MatrixModel (ρ.comp j)) :
    RegularAction B.L S (restrictAction A j) := by
  apply D.restrict j hi
  intro k Z _ M f
  rw [C.test,B.test]
  rfl

lemma cosetModel [CompactSpace H] (C : MatrixModel ρ) (j : H →* G)
    (hi : Function.Injective j) (B : MatrixModel (ρ.comp j)) :
    ∃ (k : ℕ) (Q : Manifold k .euclidean (G ⧸ j.range)),
      SplitMap C.L Q QuotientGroup.mk := by
  let := lieGroup_topological C.H
  have D := restrictedRegular C (groupRegular C.H) j hi B
  obtain ⟨k,Q,_,h,_⟩ := compactPrincipal B.H D
    (QuotientGroup.isQuotientMap_mk j.range) (coset_orbit j)
  exact ⟨k,Q,h⟩

lemma quotientBundle [CompactSpace H] {S : Manifold n .euclidean Y}
    (C : MatrixModel ρ) (D : Principal C S P) (j : H →* G)
    (hi : Function.Injective j) (B : MatrixModel (ρ.comp j))
    (q : P → X) (p : X → Y) (hq : IsQuotientMap q)
    (eq : D.proj = p ∘ q)
    (orb : ∀ a b, q a = q b ↔ ∃ g, D.action.act a (j g) = b) :
    ∃ (k : ℕ) (Q : Manifold k .euclidean X) (F : Principal B Q P),
      SplitMap D.totalManifold Q q ∧ F.proj = q ∧ F.action = restrictAction D.action j ∧
      IsSmooth F.totalManifold D.totalManifold id ∧ IsSmooth D.totalManifold F.totalManifold id ∧
      ∃ (l : ℕ) (M : Manifold l .euclidean (G ⧸ j.range)), LocallyProduct S Q M p := by
  have reg := restrictedRegular C (principalRegular D) j hi B
  obtain ⟨k,Q,F,h,hp,ha,h₁,h₂⟩ := compactPrincipal B.H reg hq orb
  obtain ⟨l,M,hm⟩ := cosetModel C j hi B
  exact ⟨k,Q,F,h,hp,ha,h₁,h₂,l,M,principalProductQuotient D h hm eq orb (coset_orbit j)⟩
end

set_option maxHeartbeats 700000 in
theorem realFlags : realType := by
  intro N m _ D O
  let := compact_rotations 2
  obtain ⟨B⟩ := torusModel O
  let q := Quotient.mk (relation N m)
  have eq : O.charts.bundle.proj = project ∘ q := O.charts.projection
  have orb (a b) : q a = q b ↔ ∃ g, O.charts.bundle.action.act a (rotations m g) = b := by
    simp only [q,Quotient.eq,O.charts.action]
    rfl
  obtain ⟨k,Q,F,h,hp,ha,h₁,h₂,l,M,hM⟩ := quotientBundle O.charts.groupModel
    O.charts.bundle (rotations m) rotations_injective B q project
    isQuotientMap_quotient_mk' eq orb
  refine ⟨PlaneFlags N m,inferInstance,⟨{
    rho := rotations m
    blocks := diagonal_apply
    dimQ := k
    model := Q
    groupModel := B
    principal := F
    action := ?_
    compatible := ⟨h₁,h₂⟩
    proj := project
    over := ?_
    fiberDim := l
    fiber := M
    bundle := hM
    planes := component
    pairs := ?_
    smooth := ?_
    sum := component_sum
    orthogonal := component_orthogonal }⟩⟩
  · intro a g
    rw [ha]
    exact O.charts.action a _
  · intro a
    rw [hp]; rfl
  · intro a i
    rw [hp]
    exact ⟨subframe a i,rfl,column_pair a i⟩
  · intro E P i
    apply h.descend
    exact smooth_block_plot O P i _ id (smoothId _)
end JointTopology.Bundles.FiniteSmooth
end
noncomputable section
namespace JointTopology.Bundles.FiniteSmooth
open Grass Frames SmoothGrass SmoothFrames SmoothManifolds.ModelData Topology
open Specs.Geo0702.Core.Principal
open SmoothManifolds.FreeProperSliceData SmoothManifolds.FreeProperQuotientData
open private smooth_comp smooth_to_open smooth_of_restrictions smooth_pair lieGroup_topological from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private SmoothManifolds.QuotientBundles.transportManifold from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles
variable {m N d n t : ℕ} {G H P X Y : Type} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace P] [TopologicalSpace X]
  [TopologicalSpace Y]
open FlagTower Bundle Module
open scoped Bundle
variable {V : VBundle ℂ X} {r k l : ℕ}

section
set_option backward.isDefEq.respectTransparency false

abbrev UnitaryGroup (r : ℕ) := isometryGroup ℂ r

def axis (i : Fin r) : Line ℂ (Std ℂ r) :=
  ⟨Submodule.span ℂ {Pi.single i 1},finrank_span_singleton
    (by intro e; simpa using congrFun e i)⟩

lemma axis_mem (i : Fin r) : (Pi.single i 1 : Std ℂ r) ∈ (axis i).val :=
  Submodule.subset_span (Set.mem_singleton _)

lemma map_axis {A : Type} [AddCommGroup A] [Module ℂ A]
    (e : Std ℂ r ≃ₗ[ℂ] A) (i : Fin r) :
    (mapLine e (axis i)).val = Submodule.span ℂ {e (Pi.single i 1)} := by
  simp [mapLine,axis,Submodule.map_span]

lemma line_of_mem {A : Type} [AddCommGroup A] [Module ℂ A] (a : Line ℂ A)
    {v : A} (hv : v ∈ a.val) (hn : v ≠ 0) : Submodule.span ℂ {v} = a.val := by
  let := Module.finite_of_finrank_pos (show 0 < finrank ℂ a.val by rw [a.property]; decide)
  exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    ((finrank_span_singleton hn).trans a.property.symm)

lemma mapLine_inj {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (e : A ≃ₗ[ℂ] B) : Function.Injective (mapLine e) := by
  intro x y h
  simpa [line_comp] using congrArg (mapLine e.symm) h

lemma pairing_axis (i : Fin r) (x : Std ℂ r) :
    pairing (Pi.single i 1) x = x i := by simp [pairing,Pi.single_apply]

lemma axis_ne (i : Fin r) : (Pi.single i 1 : Std ℂ r) ≠ 0 := by
  intro e; simpa using congrFun e i

def stabilizer (r k : ℕ) : Subgroup (UnitaryGroup r) where
  carrier := {u | ∀ i : Fin r, i.val < k → mapLine u.val (axis i) = axis i}
  one_mem' := fun i _ => line_id _
  mul_mem' := by
    intro u v hu hv i hi
    exact (line_comp v.val u.val (axis i)).symm.trans
      ((congrArg (mapLine u.val) (hv i hi)).trans (hu i hi))
  inv_mem' := by
    intro u hu i hi
    apply mapLine_inj u.val
    rw [line_comp, hu i hi]
    exact (show mapLine (u.val.symm.trans u.val) (axis i) = _ by simp)

lemma stabilizer_iff (u : UnitaryGroup r) :
    u ∈ stabilizer r k ↔ ∀ i : Fin r, i.val < k → u.val (Pi.single i 1) ∈ (axis i).val := by
  constructor
  · intro h i hi
    rw [← h i hi]
    exact ⟨_,axis_mem i,rfl⟩
  · intro h i hi
    apply Subtype.ext
    rw [map_axis]
    exact line_of_mem _ (h i hi) (by simp)

lemma stabilizer_closed (r k : ℕ) : IsClosed (stabilizer r k : Set (UnitaryGroup r)) := by
  change IsClosed {u : UnitaryGroup r | u ∈ stabilizer r k}
  simp only [stabilizer_iff,Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
  exact (axis i).val.closed_of_finiteDimensional.preimage
    (gl_eval continuous_subtype_val continuous_const)

variable (g : V.Metric)

def frameLines (h : k ≤ V.rank) (a : OrthoFrame V g) : Levels g k where
  base := a.val.base
  lines i := mapLine a.val.iso (axis (i.castLE h))
  allowed := by
    intro i v hv
    change v ∈ (mapLine a.val.iso (axis (i.castLE h))).val at hv
    rw [map_axis] at hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    let x := a.val.base
    let w := a.val.iso (Pi.single (i.castLE h) 1)
    let K : Submodule ℂ (V.E x) := {
      carrier := {z | g.inner x w z = 0}
      zero_mem' := by simpa using g.smul x w 0 0
      add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq,g.add] at *; rw [ha,hb,add_zero]
      smul_mem' := fun z _ hz => by simp only [Set.mem_ofPred_eq,g.smul] at *; rw [hz,mul_zero] }
    have le : initial (fun j : Fin k => mapLine a.val.iso (axis (j.castLE h))) i.val ≤ K := by
      apply iSup_le
      intro j
      apply iSup_le
      intro hj
      rw [map_axis,Submodule.span_le,Set.singleton_subset_iff]
      change g.inner _ (a.val.iso _) (a.val.iso _) = 0
      rw [a.property,pairing_axis,Pi.single_eq_of_ne]
      intro eq
      have := congrArg Fin.val eq
      simp only [Fin.val_castLE] at this
      omega
    intro z hz
    change g.inner x z (c • w) = 0
    rw [g.smul,swap g (le hz),mul_zero]

lemma frameLines_base (h : k ≤ V.rank) (a : OrthoFrame V g) :
    (frameLines g h a).base = a.val.base := rfl

lemma frameLines_act (h : k ≤ V.rank) (a : OrthoFrame V g) (u : UnitaryGroup V.rank) :
    frameLines g h a = frameLines g h (orthoRight V g a u) ↔ u ∈ stabilizer V.rank k := by
  constructor
  · intro e i hi
    let j : Fin k := ⟨i.val,hi⟩
    have eq : (frameLines g h a).lines = (frameLines g h (orthoRight V g a u)).lines := by
      simpa [frameLines,orthoRight,Frames.right] using e
    apply mapLine_inj a.val.iso
    rw [line_comp]
    exact (congrFun eq j).symm
  · intro hu
    refine same_stage g _ _ ?_ ?_
    · rfl
    intro i
    have he := congrArg (mapLine a.val.iso) (hu (i.castLE h) i.isLt)
    rw [line_comp] at he
    exact congrArg (fun l => (⟨a.val.base,l⟩ : Projective V)) he.symm

lemma frameLines_cont (h : k ≤ V.rank) (hb : Continuous (fun a : OrthoFrame V g => a.val.base)) :
    Continuous (frameLines g h) := by
  apply continuous_induced_rng.mpr
  apply hb.prodMk
  apply continuous_pi
  intro i
  apply chart_in V Projective.base (lineCoordinates V)
    (fun a : OrthoFrame V g => ⟨a.val.base,mapLine a.val.iso (axis (i.castLE h))⟩) hb
  intro e he
  have hd := chart_out V Frame.base (matrix V) e
  have hc : Continuous (fun a : {a : Frame V // a.base ∈ e.baseSet} => frameCoordinates V e a.val a.property) := by
    exact continuous_induced_rng.mpr hd.snd
  let f : {a : OrthoFrame V g // a.val.base ∈ e.baseSet} →
      {a : Frame V // a.base ∈ e.baseSet} := fun a => ⟨a.val.val,a.property⟩
  have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  simp only [lineCoordinates,line_comp]
  exact (actions ℂ V.rank).1.1.comp ((hc.comp hf).prodMk (continuous_const (y := axis (i.castLE h))))

lemma norm_bound (v : Std ℂ r) (i : Fin r) : ‖v i‖ ^ 2 ≤ (pairing v v).re := by
  have h (a : ℂ) : (star a * a).re = ‖a‖ ^ 2 := by
    rw [mul_comm,← Complex.normSq_eq_norm_sq]
    exact congrArg Complex.re (Complex.mul_conj a)
  simp only [pairing,Complex.re_sum,h]
  exact Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)

def unitaryOfPairing (A : Matrix (Fin r) (Fin r) ℂ)
    (h : ∀ v w, pairing (A.mulVec v) (A.mulVec w) = pairing v w) : UnitaryGroup r := by
  have hi : Function.Injective (Matrix.toLin' A) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    funext i
    have e := (h v v).symm
    rw [Matrix.toLin'_apply] at hv
    rw [hv,show pairing (0 : Std ℂ r) 0 = 0 by simp [pairing]] at e
    have z := norm_bound v i
    rw [e,Complex.zero_re] at z
    exact norm_eq_zero.mp (by nlinarith)
  exact ⟨LinearEquiv.ofBijective (Matrix.toLin' A) ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩,h⟩

lemma compact_unitary (r : ℕ) : CompactSpace (UnitaryGroup r) := by
  let f := fun u : UnitaryGroup r => LinearMap.toMatrix' u.val.toLinearMap
  have ht : IsInducing f :=
    (show IsInducing (fun g : GeneralLinear ℂ r => LinearMap.toMatrix' g.toLinearMap)
      from ⟨rfl⟩).comp IsInducing.subtypeVal
  rw [← isCompact_univ_iff,ht.isCompact_iff,Set.image_univ]
  have box : IsCompact {A : Matrix (Fin r) (Fin r) ℂ |
      ∀ i j, A i j ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  apply box.of_isClosed_subset
  · have eq : Set.range f = {A : Matrix (Fin r) (Fin r) ℂ | ∀ v w,
        pairing (A.mulVec v) (A.mulVec w) = pairing v w} := by
      ext A
      constructor
      · rintro ⟨u,rfl⟩ v w
        simp only [f,LinearMap.toMatrix'_mulVec]
        exact u.property _ _
      · intro h
        exact ⟨unitaryOfPairing A h,LinearMap.toMatrix'_toLin' A⟩
    rw [eq]
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun v => isClosed_iInter fun w => isClosed_eq ?_ continuous_const
    unfold pairing
    have c (x : Std ℂ r) (i : Fin r) :
        Continuous (fun A : Matrix (Fin r) (Fin r) ℂ => A.mulVec x i) :=
      (continuous_apply (A := fun _ : Fin r => ℂ) i).comp
        (continuous_id.matrix_mulVec continuous_const)
    exact continuous_finsetSum _ fun i _ => (c v i).star.mul (c w i)
  · rintro _ ⟨a,rfl⟩ i j
    let v : Std ℂ r := Pi.single j 1
    rw [Metric.mem_closedBall,dist_zero_right]
    have h := norm_bound (a.val v) i
    rw [a.property,pairing_axis] at h
    simp only [v,Pi.single_eq_same,Complex.one_re] at h
    change ‖a.val (Pi.single j 1) i‖ ≤ 1
    nlinarith

end

section

open Filter
open scoped Topology
lemma stageT2 [T2Space X] (g : V.Metric) (k : ℕ) : T2Space (Levels g k) := by
  classical
  apply t2_iff_nhds.mpr
  intro a b h
  have aux {Z : Type} [TopologicalSpace Z] [T2Space Z] (f : Levels g k → Z)
      (ha : ContinuousAt f a) (hb : ContinuousAt f b) : f a = f b :=
    tendsto_nhds_unique (ha.tendsto.mono_left (inf_le_left : 𝓝 a ⊓ 𝓝 b ≤ _))
      (hb.tendsto.mono_left inf_le_right)
  have c : Continuous (fun z : Levels g k => z.base) := (stageCoords g).fst
  have e := aux Stage.base c.continuousAt c.continuousAt
  let t := trivializationAt V.F V.E a.base
  have ha : a.base ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hb : b.base ∈ t.baseSet := e ▸ ha
  let p := fun z : Levels g k => (ContinuousMap.id X) z.base
  let U := p ⁻¹' t.baseSet
  have ho : IsOpen U := t.open_baseSet.preimage c
  have eq (i : Fin k) (v : Std ℂ V.rank) :
      coordProj g (p := fun z : U => p z.val) (orthoFrame g p t)
        (fun z => (z.val.lines i).val) ⟨a,ha⟩ v =
      coordProj g (p := fun z : U => p z.val) (orthoFrame g p t)
        (fun z => (z.val.lines i).val) ⟨b,hb⟩ v := by
    let f := fun z : U => coordProj g (p := fun z : U => p z.val) (orthoFrame g p t)
        (fun y => (y.val.lines i).val) z v
    have hc : Continuous f := lineGood (f := ContinuousMap.id X) g i t v
    let F := fun z : Levels g k => if hz : z ∈ U then f ⟨z,hz⟩ else 0
    have atU (z : Levels g k) (hz : z ∈ U) : ContinuousAt F z := by
      apply (ho.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z,hz⟩)).mp
      simpa only [F,Function.comp_def,dite_eq_left (Subtype.property _),Subtype.coe_eta] using
        (hc.continuousAt (x := ⟨z,hz⟩))
    simpa only [F,dite_eq_left (show a ∈ U from ha),dite_eq_left (show b ∈ U from hb)] using
      aux F (atU a ha) (atU b hb)
  clear aux h
  revert eq
  cases a with | mk x L hl =>
  cases b with | mk y R hr =>
  change x = y at e
  subst y
  intro eq
  suffices L = R by subst R; rfl
  funext i
  let C := (gs_chart V t g).choose ⟨x,ha⟩
  have same (v : V.E ((ContinuousMap.id X) x)) : FlagTower.proj g (L i).val v = FlagTower.proj g (R i).val v := by
    obtain ⟨w,rfl⟩ := C.surjective v
    exact C.symm.injective (eq i w)
  apply Subtype.ext
  apply le_antisymm
  · intro v hv
    rw [← fixP g (L i).val hv,same]
    exact (parts g _ _).1
  · intro v hv
    rw [← fixP g (R i).val hv,← same]
    exact (parts g _ _).1

lemma compactFiberQuotient [T2Space X] [LocallyCompactSpace X] [CompactSpace G]
    [T2Space Y] (D : PrincipalBundle G X P) {p : Y → X} (hp : Continuous p)
    {q : P → Y} (hq : Continuous q) (sur : Function.Surjective q)
    (e : D.proj = p ∘ q) : IsQuotientMap q := by
  suffices IsClosedMap q from this.isQuotientMap hq sur
  intro C hc
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨c,_,hcy⟩ := D.covers (p y)
  obtain ⟨K,hK,hu,hcK⟩ := local_compact_nhds (c.isOpen_baseSet.mem_nhds hcy)
  have hK' : IsCompact ((Subtype.val : c.baseSet → X) ⁻¹' K) := by
    rw [IsInducing.subtypeVal.isCompact_iff,Set.image_preimage_eq_inter_range,
      Subtype.range_coe, Set.inter_eq_self_of_subset_left hu]
    exact hcK
  have hP : IsCompact (D.proj ⁻¹' K) := by
    have h := ((hK'.prod (isCompact_univ (X := G))).image
      c.trivialization.symm.continuous).image continuous_subtype_val
    convert h using 1
    ext z
    constructor
    · intro hz
      let a : D.proj ⁻¹' c.baseSet := ⟨z,hu hz⟩
      exact ⟨a,⟨c.trivialization a,⟨by
        change (c.trivialization a).1.val ∈ K; rw [c.over_base]; exact hz,Set.mem_univ _⟩,
        c.trivialization.symm_apply_apply a⟩,rfl⟩
    · rintro ⟨a,⟨v,hv,rfl⟩,rfl⟩
      rw [Set.mem_preimage,← c.over_base,c.trivialization.apply_symm_apply]
      exact hv.1
  have hf := ((hP.inter_right hc).image hq).isClosed
  have hy' : y ∈ (q '' (D.proj ⁻¹' K ∩ C))ᶜ := fun ⟨a,ha,eq⟩ => hy ⟨a,ha.2,eq⟩
  apply mem_of_superset (inter_mem (show p ⁻¹' K ∈ 𝓝 y from hp.continuousAt hK) (hf.isOpen_compl.mem_nhds hy'))
  rintro _ ⟨hz,hz'⟩ ⟨a,ha,rfl⟩
  exact hz' ⟨a,⟨by rw [e];exact hz,ha⟩,rfl⟩

end

section

open SmoothManifolds.FrameData SmoothManifolds.BundleData
open scoped ContDiff
open Projective

lemma smoothLinear {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ A]
    {S : Manifold d .euclidean X} {f : X → A}
    (h : SmoothOnBase S f Set.univ) (l : A →ₗ[ℝ] B) :
    SmoothOnBase S (fun x => l (f x)) Set.univ :=
  fun x hx => VectorSmoothAt.postcomp (h x hx) l.toContinuousLinearMap.contDiff

lemma smoothCoord {S : Manifold d .euclidean X} {f : X → Std ℂ r}
    (h : SmoothOnBase S f Set.univ) (i : Fin r) :
    SmoothOnBase S (fun x => f x i) Set.univ :=
  smoothLinear h (LinearMap.proj i)

lemma smoothLine (P : Projective.Geometry ℂ l t) (S : Manifold n .euclidean X)
    (v : X → NZ ℂ l) (hv : SmoothOnBase S (fun x => (v x).val) Set.univ) :
    IsSmooth S P.model (fun x => line (v x)) := by
  let A := fun x => Matrix.of (fun i (_ : Fin 1) => (v x).val i)
  have mul (x) (w : Std ℂ 1) : (A x).mulVec w = w 0 • (v x).val := by
    funext i
    simp [A,Matrix.mulVec,dotProduct,mul_comm]
  have inj (x) : Function.Injective (A x).mulVec := by
    intro y z e
    rw [mul,mul] at e
    have eq := smul_left_injective ℂ (v x).property e
    funext i
    rw [Subsingleton.elim i 0,eq]
  let D := ordinaryGeometry ℂ (l+1) 1
  obtain ⟨f,hf,he⟩ := D.image S A (fun i _ => smoothCoord hv i) inj
  have eq (x) : f x = line (v x) := by
    apply line_ext
    rw [he,line_span]
    ext z
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      exact ⟨w 0,by rw [← pad_smul,← mul]; rfl⟩
    · rintro ⟨b,rfl⟩
      exact ⟨_,⟨fun _ => b,rfl⟩,by rw [← pad_smul,← mul x (fun _ => b)];rfl⟩
  rw [show (fun x => line (v x)) = f from (funext eq).symm]
  exact smooth_comp (g := id) hf (projectiveCompatible P D).2.1

def completeMatrix (i : Fin (l+1)) (v : Std ℂ (l+1)) : Mat ℂ (l+1) (l+1) :=
  Matrix.of fun a j => Fin.cases (v a) (fun b => if i.succAbove b = a then 1 else 0) j

lemma complete_inj (i : Fin (l+1)) (v : Std ℂ (l+1)) (h : v i = 1) :
    Function.Injective (completeMatrix i v).mulVec := by
  have zero (x) : (completeMatrix i v).mulVec x i = x 0 := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,completeMatrix,h,Fin.succAbove_ne]
  have succ (x) (j : Fin l) :
      (completeMatrix i v).mulVec x (i.succAbove j) = v (i.succAbove j) * x 0 + x j.succ := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,completeMatrix,Fin.succAbove_right_injective.eq_iff]
  intro x y e
  have h₀ := (zero x).symm.trans ((congrFun e i).trans (zero y))
  funext a
  induction a using Fin.cases with
  | zero => exact h₀
  | succ a =>
    have ee := congrFun e (i.succAbove a)
    rwa [succ,succ,h₀,add_right_inj] at ee

lemma firstFlag (u : Fin (l+1) → Std ℂ r) :
    flagSpace u 1 = Submodule.span ℂ {u 0} := by
  apply congrArg (Submodule.span ℂ)
  ext v
  constructor
  · rintro ⟨i,hi,rfl⟩
    have : i = 0 := Fin.ext (show i.val = 0 by omega)
    rw [this]; rfl
  · rintro (rfl : v = u 0)
    exact ⟨0,by simp,rfl⟩

lemma unitarySections (P : Projective.Geometry ℂ l t) (p : Lines ℂ l) :
    ∃ (U : Set (Lines ℂ l)) (ho : IsOpen U) (s : U → UnitaryGroup (l+1)), p ∈ U ∧
    (∀ v, SmoothOnBase (openManifold P.model U ho) (fun z => (s z).val v) Set.univ) ∧
    ∀ z, Submodule.span ℂ {(s z).val (Pi.single 0 1)} =
      Submodule.span ℂ {(rep z.val).val} := by
  obtain ⟨i,hi⟩ := P.covers p
  let c := P.chart i
  let U := c.source
  let M := openManifold P.model U c.open_source
  let v : U → NZ ℂ l := fun z => Projective.insert i (P.coords.symm (c z.val).val)
  have hv (a) : SmoothOnBase M (fun z => (v z).val a) Set.univ := by
    intro z _
    have hc : VectorSmoothAt P.model.smoothStructure.val (fun y => (c y).val) z.val := by
      refine ⟨continuous_subtype_val.continuousAt.comp (c.continuousAt z.property),?_⟩
      intro b hb hpb
      exact SmoothManifolds.chartContDiffAt_of_compatible
        (P.model.smoothStructure.property.1.2 b hb c (P.smooth i)) hpb z.property
    have hs := VectorSmoothAt.comp (g := Subtype.val) P.model.smoothStructure.property.1.1
      hc (smoothIncl P.model c.open_source z)
    exact (hs.postcomp P.coords.symm.contDiff).postcomp ((insert_smooth (K := ℂ) i a).restrict_scalars ℝ)
  let A := fun z => completeMatrix i (v z).val
  have ha (a j) : SmoothOnBase M (fun z => A z a j) Set.univ := by
    induction j using Fin.cases with
    | zero => exact hv a
    | succ b => exact fun z _ => VectorSmoothAt.const _ (if i.succAbove b = a then 1 else 0) z
  obtain ⟨b,hb,_,hf⟩ := smooth_flag M A ha (fun z => complete_inj i _ (insert_i _ _))
  let s := fun z => unitaryOfPairing (entries (b z)) (entries_pair (b z))
  refine ⟨U,c.open_source,s,hi,?_,?_⟩
  · intro w z hz
    apply VectorSmoothAt.pi
    intro j
    exact smooth_mulVec M (entries ∘ b) hb (fun _ => w)
      (fun x _ => VectorSmoothAt.const _ w x) j z hz
  · intro z
    have hz : z.val ∈ domain i := (P.source i) ▸ z.property
    have eq : line (v z) = z.val := by
      have e : P.coords.symm (c z.val).val = affine i z.val := by
        obtain ⟨w,hw,hne⟩ := hz
        unfold c
        rw [P.formula i _ _ hw hne,P.coords.symm_apply_apply]
        exact funext fun j => (affine_formula i _ w hw hne (i.succAbove j)).symm
      unfold v
      rw [e]
      exact insert_affine i _ hz
    have fe := hf z 1
    rw [firstFlag,firstFlag] at fe
    change Submodule.span ℂ {(entries (b z)).mulVec (Pi.single 0 1)} = _
    rw [Matrix.mulVec_single_one,fe]
    have e := congrArg Grass.Plane.space (eq.trans (line_rep z.val).symm)
    rw [line_span,line_span,pad_span_eq] at e
    exact (Submodule.span_singleton_eq_span_singleton).mpr (by
      obtain ⟨a,ha⟩ := e
      exact ⟨a⁻¹,by change a⁻¹ • (v z).val = _; rw [← ha,inv_smul_smul]⟩)

end

section

open SmoothManifolds.FrameData SmoothManifolds.BundleData
open Projective

def frontPart (k l : ℕ) (v : Std ℂ (k+l)) : Std ℂ k := fun i => v (Fin.castAdd l i)
def backPart (k l : ℕ) : Std ℂ (k+l) →ₗ[ℂ] Std ℂ l :=
  { toFun := fun x j => x (Fin.natAdd k j)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma splitPair (v w : Std ℂ (k+l)) :
    pairing v w = pairing (frontPart k l v) (frontPart k l w) +
      pairing (backPart k l v) (backPart k l w) := by
  unfold pairing
  rw [Fin.sum_univ_add];rfl

def extendLinear (k : ℕ) (u : UnitaryGroup l) : Std ℂ (k+l) →ₗ[ℂ] Std ℂ (k+l) where
  toFun v := Fin.append (frontPart k l v) (u.val (backPart k l v))
  map_add' v w := by
    funext i
    induction i using Fin.addCases <;> simp [frontPart]
  map_smul' c v := by
    funext i
    induction i using Fin.addCases <;> simp [frontPart]

lemma front_extend (u : UnitaryGroup l) (v : Std ℂ (k+l)) :
    frontPart k l (extendLinear k u v) = frontPart k l v := funext fun i => Fin.append_left _ _ i

lemma back_extend (u : UnitaryGroup l) (v : Std ℂ (k+l)) :
    backPart k l (extendLinear k u v) = u.val (backPart k l v) :=
  funext fun i => Fin.append_right _ _ i

lemma split_ext {v w : Std ℂ (k+l)} (h : frontPart k l v = frontPart k l w)
    (e : backPart k l v = backPart k l w) : v = w :=
  funext (Fin.addCases (fun i => congrFun h i) (fun j => congrFun e j))

def extendUnitary (k : ℕ) (u : UnitaryGroup l) : UnitaryGroup (k+l) := by
  have inj : Function.Injective (extendLinear k u) := by
    intro v w e
    apply split_ext (k := k) (l := l)
    · rw [← front_extend u v,e,front_extend]
    · apply u.val.injective
      rw [← back_extend u v,e,back_extend]
  refine ⟨LinearEquiv.ofBijective _ ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,?_⟩
  intro v w
  change pairing (extendLinear k u v) (extendLinear k u w) = _
  rw [splitPair,front_extend,front_extend,back_extend,back_extend,u.property,← splitPair]

lemma back_zero {v : Std ℂ (k+l)} (h : ∀ i : Fin l, v (Fin.natAdd k i) = 0) :
    backPart k l v = 0 := funext h

def extendTail (k : ℕ) (u : UnitaryGroup l) : stabilizer (k+l) k := by
  refine ⟨extendUnitary k u, (stabilizer_iff _).mpr ?_⟩
  intro i hi
  let v : Std ℂ (k+l) := Pi.single i 1
  have e : backPart k l v = 0 := by
    apply back_zero
    intro j
    exact Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega) _
  have eq : extendLinear k u v = v :=
    split_ext (front_extend u v) (by rw [back_extend,e,map_zero])
  change extendLinear k u v ∈ _
  rw [eq]; exact axis_mem _

lemma extendTail_smooth {S : Manifold n .euclidean X} {u : X → UnitaryGroup l}
    (hu : ∀ v, SmoothOnBase S (fun x => (u x).val v) Set.univ) (v : Std ℂ (k+l)) :
    SmoothOnBase S (fun x => (extendTail k (u x)).val.val v) Set.univ := by
  intro x hx
  apply VectorSmoothAt.pi
  intro i
  change VectorSmoothAt _ (fun y => Fin.append (frontPart k l v)
    ((u y).val (backPart k l v)) i) _
  induction i using Fin.addCases with
  | left a => simp only [Fin.append_left]; exact VectorSmoothAt.const _ _ _
  | right a => simp only [Fin.append_right]; exact smoothCoord (hu _) a x hx

lemma next_vanish (u : stabilizer r k) (i : Fin r) (hi : i.val = k) (j : Fin r)
    (hj : j.val < k) : u.val.val (Pi.single i 1) j = 0 := by
  have h := (stabilizer_iff _).mp ((stabilizer r k).inv_mem u.property) j hj
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  have he : u.val.val (c • Pi.single j 1) = Pi.single j 1 := by
    rw [hc]; exact u.val.val.apply_symm_apply _
  rw [← pairing_axis j (u.val.val (Pi.single i 1)),← he,u.val.property]
  have ne : i ≠ j := by intro e; subst i; omega
  simp [pairing,Pi.single_apply,ne]

def nextVector (u : stabilizer (k+(l+1)) k) : Std ℂ (k+(l+1)) :=
  u.val.val (Pi.single (Fin.natAdd k (0 : Fin (l+1))) 1)

lemma next_front (u : stabilizer (k+(l+1)) k) : frontPart k (l+1) (nextVector u) = 0 :=
  funext fun j => next_vanish u _ (by simp) _ j.isLt

def nextBack (u : stabilizer (k+(l+1)) k) : NZ ℂ l :=
  ⟨backPart k (l+1) (nextVector u),by
    intro h
    have e : nextVector u = 0 := split_ext (k := k) (l := l+1) (next_front u)
      (h.trans (map_zero _).symm)
    exact axis_ne _ (u.val.val.injective (e.trans (map_zero _).symm))⟩

lemma nextBack_extend (u : UnitaryGroup (l+1)) :
    (nextBack (extendTail k u)).val = u.val (Pi.single 0 1) := by
  change backPart _ _ (extendLinear k u (Pi.single (Fin.natAdd k 0) 1)) = _
  rw [back_extend]
  congr 1
  funext i
  change (Pi.single (Fin.natAdd k (0 : Fin (l+1))) 1 : Std ℂ _) (Fin.natAdd k i) = _
  simp [Pi.single_apply]

lemma nextBack_eq (u v : stabilizer (k+(l+1)) k) :
    line (nextBack u) = line (nextBack v) ↔
      Submodule.span ℂ {nextVector u} = Submodule.span ℂ {nextVector v} := by
  rw [line_eq,eq_comm (a := Submodule.span ℂ {nextVector u}),
    Submodule.span_singleton_eq_span_singleton]
  refine exists_congr fun a => ⟨fun h => ?_,fun h => ?_⟩
  · apply split_ext (k := k) (l := l+1)
    · funext i
      exact (congrArg (a.val • ·) (congrFun (next_front v) i)).trans
        ((smul_zero _).trans (congrFun (next_front u) i).symm)
    · change backPart _ _ (a.val • nextVector v) = _
      rw [map_smul]; exact h
  · exact (map_smul (backPart k (l+1)) a.val (nextVector v)).symm.trans
      (congrArg (backPart k (l+1)) h)

end

section

open Projective
abbrev subrep (r k : ℕ) :=
  (isometryGroup ℂ r).subtype.comp (stabilizer r k).subtype

lemma projectiveSpan {x y : NZ ℂ l} :
    line x = line y ↔ Submodule.span ℂ {x.val} = Submodule.span ℂ {y.val} := by
  rw [line_eq,eq_comm (a := Submodule.span ℂ {x.val}), Submodule.span_singleton_eq_span_singleton]

lemma stepCoord (e : r = k + (l+1)) (i : Fin r) (hi : i.val = k)
    (C : MatrixModel (subrep r k)) (P : Projective.Geometry ℂ l t) :
    ∃ p : stabilizer r k → Lines ℂ l, SplitMap C.L P.model p ∧
      ∀ a b, p a = p b ↔ mapLine a.val.val (axis i) = mapLine b.val.val (axis i) := by
  subst r
  have ei : i = Fin.natAdd k (0 : Fin (l+1)) := Fin.ext (by simp [hi])
  subst i
  refine ⟨fun a => line (nextBack a),⟨?_,?_⟩,?_⟩
  · apply smoothLine
    exact smoothLinear ((C.test C.L id).mp (smoothId _) (Pi.single (Fin.natAdd k 0) 1))
      ((backPart k (l+1)).restrictScalars ℝ)
  · intro x
    obtain ⟨U,ho,s,hx,hs,he⟩ := unitarySections P x
    refine ⟨U,ho,fun z => extendTail k (s z),hx,(C.test _ _).mpr
      (fun v => extendTail_smooth hs v),?_⟩
    intro z
    apply Eq.trans _ (line_rep z.val)
    rw [projectiveSpan,nextBack_extend]
    exact he z
  · intro a b
    rw [nextBack_eq,Subtype.ext_iff,map_axis,map_axis];rfl

lemma reachAxis (e : r = k + (l+1)) (i : Fin r) (hi : i.val = k)
    (w : Std ℂ r) (hw : w ≠ 0) (hz : ∀ j : Fin r, j.val < k → w j = 0) :
    ∃ a : stabilizer r k, (mapLine a.val.val (axis i)).val = Submodule.span ℂ {w} := by
  subst r
  have ei : i = Fin.natAdd k (0 : Fin (l+1)) := Fin.ext (by simp [hi])
  subst i
  have hf : frontPart k (l+1) w = 0 := funext fun j => hz _ j.isLt
  let v : NZ ℂ l := ⟨backPart k (l+1) w,fun h => hw (split_ext (k := k) (l := l+1)
    hf (h.trans (map_zero _).symm))⟩
  obtain ⟨P,_⟩ := exists_complexGeometry l
  obtain ⟨U,_,s,hx,_,he⟩ := unitarySections P (line v)
  let x : U := ⟨line v,hx⟩
  let a := extendTail k (s x)
  have eq : Submodule.span ℂ {(nextBack a).val} = Submodule.span ℂ {v.val} := by
    rw [show a = extendTail k (s x) from rfl,nextBack_extend,he x]
    exact projectiveSpan.mp (line_rep (line v))
  refine ⟨a,?_⟩
  rw [map_axis,eq_comm,Submodule.span_singleton_eq_span_singleton]
  rw [eq_comm,Submodule.span_singleton_eq_span_singleton] at eq
  obtain ⟨c,hc⟩ := eq
  refine ⟨c,?_⟩
  change c.val • w = nextVector a
  apply split_ext (k := k) (l := l+1)
  · funext j
    exact (congrArg (c.val • ·) (congrFun hf j)).trans
      ((smul_zero _).trans (congrFun (next_front a) j).symm)
  · rw [map_smul]; exact hc

def stepInclusion (r k : ℕ) : stabilizer r (k+1) →* stabilizer r k :=
  Subgroup.inclusion (fun _ hu i hi => hu i (Nat.lt_succ_of_lt hi))

lemma stepOrbit (i : Fin r) (hi : i.val = k) (a b : stabilizer r k) :
    mapLine a.val.val (axis i) = mapLine b.val.val (axis i) ↔
      ∃ u, a * stepInclusion r k u = b := by
  constructor
  · intro h
    let g := a⁻¹*b
    have hg : g.val ∈ stabilizer r (k+1) := by
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|he
      · exact g.property j hlt
      · have : j = i := Fin.ext (he.trans hi.symm)
        subst j
        change mapLine (b.val.val.trans a.val.val.symm) (axis i) = _
        rw [← line_comp,← h,line_comp,LinearEquiv.self_trans_symm,line_id]
    exact ⟨⟨_,hg⟩,mul_inv_cancel_left a b⟩
  · rintro ⟨u,rfl⟩
    change _ = mapLine (u.val.val.trans a.val.val) _
    rw [← line_comp,u.property i (by omega)]

end

section

section StageSurjection
variable (g : V.Metric)

lemma frame_truncate (h : k+1 ≤ V.rank) (a : OrthoFrame V g) :
    truncate g (frameLines g h a) = frameLines g (Nat.le_of_succ_le h) a := rfl

lemma extend_frame (h : k+1 ≤ V.rank) (a : OrthoFrame V g)
    (L : Line ℂ (V.E a.val.base))
    (hL : L.val ≤ perp g _ (initial (frameLines g (Nat.le_of_succ_le h) a).lines k)) :
    ∃ u : stabilizer V.rank k, mapLine (u.val.val.trans a.val.iso) (axis ⟨k,h⟩) = L := by
  have hn : L.val ≠ ⊥ := fun e => by
    have hh := L.property
    rw [e,finrank_bot] at hh
    exact Nat.zero_ne_one hh
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨w,rfl⟩ := a.val.iso.surjective v
  have hzero (j : Fin V.rank) (hj : j.val < k) : w j = 0 := by
    have hm : a.val.iso (Pi.single j 1) ∈
        initial (frameLines g (Nat.le_of_succ_le h) a).lines k := by
      let j' : Fin k := ⟨j.val,hj⟩
      let F := (frameLines g (Nat.le_of_succ_le h) a).lines
      have le : (F j').val ≤ initial F k := le_iSup₂_of_le j' hj le_rfl
      exact le ⟨_,axis_mem j,rfl⟩
    exact (pairing_axis j w).symm.trans ((a.property _ _).symm.trans (hL hv _ hm))
  have hw : w ≠ 0 := fun e => hne (by rw [e,map_zero])
  obtain ⟨u,hu⟩ := reachAxis (r := V.rank) (k := k) (l := V.rank-(k+1)) (by omega) ⟨k,h⟩ rfl w hw hzero
  refine ⟨u,Subtype.ext ?_⟩
  rw [← line_comp]
  change (mapLine u.val.val _).val.map a.val.iso.toLinearMap = _
  rw [hu,Submodule.map_span,Set.image_singleton]
  exact line_of_mem _ hv hne

lemma nextExt (a b : Next g (ContinuousMap.id X) k) (e : a.prev = b.prev)
    (l : HEq a.line b.line) : a = b := by
  cases a; cases b; simp_all

lemma frameLines_surj (hb : Function.Surjective (fun a : OrthoFrame V g => a.val.base))
    (k : ℕ) (h : k ≤ V.rank) : Function.Surjective (frameLines g h) := by
  induction k with
  | zero =>
    intro z
    obtain ⟨a,ha⟩ := hb z.base
    exact ⟨a,same_stage g _ _ ha (fun i => Fin.elim0 i)⟩
  | succ k ih =>
    let e := successor g (ContinuousMap.id X) k
    suffices Function.Surjective (e ∘ frameLines g h) by
      intro z
      obtain ⟨a,ha⟩ := this (e z)
      exact ⟨a,e.injective ha⟩
    rintro ⟨z,L,hm⟩
    obtain ⟨a,rfl⟩ := ih (Nat.le_of_succ_le h) z
    obtain ⟨u,hu⟩ := extend_frame g h a L hm
    let b := orthoRight V g a u.val
    refine ⟨b,?_⟩
    exact nextExt g _ _ ((frameLines_act g _ a u.val).mpr u.property).symm (heq_of_eq hu)
end StageSurjection

end

section

section Layers
variable {S : Manifold n .euclidean X} {g : V.Metric}
  {C : MatrixModel (isometryGroup ℂ V.rank).subtype}

structure FrameGeometry (A : Lift S V) (g : V.Metric) (C : MatrixModel (isometryGroup ℂ V.rank).subtype) where
  bundle : Principal C S (OrthoFrame V g)
  proj : bundle.proj = fun a => a.val.base
  act : bundle.action.act = orthoRight V g
  columns : ∀ v, Plot A bundle.totalManifold (fun a => ⟨a.val.base,a.val.iso v⟩)

lemma frameGeometry (A : Lift S V) (hg : SmoothFrames.Regular A (some g))
    (C : MatrixModel (isometryGroup ℂ V.rank).subtype) :
    Nonempty (FrameGeometry A g C) := by
  obtain ⟨D,hp,ha,J,hJ,he⟩ := (SmoothFrames.tautological ℂ A).2 g hg C
  refine ⟨D,hp,ha,fun v => ?_⟩
  have h := (hJ.2 D.totalManifold id).1.mp (smoothId _) v
  simp only [id_eq,he] at h
  exact h

def subModel {r : ℕ} (B : MatrixModel (isometryGroup ℂ r).subtype) (k : ℕ) :
    MatrixModel (subrep r k) :=
  (closedModel B (stabilizer r k).subtype
    (stabilizer_closed r k).isClosedEmbedding_subtypeVal).some

variable {A : Lift S V} (D : FrameGeometry A g C)

lemma FrameGeometry.split : SplitMap D.bundle.totalManifold S D.bundle.proj := by
  refine ⟨D.bundle.smooth_proj,fun x => ?_⟩
  obtain ⟨c,hc,hx⟩ := D.bundle.covers x
  exact ⟨_,c.isOpen_baseSet,c.section,hx,
    Geo0702.Holonomy.Induced.smooth_chart_section D.bundle ⟨c,hc⟩ _ _ rfl,c.section_proj⟩

lemma FrameGeometry.orbit (h : k ≤ V.rank) (a b : OrthoFrame V g) :
    frameLines g h a = frameLines g h b ↔
      ∃ u : stabilizer V.rank k, D.bundle.action.act a u.val = b := by
  constructor
  · intro e
    have eq : D.bundle.proj a = D.bundle.proj b := by
      rw [D.proj];exact congrArg Stage.base e
    obtain ⟨u,hu,_⟩ := API.uniqueAction D.bundle.toPrincipalBundle a b eq
    refine ⟨⟨u,(frameLines_act g h a u).mp ?_⟩,hu⟩
    rw [D.act] at hu
    rw [hu];exact e
  · rintro ⟨u,rfl⟩
    rw [D.act]
    exact (frameLines_act g h a u.val).mpr u.property

structure Layer (h : k ≤ V.rank) where
  dim : ℕ
  model : Manifold dim .euclidean (Levels g k)
  principal : Principal (subModel C k) model (OrthoFrame V g)
  split : SplitMap D.bundle.totalManifold model (frameLines g h)
  proj : principal.proj = frameLines g h
  act : principal.action = restrictAction D.bundle.action (stabilizer V.rank k).subtype
  compatible : IsSmooth principal.totalManifold D.bundle.totalManifold id ∧
    IsSmooth D.bundle.totalManifold principal.totalManifold id

lemma layerExists (h : k ≤ V.rank) : Nonempty (Layer D h) := by
  let := S.topologicalManifold.hausdorff
  let := SmoothManifolds.TopologicalManifold.locallyCompactSpace S.topologicalManifold
  let := compact_unitary V.rank
  let := stageT2 g k
  let : CompactSpace (stabilizer V.rank k) :=
    isCompact_iff_compactSpace.mp (stabilizer_closed _ _).isCompact
  have hb := D.split.surjective
  have hc := D.bundle.continuous_proj
  rw [D.proj] at hb hc
  have hq := compactFiberQuotient D.bundle.toPrincipalBundle
    (p := Stage.base) (stageCoords g).fst (frameLines_cont g h hc)
    (frameLines_surj g hb k h) D.proj
  have reg := restrictedRegular C (principalRegular D.bundle) (stabilizer V.rank k).subtype
    Subtype.val_injective (subModel C k)
  obtain ⟨l,Q,F,hF,hp,ha,h₁,h₂⟩ :=
    compactPrincipal (subModel C k).H reg hq (D.orbit h)
  exact ⟨l,Q,F,hF,hp,ha,h₁,h₂⟩

lemma layerStep (h : k+1 ≤ V.rank) (B : Layer D (Nat.le_of_succ_le h)) (E : Layer D h)
    {d : ℕ} (P : Projective.Geometry ℂ (V.rank-(k+1)) d) :
    LocallyProduct B.model E.model P.model (truncate g) := by
  let i : Fin V.rank := ⟨k,h⟩
  obtain ⟨p,hp,he⟩ := stepCoord (r := V.rank) (k := k)
    (by omega) i rfl (subModel C k) P
  have split : SplitMap B.principal.totalManifold E.model (frameLines g h) := by
    refine ⟨smooth_comp (f := id) (g := frameLines g h) B.compatible.1 E.split.smooth,?_⟩
    intro z
    obtain ⟨U,ho,s,hz,hs,eq⟩ := E.split.sections z
    exact ⟨U,ho,s,hz,smooth_comp (g := id) hs B.compatible.2,eq⟩
  apply principalProductQuotient (j := stepInclusion V.rank k) B.principal split hp
  · exact B.proj
  · intro a b
    rw [B.act]
    exact D.orbit h a b
  · intro a b
    exact (he a b).trans (stepOrbit i rfl a b)
end Layers

end

section

open private openChart_mem from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

lemma smoothOnOpen {S : Manifold n .euclidean X} {T : Manifold t .euclidean Y}
    {U : Set X} (ho : IsOpen U) (f : X → Y)
    (h : IsSmooth (openManifold S U ho) T (fun z => f z.val)) :
    SmoothManifolds.MapData.ManifoldSmoothOn S.smoothStructure.val T.smoothStructure.val f U := by
  intro p hp
  let z : U := ⟨p,hp⟩
  have hs := h z
  refine ⟨ho.isOpenEmbedding_subtypeVal.continuousAt_iff.mp hs.1,?_⟩
  intro c hc e he hpc hpe
  have hex := hs.2 _ (openChart_mem ho z c hc) e he
    (by simpa only [OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage] using hpc) hpe
  exact (SmoothManifolds.localCoordinateExtension_open_subtype_iff ho
    (fun y => (c y).val) (fun y => (e (f y)).val) z).mp hex

section Assemble
variable {S : Manifold n .euclidean X} {g : V.Metric} {A : Lift S V}
    {C : MatrixModel (isometryGroup ℂ V.rank).subtype} (D : FrameGeometry A g C)

lemma layerAdapted (h : k ≤ V.rank) (B : Layer D h) : Adapted A g h B.model := by
  classical
  intro a
  obtain ⟨U,ho,s,ha,hs,eq⟩ := B.split.sections a
  let f (z : Levels g k) := if hz : z ∈ U then s ⟨z,hz⟩ else (B.split.surjective z).choose
  have hf (z) : frameLines g h (f z) = z := by
    unfold f
    split
    · exact eq _
    · exact (B.split.surjective z).choose_spec
  have ex (z : Levels g k) (p : OrthoFrame V g) (e : frameLines g h p = z) :
      ∃ b : Std ℂ V.rank ≃ₗ[ℂ] V.E z.base,
        (∀ v w, g.inner z.base (b v) (b w) = pairing v w) ∧
        (∀ i : Fin k, (z.lines i).val = Submodule.span ℂ {b (Pi.single (i.castLE h) 1)}) ∧
        ∀ v, (⟨z.base,b v⟩ : V.Total) = ⟨p.val.base,p.val.iso v⟩ := by
    subst z
    exact ⟨p.val.iso,p.property,fun i => map_axis _ _,fun _ => rfl⟩
  choose b hb hl he using fun z => ex z (f z) (hf z)
  refine ⟨U,b,ho,ha,fun z _ => hb z,fun z _ => hl z,fun v => ?_⟩
  apply smoothOnOpen ho
  have hc := smooth_comp hs (D.columns v)
  have ef (z : U) : f z.val = s z := dite_eq_left z.property
  have ee : (fun z : U => (⟨z.val.base,b z.val v⟩ : V.Total)) = (fun z => ⟨(s z).val.base,(s z).val.iso v⟩) := by
    funext z
    rw [he,ef z]
  exact (congrArg (fun w : U → V.Total => IsSmooth (openManifold B.model U ho) A.B.totalManifold (A.total.symm ∘ w)) ee).mpr hc

lemma layerBase (h : k ≤ V.rank) (B : Layer D h) : IsSmooth B.model S Stage.base := by
  apply B.split.descend
  have e := D.bundle.smooth_proj
  rw [D.proj] at e
  exact e

lemma zeroLayer (B : Layer D (Nat.zero_le V.rank)) :
    IsSmooth S B.model (FlagTower.empty g (ContinuousMap.id X)).symm := by
  apply D.split.descend
  rw [D.proj]
  have e : ((FlagTower.empty g (ContinuousMap.id X)).symm ∘
      (fun p : OrthoFrame V g => p.val.base)) = frameLines g (Nat.zero_le V.rank) := by
    funext a
    refine same_stage g _ _ ?_ (fun i => Fin.elim0 i)
    rfl
  rw [e];exact B.split.smooth

def flagModel (B : Layer D (le_refl V.rank)) :=
  SmoothManifolds.QuotientBundles.transportManifold B.model (original g).symm

lemma flagProjection (B : Layer D (le_refl V.rank)) :
    ∃ (F : Type) (_ : TopologicalSpace F) (d : ℕ) (L : Manifold d .euclidean F),
      LocallyProduct S (flagModel D B) L Flag.base := by
  let := compact_unitary V.rank
  let H := stabilizer V.rank V.rank
  let : CompactSpace H := isCompact_iff_compactSpace.mp (stabilizer_closed _ _).isCompact
  obtain ⟨d,L,hL⟩ := cosetModel C H.subtype Subtype.val_injective (subModel C V.rank)
  have hs := B.split.transport (original g).symm
  refine ⟨_,_,d,L,principalProductQuotient (j := H.subtype) D.bundle hs hL ?_ ?_
    (coset_orbit H.subtype)⟩
  · exact D.proj
  · intro a b
    rw [Function.comp_apply,Function.comp_apply,(original g).symm.injective.eq_iff]
    exact D.orbit _ a b
end Assemble

end

section

def castModel (e : n = d) (S : Manifold n .euclidean X) : Manifold d .euclidean X := e ▸ S

lemma castSmooth {S : Manifold n .euclidean X} {T : Manifold m .euclidean Y}
    {f : X → Y} (e : n = d) (u : m = t) (h : IsSmooth S T f) :
    IsSmooth (castModel e S) (castModel u T) f := by
  subst d; subst t; exact h

lemma castLocal {S : Manifold n .euclidean X} {T : Manifold m .euclidean Y}
    {L : Manifold N .euclidean P} {f : Y → X} (e : n = d) (u : m = t)
    (h : LocallyProduct S T L f) : LocallyProduct (castModel e S) (castModel u T) L f := by
  subst d; subst t; exact h

lemma castAdapted {S : Manifold n .euclidean X} {A : Lift S V} {g : V.Metric}
    {h : k ≤ V.rank} {T : Manifold m .euclidean (Levels g k)}
    (u : m = t) (a : Adapted A g h T) : Adapted A g h (castModel u T) := by
  subst t; exact a

theorem complexFlags : complexType := by
  intro n X inst S V A g hg
  obtain ⟨D⟩ := frameGeometry A hg (SmoothGrass.isoModel ℂ V.rank)
  let B (k : ℕ) (h : k ≤ V.rank) := (layerExists D h).some
  let dim (k : ℕ) := if h : k ≤ V.rank then (B k h).dim else 0
  have eq (k) (h : k ≤ V.rank) : (B k h).dim = dim k := by simp [dim,h]
  let T := B V.rank le_rfl
  have H : IsSmooth T.model (flagModel D T) (original g).symm ∧
      IsSmooth (flagModel D T) T.model (original g) :=
    SmoothManifolds.transportAtlas_maps _ _ (original g).symm T.model.smoothStructure.property.1
  refine ⟨{
    dimension := dim
    level := fun k h => castModel (eq k h) (B k h).model
    base := fun k h => castSmooth (eq k h) rfl (layerBase D h (B k h))
    start := ⟨FlagTower.empty g (ContinuousMap.id X), fun _ => rfl,
      castSmooth rfl (eq 0 (Nat.zero_le _)) (zeroLayer D (B 0 (Nat.zero_le _)))⟩
    adapted := fun k h => castAdapted (eq k h) (layerAdapted D h (B k h))
    step := ?_
    flags := castModel (eq V.rank le_rfl) (flagModel D T)
    identify := original g
    forward := castSmooth (eq _ le_rfl) (eq _ le_rfl) H.2
    inverse := castSmooth (eq _ le_rfl) (eq _ le_rfl) H.1
    incidence := flag_incidence g
    full := full_sum g
    projection := ?_ }⟩
  · intro k h
    obtain ⟨P,_⟩ := Projective.exists_complexGeometry (V.rank-(k+1))
    exact ⟨truncate g,_,P,fun a => ⟨(truncate g a).allowed,rfl⟩,
      castLocal (eq k (Nat.le_of_succ_le h)) (eq (k+1) h)
        (layerStep D h (B k (Nat.le_of_succ_le h)) (B (k+1) h) P)⟩
  · obtain ⟨F,i,r,L,h⟩ := flagProjection D T
    exact ⟨F,i,r,L,castLocal rfl (eq _ le_rfl) h⟩

end
end JointTopology.Bundles.FiniteSmooth
end
