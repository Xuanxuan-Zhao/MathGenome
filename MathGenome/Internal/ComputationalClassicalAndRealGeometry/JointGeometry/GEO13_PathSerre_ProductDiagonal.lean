import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_ProductDiagonal
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory Set
open scoped unitInterval

universe u v

namespace JointGeometry.PathSerre

open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.PathLayers.Specs
open ProductDiagonalSpecs

noncomputable def productStage_conditional : Expected.productStage_type.{u} :=
  @ProductDiagonalSpecs.productStage

noncomputable def baseProductStage_conditional : Expected.baseProductStage_type.{u} :=
  ProductDiagonalSpecs.baseProductStage

noncomputable def endpointProductStage_conditional : Expected.endpointProductStage_type.{u} :=
  ProductDiagonalSpecs.endpointProductStage

variable {B : BasedCW.{u}}


section PathLifting


private abbrev clampTime : ℝ → I := Set.projIcc 0 1 zero_le_one

private theorem clampTime_subtype (s : I) : clampTime (s : ℝ) = s :=
  Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one s.property))

variable {S : Type v} [TopologicalSpace S]

private def pathLiftValue (γ : C(S, pathSpace B)) (H : C(I × S, B.toBasedSpace))
    (t : I) (x : S) (s : I) : B.toBasedSpace :=
  let u := (s : ℝ) * (1 + (t : ℝ))
  if u ≤ 1 then (γ x).val (clampTime u) else H (clampTime (u-1), x)

/-- Lift an endpoint homotopy by appending its elapsed segment to each path.
The time allotted to the appended segment shrinks to zero at the initial time. -/
def liftPathHomotopy (γ : C(S, pathSpace B)) (H : C(I × S, B.toBasedSpace))
    (h : ∀ x : S, H (0, x) = (γ x).val 1) : C(I × S, pathSpace B) := by
  have hc : Continuous (fun z : (I × S) × I => pathLiftValue γ H z.1.1 z.1.2 z.2) := by
    let u : (I × S) × I → ℝ := fun z => (z.2 : ℝ) * (1 + (z.1.1 : ℝ))
    have hu : Continuous u := by dsimp [u]; fun_prop
    change Continuous (fun z : (I × S) × I =>
      if u z ≤ 1 then (γ z.1.2).val (clampTime (u z))
      else H (clampTime (u z-1), z.1.2))
    have hclamp : Continuous clampTime := continuous_projIcc
    have hs : Continuous (fun z : (I × S) × I => (γ z.1.2).val) :=
      continuous_subtype_val.comp (γ.continuous.comp (continuous_snd.comp continuous_fst))
    refine Continuous.if_le
      (continuous_eval.comp (hs.prodMk (hclamp.comp hu)))
      (H.continuous.comp ((hclamp.comp (hu.sub continuous_const)).prodMk
        (continuous_snd.comp continuous_fst))) hu continuous_const ?_
    intro z hz
    have h0 := clampTime_subtype (0 : I)
    have h1 := clampTime_subtype (1 : I)
    rw [hz, sub_self]
    exact (congrArg (γ z.1.2).val h1).trans ((h z.1.2).symm.trans
      (congrArg (fun t => H (t, z.1.2)) h0.symm))
  let G (z : I × S) : C(I, B.toBasedSpace) :=
    ⟨fun s => pathLiftValue γ H z.1 z.2 s, hc.comp (continuous_const.prodMk continuous_id)⟩
  have hg (z : I × S) : G z 0 = B.point := by
    change pathLiftValue γ H z.1 z.2 0 = _
    unfold pathLiftValue
    simp only [show (↑(0 : I) : ℝ) = 0 from rfl, zero_mul, zero_le_one, ite_true]
    rw [show clampTime (0 : ℝ) = 0 from clampTime_subtype 0]
    exact (γ z.2).property
  exact ⟨fun z => ⟨G z, hg z⟩,
    (ContinuousMap.continuous_of_continuous_uncurry G hc).subtype_mk _⟩

@[simp] theorem liftPathHomotopy_zero (γ : C(S, pathSpace B)) (H : C(I × S, B.toBasedSpace))
    (h : ∀ x : S, H (0, x) = (γ x).val 1) (x : S) :
    liftPathHomotopy γ H h (0, x) = γ x := by
  apply Subtype.ext
  ext s
  change pathLiftValue γ H 0 x s = _
  simp only [pathLiftValue, show (↑(0 : I) : ℝ) = 0 from rfl, add_zero, mul_one, ite_eq_left s.property.2,
    clampTime_subtype]

theorem endpoint_liftPathHomotopy (γ : C(S, pathSpace B)) (H : C(I × S, B.toBasedSpace))
    (h : ∀ x : S, H (0, x) = (γ x).val 1) (t : I) (x : S) :
    endpoint B (liftPathHomotopy γ H h (t, x)) = H (t, x) := by
  change pathLiftValue γ H t x 1 = _
  simp only [pathLiftValue, show (↑(1 : I) : ℝ) = 1 from rfl, one_mul, add_sub_cancel_left,
    clampTime_subtype]
  by_cases ht : 1 + (t : ℝ) ≤ 1
  · have hz : t = 0 := Subtype.ext (by
      change (t : ℝ) = 0
      have := t.property.1
      linarith)
    subst t
    simp only [show (↑(0 : I) : ℝ) = 0 from rfl, add_zero, le_refl, ite_true]
    rw [show clampTime (1 : ℝ) = 1 from clampTime_subtype 1]
    exact (h x).symm
  · rw [ite_eq_right ht]

end PathLifting

theorem pathHomotopyLifting_conditional : Expected.pathHomotopyLifting.{u,v} := by
  intro B S _ γ H h
  exact ⟨liftPathHomotopy γ H h, liftPathHomotopy_zero γ H h,
    endpoint_liftPathHomotopy γ H h⟩

private theorem continuous_rectangle {i j : ℕ} (c : Cell B i) (d : Cell B j) :
    Continuous (rectangle c d) := by
  apply continuous_iff_coinduced_le.mpr
  exact le_iSup_of_le i (le_iSup_of_le j (le_iSup_of_le c (le_iSup_of_le d le_rfl)))

private theorem continuous_from_weak {Y : Type v} [TopologicalSpace Y] {f : WeakProduct B → Y}
    (h : ∀ i j (c : Cell B i) (d : Cell B j), Continuous (f ∘ rectangle c d)) :
    Continuous f := by
  change @Continuous _ _ (⨆ (i : ℕ) (j : ℕ) (c : Cell B i) (d : Cell B j),
    TopologicalSpace.coinduced (rectangle c d) inferInstance) _ f
  simp only [continuous_iSup_dom, continuous_coinduced_dom]
  exact h

theorem weakProductToProduct_conditional : Expected.weakProductToProduct.{u} := by
  intro B
  apply continuous_from_weak
  intro i j c d
  exact (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

private theorem weakPoint_injective : Function.Injective (WeakProduct.point (B := B)) := by
  rintro ⟨x⟩ ⟨y⟩ h
  cases h
  rfl

private instance weakProductT2 (B : BasedCW.{u}) : T2Space (WeakProduct B) :=
  letI := B.hausdorff
  T2Space.of_injective_continuous weakPoint_injective (weakProductToProduct_conditional B)

private theorem endpointProduct_stage (B : BasedCW.{u}) (p : ℕ) :
    endpointProductStage B p = endpointProduct B ⁻¹' baseProductStage B p := by
  ext z
  simp only [endpointProductStage, baseProductStage, productStage, mem_iUnion, mem_prod,
    stageSet, mem_preimage, TopCat.coe_id, id_eq]
  rfl

private theorem lift_cellularDiagonal (B : BasedCW.{u}) (h : HasCellularDiagonal B) :
    HasLiftedDiagonal B := by
  obtain ⟨H, h0, h1⟩ := h
  let K : C(I × pathSpace B, B.toBasedSpace × B.toBasedSpace) :=
    (⟨WeakProduct.point, weakProductToProduct_conditional B⟩ : C(WeakProduct B, _)).comp
      (H.comp (ContinuousMap.fst.prodMk
        ((endpoint B).hom.comp ContinuousMap.snd)))
  have k0 (γ : pathSpace B) : K (0, γ) = (endpoint B γ, endpoint B γ) :=
    h0 (endpoint B γ)
  let γ : C(pathSpace B, pathSpace B) := ContinuousMap.id _
  let K₁ := ContinuousMap.fst.comp K
  let K₂ := ContinuousMap.snd.comp K
  have h₁ (x : pathSpace B) : K₁ (0, x) = (γ x).val 1 := congrArg Prod.fst (k0 x)
  have h₂ (x : pathSpace B) : K₂ (0, x) = (γ x).val 1 := congrArg Prod.snd (k0 x)
  let L := (liftPathHomotopy γ K₁ h₁).prodMk (liftPathHomotopy γ K₂ h₂)
  have hproj (t : I) (x : pathSpace B) :
      endpointProduct B (L (t, x)) = (H (t, endpoint B x)).point :=
    Prod.ext (endpoint_liftPathHomotopy γ K₁ h₁ t x)
      (endpoint_liftPathHomotopy γ K₂ h₂ t x)
  refine ⟨H, L, h0, h1, fun x => Prod.ext (liftPathHomotopy_zero γ K₁ h₁ x)
    (liftPathHomotopy_zero γ K₂ h₂ x), hproj, ?_⟩
  intro p x hx
  rw [endpointProduct_stage]
  change endpointProduct B (L (1, x)) ∈ baseProductStage B p
  rw [hproj]
  exact h1 p hx

section ProductCells

open Metric
local instance (B : BasedCW.{u}) : T2Space B.toBasedSpace := B.hausdorff
local instance (B : BasedCW.{u}) : Topology.CWComplex (univ : Set B.toBasedSpace) := B.cells

private abbrev characteristic (B : BasedCW.{u}) (i : ℕ) (c : Cell B i) :=
  Topology.CWComplex.map (C := (univ : Set B.toBasedSpace)) i c

private abbrev openCell (B : BasedCW.{u}) (i : ℕ) (c : Cell B i) :=
  Topology.CWComplex.openCell (C := (univ : Set B.toBasedSpace)) i c

private def weakEquiv (B : BasedCW.{u}) : (B.toBasedSpace × B.toBasedSpace) ≃ WeakProduct B :=
  ⟨WeakProduct.mk, WeakProduct.point, fun _ => rfl, fun x => by cases x; rfl⟩

private def splitCube (i j : ℕ) : (Fin (i + j) → ℝ) ≃ₜ ((Fin i → ℝ) × (Fin j → ℝ)) where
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
    | left b => simpa only [Fin.append_left, Function.comp_def] using (continuous_apply b).comp continuous_fst
    | right b => simpa only [Fin.append_right, Function.comp_def] using (continuous_apply b).comp continuous_snd

private theorem splitCube_apply {i j : ℕ} (x : Fin (i + j) → ℝ) :
    splitCube i j x = (fun a => x (Fin.castAdd j a), fun b => x (Fin.natAdd i b)) := rfl

private theorem splitCube_ball {i j : ℕ} (x : Fin (i + j) → ℝ) :
    x ∈ ball 0 1 ↔ splitCube i j x ∈ ball 0 1 ×ˢ ball 0 1 := by
  simp only [ball_pi _ zero_lt_one, mem_univ_pi, Pi.zero_apply, mem_prod, splitCube_apply]
  refine ⟨fun h => ⟨fun a => h _, fun b => h _⟩, fun h a => ?_⟩
  exact Fin.addCases (fun b => h.1 b) (fun b => h.2 b) a

private theorem splitCube_closedBall {i j : ℕ} (x : Fin (i + j) → ℝ) :
    x ∈ closedBall 0 1 ↔ splitCube i j x ∈ closedBall 0 1 ×ˢ closedBall 0 1 := by
  simp only [closedBall_pi _ zero_le_one, mem_univ_pi, Pi.zero_apply, mem_prod, splitCube_apply]
  refine ⟨fun h => ⟨fun a => h _, fun b => h _⟩, fun h a => ?_⟩
  exact Fin.addCases (fun b => h.1 b) (fun b => h.2 b) a

private abbrev CellPair (B : BasedCW.{u}) := (Σ i, Cell B i) × (Σ j, Cell B j)

private abbrev dimension (d : CellPair B) : ℕ := d.1.1 + d.2.1

private abbrev ProductCell (B : BasedCW.{u}) (n : ℕ) := {d : CellPair B // dimension d = n}

private def productCharacteristicAux {i j : ℕ} (c : Cell B i) (d : Cell B j) :
    PartialEquiv (Fin (i+j) → ℝ) (WeakProduct B) :=
  ((splitCube i j).toEquiv.transPartialEquiv
    ((characteristic B i c).prod (characteristic B j d))).transEquiv (weakEquiv B)

private def productCharacteristic (n : ℕ) (e : ProductCell B n) :
    PartialEquiv (Fin n → ℝ) (WeakProduct B) :=
  match e with
  | ⟨(⟨i,c⟩, ⟨j,d⟩), h⟩ => h ▸ productCharacteristicAux (i := i) (j := j) c d

private theorem productCharacteristic_source (n : ℕ) (e : ProductCell B n) :
    (productCharacteristic n e).source = ball 0 1 := by
  obtain ⟨⟨⟨i,c⟩,⟨j,d⟩⟩,rfl⟩ := e
  ext x
  change splitCube i j x ∈ (characteristic B i c).source ×ˢ (characteristic B j d).source ↔ _
  rw [Topology.CWComplex.source_eq, Topology.CWComplex.source_eq]
  exact (splitCube_ball x).symm

private theorem productCharacteristic_image {i j : ℕ} (c : Cell B i) (d : Cell B j)
    (S : Set (Fin (i+j) → ℝ)) (A : Set (Fin i → ℝ)) (D : Set (Fin j → ℝ))
    (h : ∀ x, x ∈ S ↔ splitCube i j x ∈ A ×ˢ D) :
    productCharacteristicAux c d '' S =
      WeakProduct.point ⁻¹' ((characteristic B i c '' A) ×ˢ (characteristic B j d '' D)) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h' := (h x).mp hx
    exact ⟨⟨(splitCube i j x).1, h'.1, rfl⟩, ⟨(splitCube i j x).2, h'.2, rfl⟩⟩
  · rintro ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
    let x := (splitCube i j).symm (a,b)
    have hx : splitCube i j x = (a,b) := (splitCube i j).apply_symm_apply _
    refine ⟨x, (h _).mpr (hx.symm ▸ ⟨ha,hb⟩), ?_⟩
    apply weakPoint_injective
    change ((characteristic B i c (splitCube i j x).1),
      (characteristic B j d (splitCube i j x).2)) = z.point
    rw [hx]
    exact Prod.ext ea eb

private theorem productCharacteristic_open (n : ℕ) (e : ProductCell B n) :
    productCharacteristic n e '' ball 0 1 =
      WeakProduct.point ⁻¹' (openCell B e.val.1.1 e.val.1.2 ×ˢ openCell B e.val.2.1 e.val.2.2) := by
  obtain ⟨⟨⟨i,c⟩,⟨j,d⟩⟩,rfl⟩ := e
  exact productCharacteristic_image c d _ _ _ splitCube_ball

private theorem productCharacteristic_closed (n : ℕ) (e : ProductCell B n) :
    productCharacteristic n e '' closedBall 0 1 =
      WeakProduct.point ⁻¹' (closedCell B e.val.1.1 e.val.1.2 ×ˢ
        closedCell B e.val.2.1 e.val.2.2) := by
  obtain ⟨⟨⟨i,c⟩,⟨j,d⟩⟩,rfl⟩ := e
  exact productCharacteristic_image c d _ _ _ splitCube_closedBall

private theorem productCharacteristic_continuousOn (n : ℕ) (e : ProductCell B n) :
    ContinuousOn (productCharacteristic n e) (closedBall 0 1) := by
  obtain ⟨⟨⟨i,c⟩,⟨j,d⟩⟩,rfl⟩ := e
  rw [continuousOn_iff_continuous_domRestrict]
  let q : closedBall (0 : Fin (i+j) → ℝ) 1 → closedCell B i c × closedCell B j d :=
    fun x => (⟨characteristic B i c (splitCube i j x).1,
      ⟨_, ((splitCube_closedBall (i := i) (j := j) x.val).mp x.property).1, rfl⟩⟩,
      ⟨characteristic B j d (splitCube i j x).2,
      ⟨_, ((splitCube_closedBall (i := i) (j := j) x.val).mp x.property).2, rfl⟩⟩)
  change Continuous (rectangle c d ∘ q)
  apply (continuous_rectangle c d).comp
  apply Continuous.prodMk
  · exact (((Topology.CWComplex.continuousOn i c).comp
      (splitCube i j).continuous.fst.continuousOn
      (fun x hx => ((splitCube_closedBall x).mp hx).1)).domRestrict).subtype_mk _
  · exact (((Topology.CWComplex.continuousOn j d).comp
      (splitCube i j).continuous.snd.continuousOn
      (fun x hx => ((splitCube_closedBall x).mp hx).2)).domRestrict).subtype_mk _

private theorem productCharacteristic_inv (n : ℕ) (e : ProductCell B n) :
    ContinuousOn (productCharacteristic n e).symm (productCharacteristic n e).target := by
  obtain ⟨⟨⟨i,c⟩,⟨j,d⟩⟩,rfl⟩ := e
  have hp := weakProductToProduct_conditional B
  refine (splitCube i j).symm.continuous.comp_continuousOn
    (((Topology.CWComplex.continuousOn_symm i c).comp hp.fst.continuousOn
      (fun x hx => hx.1)).prodMk
    ((Topology.CWComplex.continuousOn_symm j d).comp hp.snd.continuousOn
      (fun x hx => hx.2)))

private theorem diagonalToWeak_continuous (B : BasedCW.{u}) :
    Continuous (fun x : B.toBasedSpace => WeakProduct.mk (x,x)) := by
  rw [continuous_iff_isClosed]
  intro A hA
  apply (Topology.CWComplex.closed (univ : Set B.toBasedSpace) _ (subset_univ _)).mpr
  intro n c
  let C := closedCell B n c
  have h : IsClosed ((fun x : C => WeakProduct.mk (x.val,x.val)) ⁻¹' A) :=
    hA.preimage ((continuous_rectangle c c).comp (continuous_id.prodMk continuous_id))
  have hc : CompactSpace C := isCompact_iff_compactSpace.mp
    (Topology.CWComplex.isCompact_closedCell (C := (univ : Set B.toBasedSpace)) (i := c))
  have eq : (fun x : B.toBasedSpace => WeakProduct.mk (x,x)) ⁻¹' A ∩ C =
      Subtype.val '' ((fun x : C => WeakProduct.mk (x.val,x.val)) ⁻¹' A) := by
    ext x
    exact ⟨fun hx => ⟨⟨x,hx.2⟩, hx.1, rfl⟩, by rintro ⟨y,hy,rfl⟩; exact ⟨hy,y.property⟩⟩
  change IsClosed (_ ∩ C)
  rw [eq]
  exact (h.isCompact.image continuous_subtype_val).isClosed

private theorem coordinateClosedCover (i : ℕ) (c : Cell B i) :
    ∃ F : Finset (Σ k, Cell B k),
      (∀ x ∈ closedCell B i c, ∃ a ∈ F, a.1 ≤ i ∧ x ∈ closedCell B a.1 a.2) ∧
      (∀ x ∈ Topology.CWComplex.cellFrontier (C := (univ : Set B.toBasedSpace)) i c,
        ∃ a ∈ F, a.1 < i ∧ x ∈ closedCell B a.1 a.2) := by
  classical
  obtain ⟨J,hJ⟩ := Topology.CWComplex.cellFrontier_subset_finite_closedCell i c
  let F : Finset (Σ k, Cell B k) := insert ⟨i,c⟩ ((Finset.range i).sigma J)
  have hFront x (hx : x ∈ Topology.CWComplex.cellFrontier i c) :
      ∃ a ∈ F, a.1 < i ∧ x ∈ closedCell B a.1 a.2 := by
    obtain ⟨k,hk,d,hd,hx'⟩ := by simpa only [mem_iUnion, exists_prop] using hJ hx
    exact ⟨⟨k,d⟩, Finset.mem_insert_of_mem
      (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hk, hd⟩), hk, hx'⟩
  refine ⟨F, ?_, hFront⟩
  intro x hx
  exact ⟨⟨i,c⟩, Finset.mem_insert_self _ _, le_rfl, hx⟩

private theorem productCharacteristic_boundary (n : ℕ) (e : ProductCell B n) :
    ∃ F : ∀ m, Finset (ProductCell B m),
      MapsTo (productCharacteristic n e) (sphere 0 1)
        (⋃ (m < n) (d ∈ F m), productCharacteristic m d '' closedBall 0 1) := by
  classical
  obtain ⟨⟨⟨i,c⟩,⟨j,d⟩⟩,rfl⟩ := e
  obtain ⟨F,hF,hF'⟩ := coordinateClosedCover i c
  obtain ⟨G,hG,hG'⟩ := coordinateClosedCover j d
  refine ⟨fun m => (F ×ˢ G).subtype (fun a => dimension a = m), ?_⟩
  intro x hx
  let z := splitCube i j x
  have hz₁ : z.1 ∈ closedBall 0 1 := ((splitCube_closedBall x).mp
    (sphere_subset_closedBall hx)).1
  have hz₂ : z.2 ∈ closedBall 0 1 := ((splitCube_closedBall x).mp
    (sphere_subset_closedBall hx)).2
  have h : z.1 ∈ sphere 0 1 ∨ z.2 ∈ sphere 0 1 := by
    by_contra! hh
    have hBall : x ∈ ball 0 1 := (splitCube_ball x).mpr
      ⟨by rwa [← ball_union_sphere, mem_union, or_iff_left hh.1] at hz₁,
       by rwa [← ball_union_sphere, mem_union, or_iff_left hh.2] at hz₂⟩
    exact (disjoint_left.mp sphere_disjoint_ball hx hBall)
  have hw : ∃ a ∈ F, ∃ b ∈ G, a.1 + b.1 < i + j ∧
      characteristic B i c z.1 ∈ closedCell B a.1 a.2 ∧
      characteristic B j d z.2 ∈ closedCell B b.1 b.2 := by
    rcases h with h | h
    · obtain ⟨a,ha,hi,ha'⟩ := hF' _ ⟨_,h,rfl⟩
      obtain ⟨b,hb,hj,hb'⟩ := hG _ ⟨_,hz₂,rfl⟩
      exact ⟨a,ha,b,hb,by omega,ha',hb'⟩
    · obtain ⟨a,ha,hi,ha'⟩ := hF _ ⟨_,hz₁,rfl⟩
      obtain ⟨b,hb,hj,hb'⟩ := hG' _ ⟨_,h,rfl⟩
      exact ⟨a,ha,b,hb,by omega,ha',hb'⟩
  obtain ⟨a,ha,b,hb,hm,ha',hb'⟩ := hw
  let w : ProductCell B (a.1 + b.1) := ⟨(a,b),rfl⟩
  simp only [mem_iUnion, exists_prop]
  refine ⟨_,hm,w,Finset.mem_subtype.mpr (Finset.mem_product.mpr ⟨ha,hb⟩),?_⟩
  rw [productCharacteristic_closed]
  exact ⟨ha',hb'⟩

private theorem coordinateCell_unique {x : B.toBasedSpace} {a b : Σ i, Cell B i}
    (ha : x ∈ openCell B a.1 a.2) (hb : x ∈ openCell B b.1 b.2) : a = b := by
  by_contra h
  exact (disjoint_left.mp
    (Topology.RelCWComplex.pairwiseDisjoint (C := (univ : Set B.toBasedSpace))
      (mem_univ a) (mem_univ b) h) ha hb)

private theorem productCells_disjoint :
    (univ : Set (Σ n, ProductCell B n)).PairwiseDisjoint
      (fun e => productCharacteristic e.1 e.2 '' ball 0 1) := by
  intro a _ b _ hne
  change Disjoint (productCharacteristic a.1 a.2 '' ball 0 1)
    (productCharacteristic b.1 b.2 '' ball 0 1)
  rw [productCharacteristic_open, productCharacteristic_open, disjoint_left]
  intro z ha hb
  have he : a.2.val = b.2.val :=
    Prod.ext (coordinateCell_unique ha.1 hb.1) (coordinateCell_unique ha.2 hb.2)
  apply hne
  obtain ⟨_,a, rfl⟩ := a
  obtain ⟨_,b, rfl⟩ := b
  cases he
  rfl

private theorem productCells_cover :
    (⋃ (n : ℕ) (e : ProductCell B n), productCharacteristic n e '' closedBall 0 1) = univ := by
  apply eq_univ_of_forall
  intro z
  have cover (x : B.toBasedSpace) : ∃ (i : ℕ) (c : Cell B i), x ∈ closedCell B i c := by
    have hx : x ∈ (⋃ (i : ℕ) (c : Cell B i), closedCell B i c) := by
      change x ∈ ⋃ (i : ℕ) (c : Cell B i), Topology.CWComplex.closedCell i c
      rw [Topology.CWComplex.union (C := (univ : Set B.toBasedSpace))]
      exact mem_univ _
    simpa only [mem_iUnion] using hx
  obtain ⟨i,c,hi⟩ := cover z.point.1
  obtain ⟨j,d,hj⟩ := cover z.point.2
  refine mem_iUnion₂.mpr ⟨i+j, ⟨(⟨i,c⟩,⟨j,d⟩),rfl⟩, ?_⟩
  rw [productCharacteristic_closed]
  exact ⟨hi,hj⟩

@[instance_reducible] private def productCW (B : BasedCW.{u}) : Topology.CWComplex (univ : Set (WeakProduct B)) where
  cell := ProductCell B
  map := productCharacteristic
  source_eq := productCharacteristic_source
  continuousOn := productCharacteristic_continuousOn
  continuousOn_symm := productCharacteristic_inv
  pairwiseDisjoint' := productCells_disjoint
  mapsTo' := productCharacteristic_boundary
  union' := productCells_cover
  closed' A _ h := by
    change @IsClosed _ (⨆ (i : ℕ) (j : ℕ) (c : Cell B i) (d : Cell B j),
      TopologicalSpace.coinduced (rectangle c d) inferInstance) A
    simp only [isClosed_iSup_iff, isClosed_coinduced]
    intro i j c d
    have hc := h (i+j) ⟨(⟨i,c⟩,⟨j,d⟩),rfl⟩
    rw [productCharacteristic_closed] at hc
    convert hc.preimage (continuous_rectangle c d) using 1
    ext z
    change rectangle c d z ∈ A ↔ rectangle c d z ∈ A ∧ _
    exact ⟨fun hz => ⟨hz,z.1.property,z.2.property⟩, And.left⟩

private theorem productCW_skeleton (B : BasedCW.{u}) (p : ℕ) :
    letI := productCW B
    (Topology.CWComplex.skeletonLT (univ : Set (WeakProduct B)) p : Set (WeakProduct B)) =
      WeakProduct.point ⁻¹' baseProductStage B p := by
  let := productCW B
  have mem_base (z : B.toBasedSpace × B.toBasedSpace) :
      z ∈ baseProductStage B p ↔
        ∃ i j, i+j < p ∧ (∃ c : Cell B i, z.1 ∈ openCell B i c) ∧
          (∃ d : Cell B j, z.2 ∈ openCell B j d) := by
    simp only [baseProductStage, productStage, mem_iUnion, exists_prop, mem_prod,
      stageSet, mem_preimage, TopCat.coe_id, id_eq]
    have mem_sk (x : B.toBasedSpace) (i : ℕ) :
        x ∈ skeletonBelow B (i+1) ↔ ∃ k ≤ i, ∃ c : Cell B k, x ∈ openCell B k c := by
      change x ∈ Topology.CWComplex.skeletonLT (univ : Set B.toBasedSpace) ↑(i+1) ↔ _
      rw [Topology.CWComplex.mem_skeletonLT_iff]
      constructor
      · rintro ⟨k,hk,c,hc⟩
        have hk' : k < i+1 := by exact_mod_cast hk
        exact ⟨k,Nat.lt_succ_iff.mp hk',c,hc⟩
      · rintro ⟨k,hk,c,hc⟩
        exact ⟨k,by exact_mod_cast Nat.lt_succ_iff.mpr hk,c,hc⟩
    simp only [mem_sk]
    constructor
    · rintro ⟨i,j,hij,⟨a,ha,c,hc⟩,⟨b,hb,d,hd⟩⟩
      exact ⟨a,b,by omega,⟨c,hc⟩,⟨d,hd⟩⟩
    · rintro ⟨i,j,hij,⟨c,hc⟩,⟨d,hd⟩⟩
      exact ⟨i,j,hij,⟨i,le_rfl,c,hc⟩,⟨j,le_rfl,d,hd⟩⟩
  ext z
  change z ∈ Topology.CWComplex.skeletonLT (univ : Set (WeakProduct B)) (p : ℕ∞) ↔
    z.point ∈ baseProductStage B p
  rw [Topology.CWComplex.mem_skeletonLT_iff, mem_base]
  constructor
  · rintro ⟨_, h, ⟨⟨⟨i,c⟩,⟨j,d⟩⟩,rfl⟩, hz⟩
    change z ∈ productCharacteristic (i+j) ⟨(⟨i,c⟩,⟨j,d⟩),rfl⟩ '' ball 0 1 at hz
    rw [productCharacteristic_open] at hz
    exact ⟨i,j,by exact_mod_cast h,⟨c,hz.1⟩,⟨d,hz.2⟩⟩
  · rintro ⟨i,j,h,⟨c,hc⟩,⟨d,hd⟩⟩
    refine ⟨i+j,by exact_mod_cast h,⟨(⟨i,c⟩,⟨j,d⟩),rfl⟩,?_⟩
    change z ∈ productCharacteristic (i+j) ⟨(⟨i,c⟩,⟨j,d⟩),rfl⟩ '' ball 0 1
    rw [productCharacteristic_open]
    exact ⟨hc,hd⟩

theorem weakProductCW_conditional : Expected.weakProductCW.{u} := by
  intro B
  exact ⟨weakProductT2 B, productCW B, productCW_skeleton B⟩

private def productBasedCW (B : BasedCW.{u}) : BasedCW.{u} where
  space := TopCat.of (WeakProduct B)
  point := ⟨(B.point,B.point)⟩
  hausdorff := weakProductT2 B
  cells := productCW B
  pointCell := by
    obtain ⟨c,hc⟩ := B.pointCell
    refine ⟨⟨(⟨0,c⟩,⟨0,c⟩),rfl⟩,?_⟩
    change WeakProduct.mk (B.point,B.point) ∈
      productCharacteristic 0 ⟨(⟨0,c⟩,⟨0,c⟩),rfl⟩ '' ball 0 1
    rw [productCharacteristic_open]
    exact ⟨hc,hc⟩

open private JointGeometry.SpaceCofibers.skeleton_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private theorem bridge_skeleton (B : BasedCW.{u}) (n : ℕ) :
    letI := JointGeometry.SpaceCofibers.cwStructure B
    P202.Cellular.skeleton B.toBasedSpace (n : ℤ) = skeletonBelow B (n+1) := by
  rw [JointGeometry.SpaceCofibers.skeleton_eq]
  rfl

theorem cellularDiagonal_conditional : Expected.cellularDiagonal.{u} := by
  intro B
  let W := productBasedCW B
  let := JointGeometry.SpaceCofibers.cwStructure B
  let := JointGeometry.SpaceCofibers.cwStructure W
  let A : P202.Cellular.Subcomplex B.toBasedSpace :=
    ⟨fun _ => ∅, fun _ _ h => (notMem_empty _ h).elim⟩
  let f : C(B.toBasedSpace, W.toBasedSpace) :=
    ⟨fun x => ⟨(x,x)⟩, diagonalToWeak_continuous B⟩
  have hA : A.carrier = ∅ := by
    change (⋃ n, ⋃ c : (∅ : Set (P202.Cellular.Cell B.toBasedSpace n)), _) = ∅
    simp
  obtain ⟨g,hg,⟨H⟩⟩ := P202.Topology.cellularApproximation.{u,u} A f
    (by intro n x hx; rw [hA] at hx; exact (notMem_empty _ hx.1).elim)
  refine ⟨H.toContinuousMap, fun x => congrArg WeakProduct.point (H.apply_zero x), ?_⟩
  rintro (_ | n) x hx
  · change x ∈ Topology.CWComplex.skeletonLT (univ : Set B.toBasedSpace) 0 at hx
    obtain ⟨k,hk,-⟩ := Topology.CWComplex.mem_skeletonLT_iff.mp hx
    exact (not_lt_of_ge (zero_le : 0 ≤ (k : ℕ∞)) hk).elim
  · have hcell := hg n
    rw [bridge_skeleton B, bridge_skeleton W] at hcell
    have hW : skeletonBelow W (n+1) =
        WeakProduct.point ⁻¹' baseProductStage B (n+1) := productCW_skeleton B _
    have h := hcell hx
    rw [hW] at h
    change (H (1,x)).point ∈ _
    rw [H.apply_one]
    exact h

theorem liftedDiagonal_conditional : Expected.liftedDiagonal.{u} :=
  fun B => lift_cellularDiagonal B (cellularDiagonal_conditional B)

end ProductCells

end JointGeometry.PathSerre

universe v8_closure_3a3aeef8c7428f6c_u0 v8_closure_3a3aeef8c7428f6c_u1
noncomputable def _root_.«JointGeometry».«PathSerre».«baseProductStage» : _root_.«JointGeometry».«PathSerre».«ProductDiagonalSpecs».«Expected».«baseProductStage_type».{v8_closure_3a3aeef8c7428f6c_u0} :=
  @_root_.«JointGeometry».«PathSerre».«baseProductStage_conditional».{v8_closure_3a3aeef8c7428f6c_u0}
theorem _root_.«JointGeometry».«PathSerre».«cellularDiagonal» : _root_.«JointGeometry».«PathSerre».«ProductDiagonalSpecs».«Expected».«cellularDiagonal».{v8_closure_3a3aeef8c7428f6c_u0} :=
  @_root_.«JointGeometry».«PathSerre».«cellularDiagonal_conditional».{v8_closure_3a3aeef8c7428f6c_u0}
noncomputable def _root_.«JointGeometry».«PathSerre».«endpointProductStage» : _root_.«JointGeometry».«PathSerre».«ProductDiagonalSpecs».«Expected».«endpointProductStage_type».{v8_closure_3a3aeef8c7428f6c_u0} :=
  @_root_.«JointGeometry».«PathSerre».«endpointProductStage_conditional».{v8_closure_3a3aeef8c7428f6c_u0}
theorem _root_.«JointGeometry».«PathSerre».«liftedDiagonal» : _root_.«JointGeometry».«PathSerre».«ProductDiagonalSpecs».«Expected».«liftedDiagonal».{v8_closure_3a3aeef8c7428f6c_u0} :=
  @_root_.«JointGeometry».«PathSerre».«liftedDiagonal_conditional».{v8_closure_3a3aeef8c7428f6c_u0}
theorem _root_.«JointGeometry».«PathSerre».«pathHomotopyLifting» : _root_.«JointGeometry».«PathSerre».«ProductDiagonalSpecs».«Expected».«pathHomotopyLifting».{v8_closure_3a3aeef8c7428f6c_u0, v8_closure_3a3aeef8c7428f6c_u1} :=
  @_root_.«JointGeometry».«PathSerre».«pathHomotopyLifting_conditional».{v8_closure_3a3aeef8c7428f6c_u0, v8_closure_3a3aeef8c7428f6c_u1}
noncomputable def _root_.«JointGeometry».«PathSerre».«productStage» : _root_.«JointGeometry».«PathSerre».«ProductDiagonalSpecs».«Expected».«productStage_type».{v8_closure_3a3aeef8c7428f6c_u0} :=
  @_root_.«JointGeometry».«PathSerre».«productStage_conditional».{v8_closure_3a3aeef8c7428f6c_u0}
theorem _root_.«JointGeometry».«PathSerre».«weakProductCW» : _root_.«JointGeometry».«PathSerre».«ProductDiagonalSpecs».«Expected».«weakProductCW».{v8_closure_3a3aeef8c7428f6c_u0} :=
  @_root_.«JointGeometry».«PathSerre».«weakProductCW_conditional».{v8_closure_3a3aeef8c7428f6c_u0}
theorem _root_.«JointGeometry».«PathSerre».«weakProductToProduct» : _root_.«JointGeometry».«PathSerre».«ProductDiagonalSpecs».«Expected».«weakProductToProduct».{v8_closure_3a3aeef8c7428f6c_u0} :=
  @_root_.«JointGeometry».«PathSerre».«weakProductToProduct_conditional».{v8_closure_3a3aeef8c7428f6c_u0}
