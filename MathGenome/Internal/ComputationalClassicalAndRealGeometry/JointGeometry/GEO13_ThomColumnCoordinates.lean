import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ThomColumnCoordinates
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory HomologicalComplex ComplexShape
open P202Specs.RelativeSingularChains (Pair)
open P202Specs.CohomologyPairs (relativeCochains)
open P202Specs.SmallChainHomology (OpenCover)
open P202Specs.SingularChains (Simplex)
open P202Specs.RelativeCupProduct (relativeCocycleValue)
open Geo0702.CoverComplex (column)
open Geo0702.CoverComplex.Spec (Tuple intersection pairOn simplexInclusion)

namespace JointGeometry.ThomIso

open JointGeometry.ThomIso.Specs (F₂)

universe u v

variable {ι : Type v} [LinearOrder ι]

open private columnToLocal columnToLocal_detects columnToLocal_realizes natRelative natRelativeIso nonnegativeHomologyIso
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

/-- The positive-degree cohomology of a column is the unrestricted product
of the singular relative cohomologies of its intersections. -/
private def columnCohomologyEquiv_pos {P : Pair.{u}} (U : OpenCover P.space ι) (p n : ℕ) :
    (Geo0702.CoverComplex.column F₂ U p).homology (n+1) ≃
      ∀ t : Tuple ι p, Geo0702.Cohomology.Spec.Relative F₂
        (Geo0702.CoverComplex.Spec.pairOn P (intersection U t)) (n+1 : ℕ) := by
  let A (t : Tuple ι p) := Geo0702.CoverComplex.Spec.pairOn P (intersection U t)
  let e (t : Tuple ι p) := (natRelativeIso F₂ (A t) n).toLinearEquiv.symm.trans ULift.moduleEquiv
  refine Equiv.ofBijective (fun x t => e t (homologyMap (columnToLocal U t) (n+1) x)) ?_
  constructor
  · intro x y h
    exact columnToLocal_detects U p n (fun t => (e t).injective (congrFun h t))
  · intro y
    obtain ⟨x, hx⟩ := columnToLocal_realizes U p n (fun t => (e t).symm (y t))
    refine ⟨x, funext fun t => ?_⟩
    exact (congrArg (e t) (hx t)).trans ((e t).apply_symm_apply (y t))

open private localCoordinates localCoordinates_d
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

def columnCycleAt {P : Pair.{u}} (U : OpenCover P.space ι) (p q : ℕ)
    (a : (Geo0702.CoverComplex.column F₂ U p).cycles q) (t : Tuple ι p) :
    (relativeCochains F₂ F₂
      (Geo0702.CoverComplex.Spec.pairOn P (intersection U t))).cycles (q : ℤ) := by
  let C := Geo0702.CoverComplex.column F₂ U p
  let D (t : Tuple ι p) := relativeCochains F₂ F₂
    (Geo0702.CoverComplex.Spec.pairOn P (intersection U t))
  let e (t : Tuple ι p) := localCoordinates (R := F₂) (intersection U t) q
  let x (t : Tuple ι p) := (e t).symm (C.iCycles q a t)
  have hx : (fun t => e t (x t)) = C.iCycles q a :=
    funext fun t => (e t).apply_symm_apply _
  have ha' : C.d q (q+1) (C.iCycles q a) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  have ha : Geo0702.CoverComplex.Spec.vertical F₂ U p q (C.iCycles q a) = 0 := by
    simpa only [C, column, CochainComplex.of_d, ModuleCat.hom_ofHom] using ha'
  have hh := congrFun (localCoordinates_d U x) t
  change Geo0702.CoverComplex.Spec.vertical F₂ U p q (fun t => e t (x t)) t = _ at hh
  rw [hx, ha] at hh
  have hz : (D t).d (q : ℤ) ((q+1 : ℕ) : ℤ) (x t) = 0 := by
    apply (localCoordinates (R := F₂) (intersection U t) (q+1)).injective
    rw [map_zero]
    exact hh.symm
  exact P202.RelativeCupProduct.cycleOfElement F₂ (D t) q (x t) hz

private theorem columnCycleAt_val {P : Pair.{u}} (U : OpenCover P.space ι) (p q : ℕ)
    (a : (Geo0702.CoverComplex.column F₂ U p).cycles q) (t : Tuple ι p) :
    (relativeCochains F₂ F₂
      (Geo0702.CoverComplex.Spec.pairOn P (intersection U t))).iCycles (q : ℤ)
      (columnCycleAt U p q a t) =
      (localCoordinates (R := F₂) (intersection U t) q).symm
        ((Geo0702.CoverComplex.column F₂ U p).iCycles q a t) := by
  unfold columnCycleAt
  simp only [id_eq, P202.RelativeCupProduct.iCycles_cycleOfElement]

/-- The product comparison at degree zero. Boundaries into degree zero
vanish both in the natural column and in the integer-graded singular complex. -/
private def columnCohomologyEquiv_zero {P : Pair.{u}} (U : OpenCover P.space ι) (p : ℕ) :
    (Geo0702.CoverComplex.column F₂ U p).homology 0 ≃
      ∀ t : Tuple ι p, Geo0702.Cohomology.Spec.Relative F₂
        (Geo0702.CoverComplex.Spec.pairOn P (intersection U t)) 0 := by
  let C := Geo0702.CoverComplex.column F₂ U p
  let A (t : Tuple ι p) := Geo0702.CoverComplex.Spec.pairOn P (intersection U t)
  let D (t : Tuple ι p) := relativeCochains F₂ F₂ (A t)
  let e (t : Tuple ι p) := localCoordinates (R := F₂) (intersection U t) 0
  have hd (t : Tuple ι p) : (D t).d (-1) 0 = 0 :=
    ((P202.CohomologyPairs.negative F₂ F₂).2 (A t) (-1) (by omega)).1.eq_of_src _ _
  haveI (t : Tuple ι p) : IsIso ((D t).homologyπ 0) :=
    (D t).isIso_homologyπ (-1) 0 (by simp) (hd t)
  let eπ (t : Tuple ι p) := (asIso ((D t).homologyπ 0)).toLinearEquiv
  let fromFun := columnCycleAt U p 0
  have hfrom (a : C.cycles 0) (t : Tuple ι p) :
      (D t).iCycles 0 (fromFun a t) = (e t).symm (C.iCycles 0 a t) :=
    columnCycleAt_val U p 0 a t
  have hbij : Function.Bijective fromFun := by
    constructor
    · intro a b h
      apply (ModuleCat.mono_iff_injective (C.iCycles 0)).mp inferInstance
      funext t
      apply (e t).symm.injective
      exact (hfrom a t).symm.trans ((congrArg (fun x => (D t).iCycles 0 (x t)) h).trans (hfrom b t))
    · intro a
      let x (t : Tuple ι p) := (D t).iCycles 0 (a t)
      let y (t : Tuple ι p) := e t (x t)
      have hy : C.d 0 1 y = 0 := by
        change Geo0702.CoverComplex.Spec.vertical F₂ U p 0 (fun t => e t (x t)) = 0
        rw [localCoordinates_d]
        funext t
        have h := congrArg (fun f => f (a t)) ((D t).iCycles_d 0 1)
        change (D t).d 0 1 (x t) = 0 at h
        change localCoordinates (R := F₂) (intersection U t) 1 ((D t).d 0 1 (x t)) = 0
        rw [h, map_zero]
      let c : C.cycles 0 := C.cyclesMk y 1 ((up ℕ).next_eq' rfl) hy
      refine ⟨c, funext fun t => ?_⟩
      apply (ModuleCat.mono_iff_injective ((D t).iCycles 0)).mp inferInstance
      have hi : C.iCycles 0 c = y := C.i_cyclesMk _ _ _ _
      rw [hfrom, hi]
      exact (e t).symm_apply_apply _
  exact (asIso (C.homologyπ 0)).toLinearEquiv.symm.toEquiv.trans
    ((Equiv.ofBijective fromFun hbij).trans (Equiv.piCongrRight fun t => (eπ t).toEquiv))

set_option maxHeartbeats 550000 in
private theorem columnCohomologyEquiv_pos_onCycle {P : Pair.{u}} (U : OpenCover P.space ι) (p n : ℕ)
    (a : (column F₂ U p).cycles (n+1)) (t : Tuple ι p) :
    columnCohomologyEquiv_pos U p n ((column F₂ U p).homologyπ (n+1) a) t =
      (relativeCochains F₂ F₂ (Geo0702.CoverComplex.Spec.pairOn P (intersection U t))).homologyπ
        ((n+1 : ℕ) : ℤ) (columnCycleAt U p (n+1) a t) := by
  let q := n+1
  let A := Geo0702.CoverComplex.Spec.pairOn P (intersection U t)
  let D := relativeCochains F₂ F₂ A
  let L := Geo0702.Augmentation.Spec.liftedRelative.{0,v,u} F₂ A
  let N := natRelative.{u,v} F₂ A
  let e := Geo0702.CoverComparison.Spec.lift.{0,v,u} F₂
  let r := embeddingUpNat
  let f := columnToLocal (R := F₂) U t
  let c := columnCycleAt U p q a t
  let a' := cyclesMap f q a
  let b := (L.restrictionCyclesIso r q (q+1) ((up ℕ).next_eq' rfl) rfl rfl
    ((up ℤ).next_eq' (by change (q : ℤ)+1 = ((q+1 : ℕ) : ℤ); omega))).hom a'
  let c' := ((D.sc (q : ℤ)).mapCyclesIso e).inv (ULift.up c)
  have hb : b = c' := by
    apply (ModuleCat.mono_iff_injective (L.iCycles (q : ℤ))).mp inferInstance
    have h₁ := congrArg (fun g => g a') (L.restrictionCyclesIso_hom_iCycles r q (q+1)
      ((up ℕ).next_eq' rfl) (j' := (q : ℤ)) rfl (k' := ((q+1 : ℕ) : ℤ)) rfl
      ((up ℤ).next_eq' (by change (q : ℤ)+1 = ((q+1 : ℕ) : ℤ); omega)))
    let W := D.sc (q : ℤ)
    have h₂' : (W.mapCyclesIso e).inv ≫ (W.map e).iCycles = e.map W.iCycles :=
      (Iso.inv_comp_eq (W.mapCyclesIso e)).2 (W.mapCyclesIso_hom_iCycles e).symm
    have h₂ := congrArg (fun g => g (ULift.up c)) h₂'
    change L.iCycles (q : ℤ) b = ULift.up ((N.iCycles q a').down) at h₁
    change L.iCycles (q : ℤ) c' = ULift.up (D.iCycles (q : ℤ) c) at h₂
    rw [h₁, h₂]
    have h₃ := congrArg (fun g => (g a).down) (cyclesMap_i f q)
    change (N.iCycles q a').down =
      (localCoordinates (R := F₂) (intersection U t) q).symm ((column F₂ U p).iCycles q a t) at h₃
    rw [h₃, columnCycleAt_val]
  have hπ := congrArg (fun g => g a') (L.homologyπ_restrictionHomologyIso_hom r n q (q+1)
    ((up ℕ).prev_eq' rfl) ((up ℕ).next_eq' rfl) (i' := (n : ℤ)) rfl
    (j' := (q : ℤ)) rfl (k' := ((q+1 : ℕ) : ℤ)) rfl
    ((up ℤ).prev_eq' (by change (n : ℤ)+1 = q; simp [q]))
    ((up ℤ).next_eq' (by change (q : ℤ)+1 = ((q+1 : ℕ) : ℤ); omega)))
  let W := D.sc (q : ℤ)
  have hmap : (W.mapCyclesIso e).inv ≫ (W.map e).homologyπ =
      e.map W.homologyπ ≫ (W.mapHomologyIso e).inv := by
    apply (cancel_mono (W.mapHomologyIso e).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq W.leftHomologyData e,
      ShortComplex.LeftHomologyData.mapCyclesIso_eq W.leftHomologyData e]
    simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, Functor.mapIso_hom,
      Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv]
    rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc, Iso.inv_hom_id_assoc]
    change e.map W.leftHomologyData.cyclesIso.hom ≫ e.map W.leftHomologyData.π ≫
      e.map W.leftHomologyData.homologyIso.inv = _
    rw [← e.map_comp_assoc, ← e.map_comp, Category.assoc,
      ← ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hc := congrArg (fun g => g (ULift.up c)) hmap
  change (nonnegativeHomologyIso L n).hom (N.homologyπ q a') =
    L.homologyπ (q : ℤ) b at hπ
  have he : L.homologyπ (q : ℤ) c' =
      ((D.sc (q : ℤ)).mapHomologyIso e).inv (ULift.up (D.homologyπ (q : ℤ) c)) := hc
  have hd := hπ.trans ((congrArg (fun x => L.homologyπ (q : ℤ) x) hb).trans he)
  have hn := congrArg (fun g => g a) (homologyπ_naturality f q)
  change homologyMap f q ((column F₂ U p).homologyπ q a) = N.homologyπ q a' at hn
  change ((natRelativeIso F₂ A n).inv
    (homologyMap f q ((column F₂ U p).homologyπ q a))).down = D.homologyπ (q : ℤ) c
  erw [hn]
  change (((D.sc (q : ℤ)).mapHomologyIso e).hom
    ((nonnegativeHomologyIso L n).hom (N.homologyπ q a'))).down = _
  erw [hd, Iso.inv_hom_id_apply]

private theorem columnCohomologyEquiv_zero_onCycle {P : Pair.{u}}
    (U : OpenCover P.space ι) (p : ℕ) (a : (column F₂ U p).cycles 0) (t : Tuple ι p) :
    columnCohomologyEquiv_zero U p ((column F₂ U p).homologyπ 0 a) t =
      (relativeCochains F₂ F₂ (pairOn P (intersection U t))).homologyπ
        0 (columnCycleAt U p 0 a t) := by
  change (relativeCochains F₂ F₂ (pairOn P (intersection U t))).homologyπ 0
    (columnCycleAt U p 0 ((asIso ((column F₂ U p).homologyπ 0)).inv
      ((column F₂ U p).homologyπ 0 a)) t) = _
  have ha : (asIso ((column F₂ U p).homologyπ 0)).inv
      ((column F₂ U p).homologyπ 0 a) = a :=
    Iso.hom_inv_id_apply (asIso ((column F₂ U p).homologyπ 0)) a
  rw [ha]

/-- In every nonnegative degree the column cohomology is the product of the
relative cohomology groups on all intersections. -/
def columnCohomologyEquiv {P : Pair.{u}} (U : OpenCover P.space ι) (p q : ℕ) :
    Specs.ColumnClassEquivalence (P := P) U p q :=
  match q with
  | 0 => columnCohomologyEquiv_zero U p
  | n+1 => columnCohomologyEquiv_pos U p n

theorem columnCohomologyEquiv_onCycle {P : Pair.{u}} (U : OpenCover P.space ι) (p q : ℕ)
    (a : (column F₂ U p).cycles q) (t : Tuple ι p) :
    columnCohomologyEquiv U p q ((column F₂ U p).homologyπ q a) t =
      (relativeCochains F₂ F₂ (pairOn P (intersection U t))).homologyπ
        (q : ℤ) (columnCycleAt U p q a t) := by
  cases q with
  | zero => exact columnCohomologyEquiv_zero_onCycle U p a t
  | succ n => exact columnCohomologyEquiv_pos_onCycle U p n a t

open private localCoordinates_value
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom

theorem columnCycleAt_eval {P : Pair.{u}} (U : OpenCover P.space ι) (p q : ℕ)
    (a : (column F₂ U p).cycles q) (t : Tuple ι p)
    (σ : Simplex (pairOn P (intersection U t)).space q) :
    relativeCocycleValue F₂ (pairOn P (intersection U t)) q
        (columnCycleAt U p q a t) (Finsupp.single σ 1) =
      ((column F₂ U p).iCycles q a t).val (simplexInclusion P (intersection U t) q σ) := by
  let A := pairOn P (intersection U t)
  let D := relativeCochains F₂ F₂ A
  let c := columnCycleAt U p q a t
  have h := localCoordinates_value (R := F₂) (intersection U t) q (D.iCycles (q : ℤ) c) σ
  have hcoord : localCoordinates (R := F₂) (intersection U t) q (D.iCycles (q : ℤ) c) =
      (column F₂ U p).iCycles q a t := by
    rw [show D.iCycles (q : ℤ) c = _ from columnCycleAt_val U p q a t,
      LinearEquiv.apply_symm_apply]
  rw [hcoord] at h
  have hvalue : relativeCocycleValue F₂ A q c (Finsupp.single σ 1) =
      Geo0702.Cohomology.Spec.relativeSimplexValue A q (D.iCycles (q : ℤ) c) σ := by
    unfold relativeCocycleValue Geo0702.Cohomology.Spec.relativeSimplexValue
    exact (P202.CohomologyPairs.quotient_identification F₂ F₂ A q
      (D.iCycles (q : ℤ) c) (Finsupp.single σ 1)).symm
  exact hvalue.trans h.symm

theorem columnCoordinates : Specs.columnCoordinates_type.{u,v} := by
  intro P ι _ U p q
  exact ⟨columnCycleAt U p q, columnCohomologyEquiv U p q,
    columnCycleAt_eval U p q, columnCohomologyEquiv_onCycle U p q⟩

end JointGeometry.ThomIso
