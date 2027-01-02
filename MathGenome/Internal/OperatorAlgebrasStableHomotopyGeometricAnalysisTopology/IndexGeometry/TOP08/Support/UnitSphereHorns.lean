import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.UnitSphereHorns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.UnitSphereGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.VectorPaths
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SingularPathPullback
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory HomotopicalAlgebra SSet
open scoped ContinuousMap Simplicial unitInterval SSet.modelCategoryQuillen
namespace IndexGeometry.TOP08.Stable.UnitSphere
open Ordered Support.UnitSphereGeometry VectorPaths JointTopology.Bundles.Grass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

theorem smallLifts (n : ℕ) : Extension.SmallLifts (TopCat.toSSet.map (proj n)) := by
  intro i b
  let e := TopCat.toSSetObjEquiv (Total n) i
  refine small_of_injective (f := fun x : {x // (TopCat.toSSet.map (proj n)).app i x = b} =>
    fun t => (e x.val t).down) ?_
  intro x y h
  apply Subtype.ext
  apply e.injective
  exact ContinuousMap.ext fun t => ULift.ext (congrFun h t)

private lemma positive_square (v : Seq) (N : ℕ) (hv : ∀ i, N ≤ i → v i = 0)
    (hn : v ≠ 0) : 0 < square v := by
  rw [square_eq_sum v N hv]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have lt : i < N := lt_of_not_ge fun h => hi (hv i h)
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨⟨i,lt⟩,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

private theorem normalizeAt {n : ℕ} {Y : Type} [TopologicalSpace Y]
    (h : C(Y × I, PlaneSpace n)) (a : C(Y, Total n))
    (ha : ∀ y, proj n (a y) = h (y,0)) (d : C(Y,I))
    (N : ℕ) (w : Y → Seq) (cw : Continuous w)
    (bound : ∀ y i, N ≤ i → w y i = 0) (pos : ∀ y, 0 < square (w y))
    (memw : ∀ y, w y ∈ (h (y,d y)).down.space)
    (fixw : ∀ y, d y = 0 → w y = vec (a y)) :
    ∃ k : C(Y, Total n), (∀ y, d y = 0 → k y = a y) ∧
      ∀ y, proj n (k y) = h (y,d y) := by
  let F : C(Y × I, Plane ℝ (n+3) ⊤) :=
    ⟨fun z => (h z).down, continuous_uliftDown.comp h.continuous⟩
  have cs : Continuous fun y => square (w y) := by
    have he : (fun y => square (w y)) = fun y => ∑ i : Fin N, (w y i.val)^2 :=
      funext fun y => square_eq_sum (w y) N (bound y)
    rw [he]
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i.val).comp cw).pow 2
  let c (y : Y) : ℝ := (Real.sqrt (square (w y)))⁻¹
  have cc : Continuous c := cs.sqrt.inv₀ fun y => (Real.sqrt_pos.2 (pos y)).ne'
  let k : C(Y, Total n) := ⟨fun y => ULift.up ⟨(F (y,d y), c y • w y), by
    constructor
    · exact Submodule.smul_mem _ _ (memw y)
    · rw [scaled]
      unfold c
      rw [inv_pow,Real.sq_sqrt (pos y).le,inv_mul_cancel₀ (pos y).ne']⟩,
    by
      apply Continuous.comp continuous_uliftUp
      apply Continuous.subtype_mk
      exact (F.continuous.comp (continuous_id.prodMk d.continuous)).prodMk (cc.smul cw)⟩
  refine ⟨k,?_,fun y => rfl⟩
  intro y hy
  apply ULift.ext
  apply Subtype.ext
  apply Prod.ext
  · change (h (y,d y)).down = _
    rw [hy,← ha]
    rfl
  · have hw := fixw y hy
    change c y • w y = vec (a y)
    simp [c,hw,show square (vec (a y)) = 1 from (a y).down.property.2]

/-- Lift to the prescribed time along a compact family of paths. -/
private theorem liftAt {n : ℕ} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (h : C(Y × I, PlaneSpace n)) (a : C(Y, Total n))
    (ha : ∀ y, proj n (a y) = h (y,0)) (d : C(Y,I)) :
    ∃ k : C(Y, Total n), (∀ y, d y = 0 → k y = a y) ∧
      ∀ y, proj n (k y) = h (y,d y) := by
  let F : C(Y × I, Plane ℝ (n+3) ⊤) :=
    ⟨fun z => (h z).down, continuous_uliftDown.comp h.continuous⟩
  obtain ⟨N,g,hg⟩ := TOP05.Grassmann.reduction.1 ℝ (n+3) _ F
  have eq (z) : (g z).space = (F z).space := congrArg Plane.space (hg z)
  obtain ⟨T⟩ := transport g
  let v (y : Y) : (g (y,0)).space := ⟨vec (a y),by
    rw [eq]
    exact mem (z := h (y,0)) ⟨a y,ha y⟩⟩
  let u (y : Y) := motion T y 0 (d y) (v y)
  let w (y : Y) : Seq := (u y).val
  have cw : Continuous w :=
    (T.joint id (fun _ => 0) d v continuous_id continuous_const d.continuous
      ((g.continuous.comp (continuous_id.prodMk continuous_const)).prodMk
        (cv.comp a.continuous))).snd
  have bound (y) := bounded _ _ (u y).property
  have pos (y) : 0 < square (w y) := by
    apply positive_square _ N (bound y)
    intro hz
    have hu : u y = 0 := Subtype.ext hz
    have hv : v y = 0 := (motion T y 0 (d y)).injective (hu.trans (map_zero _).symm)
    have h0 : vec (a y) = 0 := congrArg Subtype.val hv
    have hs : square (vec (a y)) = 1 := (a y).down.property.2
    rw [h0] at hs
    simp [square] at hs
  refine normalizeAt h a ha d N w cw bound pos ?_ ?_
  · intro y
    change w y ∈ (F (y,d y)).space
    rw [← eq]
    exact (u y).property
  · intro y hy
    change (T.move y 0 (d y) (v y)).val = _
    rw [hy,T.same]

open KTheoryFoundations.Homotopy.SingularPathPullback
open private HornBody hornDepth hornDepth_nonneg hornDepth_le_one hornDepth_continuous
  hornDepth_horn exists_hornRetraction hornRetraction hornRetraction_at_depth
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SingularPathPullback

private theorem realizedHorn (n m : ℕ) (i : Fin (m+2)) :
    HasLiftingProperty (SSet.toTop.map (Λ[m+1,i]).ι) (proj n) := by
  constructor
  intro a f sq
  let D := |(Δ[m+1] : Base)|
  let e : D ≃ₜ HornBody m := SimplexCategory.toTopHomeo ⦋m+1⦌
  let d : C(HornBody m,I) :=
    ⟨fun x => ⟨hornDepth i x,hornDepth_nonneg i x,hornDepth_le_one i x⟩,
      (hornDepth_continuous i).subtype_mk _⟩
  obtain ⟨r,hr,hrd⟩ := exists_hornRetraction.{1} i
  let H : C(HornBody m × I,PlaneSpace n) :=
    ⟨fun z => f (e.symm (hornRetraction i z.swap)),by fun_prop⟩
  have start (x : HornBody m) : proj n ((a.hom.comp r) x) = H (x,0) := by
    change proj n (a (r x)) = f (e.symm (hornRetraction i (0,x)))
    rw [← hr x,e.symm_apply_apply]
    exact ConcreteCategory.congr_hom sq.w (r x)
  obtain ⟨k,hk,hproj⟩ := liftAt H (a.hom.comp r) start d
  let L : D ⟶ Total n := TopCat.ofHom (k.comp (e : C(D,HornBody m)))
  refine CommSq.HasLift.mk' { l := L, fac_left := ?_, fac_right := ?_ }
  · apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro y
    let x := e (SSet.toTop.map (Λ[m+1,i]).ι y)
    change k x = a y
    exact (hk x (Subtype.ext (hornDepth_horn i y))).trans (congrArg a (hrd y))
  · apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change proj n (k (e x)) = f x
    rw [hproj]
    change f (e.symm (hornRetraction i (d (e x),e x))) = f x
    rw [show hornRetraction i (d (e x),e x) = e x from hornRetraction_at_depth i (e x),
      e.symm_apply_apply]

theorem horns (n : ℕ) : Fibration (TopCat.toSSet.map (proj n)) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro U V l hl
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hl
  obtain ⟨m,⟨i⟩⟩ := hl
  exact (sSetTopAdj.hasLiftingProperty_iff _ _).mp (realizedHorn n m i)

end IndexGeometry.TOP08.Stable.UnitSphere
