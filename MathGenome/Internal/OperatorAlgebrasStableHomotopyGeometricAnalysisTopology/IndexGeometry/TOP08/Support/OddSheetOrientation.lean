import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddSheetOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedSum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedNull
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.OddSheetOrientation
open IndexGeometry.TOP08.Geometry FramedSumSpec IntersectionSpec
open FramedNull (columns columns_apply frameParity frameParity_constant sphere_connected
  frame_det_general change_det)
open FramedSum (flipFirst flip_det spanning_det)
open IntersectionFundamental (mat sign_mul)
open private mat_id from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedNull
open scoped Manifold ContDiff Topology Classical
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
  {R : NormalMapSpec.Representative m A} {b : R.M} {P : Space} {S : Sphere P}
  {a : Core S R b} {N : Fin P.dim → P → E R.M.dim}

private def reverseFirst {k l : ℕ} {Y : Type} (V : Fin k → Y → E l) (i : Fin k) (x : Y) :=
  if i.val = 0 then -V i x else V i x

private theorem reverse_sum {k l : ℕ} {Y : Type} (V : Fin k → Y → E l) (x : Y) (r : E k) :
    ∑ i, r i • reverseFirst V i x = ∑ i, flipFirst k r i • V i x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change r i • reverseFirst V i x = (if i.val = 0 then -r i else r i) • V i x
  unfold reverseFirst
  split <;> simp

private theorem reverse_framing (sm : GEO12.Smooth P R.M (baseMap a.lift))
    (fr : Framing a.lift N) : Framing a.lift (reverseFirst N) := by
  constructor
  · intro i
    by_cases hi : i.val = 0
    · simp only [reverseFirst, ite_eq_left hi]
      intro x
      have hp := Bundle.contMDiffAt_totalSpace.mp (fr.1 i x)
      apply Bundle.contMDiffAt_totalSpace.mpr
      refine ⟨hp.1, hp.2.neg.congr_of_eventuallyEq ?_⟩
      let e := IntersectionFundamental.triv (M := R.M) (baseMap a.lift x)
      have hmem : ∀ᶠ y in 𝓝 x, baseMap a.lift y ∈ e.baseSet :=
        sm.continuous.continuousAt.preimage_mem_nhds
          (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))
      filter_upwards [hmem] with y hy
      exact (e.linear ℝ hy).map_neg (N i y)
    · simp only [reverseFirst, ite_eq_right hi]
      exact fr.1 i
  · intro x
    have hb : Function.Bijective (fun z : E P.dim × E P.dim => (z.1, flipFirst P.dim z.2)) :=
      Function.Bijective.prodMap Function.bijective_id (flipFirst _).bijective
    convert (fr.2 x).comp hb using 1
    funext z
    rw [reverse_sum]
    rfl

private theorem reverse_extends (ex : Extends a N) : Extends a (reverseFirst N) := by
  obtain ⟨j,T,ct,edge⟩ := ex
  refine ⟨j, fun y => ((LinearEquiv.refl ℝ _).prodCongr
    ((flipFirst P.dim).prodCongr (LinearEquiv.refl ℝ _))).trans (T y), ?_, ?_⟩
  · intro Y _ p v hv l r z
    exact ct Y p v hv l
      ⟨_,(flipFirst _).toLinearMap.continuous_of_finiteDimensional.comp r.continuous⟩ z
  · intro x w t r v z u hu
    rw [reverse_sum]
    exact edge x w t (flipFirst _ r) v z u hu

private theorem reverse_parity (h : P.dim + P.dim = R.M.dim)
    (fr : Framing a.lift N) (x : P) :
    frameParity h S a.lift (reverseFirst N) x = -frameParity h S a.lift N x := by
  let T := (flipFirst P.dim).toLinearMap.toContinuousLinearMap
  let C := columns (fun i => N i x)
  let D := derivative a.lift x
  have cols : columns (fun i => reverseFirst N i x) = C.comp T := by
    apply ContinuousLinearMap.ext
    intro r
    unfold C
    rw [ContinuousLinearMap.comp_apply, columns_apply, columns_apply]
    exact reverse_sum N x r
  have he : (block h D (C.comp T)).det = (block h D C).det * (-1) := by
    have ht : (mat T).det = -1 := flip_det (by have := S.pos; omega)
    have e := change_det h D C (ContinuousLinearMap.id ℝ _) T
    rw [mat_id, ht, one_mul] at e
    exact e
  have nz : (block h D C).det ≠ 0 := frame_det_general h fr x
  unfold frameParity
  rw [cols, he, sign_mul nz (by norm_num : (-1:ℝ) ≠ 0), show sign (-1) = -1 by norm_num [sign]]
  simp [C,D]

private theorem position {n : ℕ} {u : Fin n → P → R.M} (pos : MiddleSpec.Position P R.M u)
    (i : Fin n) (eq : ∀ x, baseMap a.lift x = u i x) :
    (∀ x y, x ≠ y → baseMap a.lift x = baseMap a.lift y →
      ∀ w : E R.M.dim, ∃ v t : E P.dim, derivative a.lift x v - derivative a.lift y t = w) ∧
    (∀ x y z, baseMap a.lift x = baseMap a.lift y → baseMap a.lift x = baseMap a.lift z →
      x = y ∨ x = z ∨ y = z) := by
  unfold derivative
  rw [funext eq]
  constructor
  · intro x y ne hit
    let p : Fin 2 → Fin n × P := ![(i,x),(i,y)]
    have inj : Function.Injective p := by
      intro j k
      fin_cases j <;> fin_cases k <;> simp [p, ne, Ne.symm ne]
    apply pos.2.1 p inj
    intro j k
    fin_cases j <;> fin_cases k <;> simp [p, hit]
  · intro x y z xy xz
    by_contra! hn
    obtain ⟨hxy,hxz,hyz⟩ := hn
    let p : Fin 3 → Fin n × P := ![(i,x),(i,y),(i,z)]
    have inj : Function.Injective p := by
      intro j k
      fin_cases j <;> fin_cases k <;>
        simp [p,hxy,hxz,hyz,Ne.symm hxy,Ne.symm hxz,Ne.symm hyz]
    apply pos.2.2 p inj
    intro j k
    fin_cases j <;> fin_cases k <;> simp [p, ← xy, ← xz]

theorem orient : OddSheetOrientationSpec.statement := by
  intro X A m R inst b P S _odd h a N fr ex n u pos i eq
  have imm : GEO12.Immersion P R.M (baseMap a.lift) := by
    rw [funext eq]
    exact (pos.1 i).1
  have inside : Set.range a.lift ⊆ interiorLift b := by
    rintro _ ⟨x,rfl⟩
    change baseMap a.lift x ∈ R.M.model.interior R.M
    rw [eq]
    exact (pos.1 i).2 x
  obtain ⟨span,simple⟩ := position (a := a) pos i eq
  have build (V : Fin P.dim → P → E R.M.dim) (fv : Framing a.lift V)
      (ev : Extends a V) (ok : ∀ x, frameParity h S a.lift V x = 1) :
      ∃ s : Sheet S R b h, s.toCore = a :=
    ⟨⟨a,inside,imm,V,fv,ok,ev,fun x y ne hit =>
      spanning_det h _ _ (span x y ne hit),simple⟩,rfl⟩
  let : ConnectedSpace P := sphere_connected S
  obtain ⟨x⟩ := (inferInstance : Nonempty P)
  have same (y : P) := frameParity_constant S h imm.1 fr y x
  by_cases good : frameParity h S a.lift N x = 1
  · exact build N fr ex (fun y => (same y).trans good)
  have neg : frameParity h S a.lift N x = -1 := by
    unfold frameParity chartSign sign at good ⊢
    split_ifs at * <;> norm_num at *
  apply build (reverseFirst N) (reverse_framing (a := a) imm.1 fr) (reverse_extends ex)
  intro y
  rw [reverse_parity (a := a) h fr, same, neg, neg_neg]

end IndexGeometry.TOP08.OddSheetOrientation
