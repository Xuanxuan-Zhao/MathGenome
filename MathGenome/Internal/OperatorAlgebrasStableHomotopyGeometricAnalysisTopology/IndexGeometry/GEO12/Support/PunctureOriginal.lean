import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureOriginal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureMagnitude
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Matrix Topology
open Filter Set
namespace IndexGeometry.GEO12.YM.Puncture
open Gauge Geometry C601 CurvatureRegularityD0202
open Data
namespace PunctureOriginal
open private curvatureAt_congr from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureMagnitude
set_option maxHeartbeats 1000000
variable {M : Manifold} {n : ℕ} {U : Set M} {x : M}
  {A B : Form M n 1} {F H : Form M n 2} {u : M → Mat n}

private lemma curvature_change (o : IsOpen U) (s : SmoothOnForm U A)
    (c : Curvature U A F) (k : Curvature U B H) (h : FrameChange U u)
    (e : ∀ y ∈ U, ∀ v, part B y v = transform A u y v)
    (hx : x ∈ U) (v : Fin 2 → Tangent M x) :
    u x * H x v = F x v * u x := by
  have germ : ∀ᶠ y in 𝓝 x, ∀ w, part B y w = part (transformed A u) y w :=
    eventually_of_mem (o.mem_nhds hx) e
  rw [k.2 x hx, curvatureAt_congr germ, cov o s hx h, Fe o s hx,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    c.2 x hx, C601.curv, ← mul_assoc, ← mul_assoc, (h.2 x hx).2, one_mul]

private lemma algebra {g dg a b f df k dk : Mat n}
    (e : g * b = a * g + dg) (l : g * k = f * g)
    (m : dg * k + g * dk = df * g + f * dg) :
    g * (dk + b*k - k*b) = (df + a*f - f*a) * g := by
  rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc g k, e, l,
    show g * dk = df * g + f * dg - dg * k from eq_sub_of_add_eq' m,
    add_mul, mul_assoc a g, l, mul_assoc f g, e]
  noncomm_ring

private lemma smooth_eval (o : IsOpen U) (s : SmoothOnForm U F)
    (hx : x ∈ U) (v w : Tangent M x) :
    S x (pair F (extend x v) (extend x w)) :=
  CurvatureEstimate.pair_smooth (o.inter (isOpen_extChartAt_source x))
    (fun W hw hs => s W hw (hs.trans inter_subset_left)) ⟨hx,mem_extChartAt_source x⟩
    ((Transport.Native.extend_smooth x v).mono inter_subset_right)
    ((Transport.Native.extend_smooth x w).mono inter_subset_right)

private lemma first_change (g : RiemannianMetric M) (o : IsOpen U)
    (s : SmoothOnForm U A) (c : Curvature U A F) (k : Curvature U B H)
    (h : FrameChange U u) (e : ∀ y ∈ U, ∀ v, part B y v = transform A u y v)
    (hx : x ∈ U) (t v w : Tangent M x) :
    u x * first g B H x t v w = first g A F x t v w * u x := by
  have L := curvature_change o s c k h e (x := x) hx
  have E : u * pair H (extend x v) (extend x w) =ᶠ[𝓝 x]
      pair F (extend x v) (extend x w) * u := by
    filter_upwards [o.mem_nhds hx] with y hy
    exact curvature_change o s c k h e hy ![extend x v y, extend x w y]
  have D := dir_congr (X := extend x t) E
  have su := (gs o hx h).self_of_nhds
  rw [dir_mul su (smooth_eval o k.1 hx v w), dir_mul (smooth_eval o c.1 hx v w) su] at D
  simp only [dir, pair, ext_self] at D
  have T : u x * part B x t = part A x t * u x + diff u x t := by
    rw [e x hx, transform, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      (h.2 x hx).2, one_mul, one_mul]
  dsimp only [first]
  rw [mul_sub, mul_sub, L, L, sub_mul, sub_mul]
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (algebra T (L ![v,w]) D) rfl) rfl

private lemma adjoint_change (g : RiemannianMetric M) (o : IsOpen U)
    (s : SmoothOnForm U A) (c : Curvature U A F) (k : Curvature U B H)
    (h : FrameChange U u) (e : ∀ y ∈ U, ∀ v, part B y v = transform A u y v)
    (hx : x ∈ U) (w : Tangent M x) :
    u x * adjointTwo g B H x w = adjointTwo g A F x w * u x := by
  change u x * (-(∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
    first g B H x (basis x i) (basis x j) w)) =
    (-(∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
    first g A F x (basis x i) (basis x j) w)) * u x
  simp only [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, first_change g o s c k h e hx]

lemma exterior_ym {G : StructureGroup n} {p : Patch} (d : Data p G)
    {R : ℝ} (hr : R ≤ p.R) {B : Form p.M n 1} {H : Form p.M n 2}
    (ext : d.exterior B R 0) (k : Curvature (deleted p R) B H) :
    YangMillsOn (deleted p R) p.g B := by
  unfold Data.exterior at ext
  dsimp only at ext
  rw [← deleted_eq] at ext
  obtain ⟨u,su,hu,_⟩ := ext
  refine ⟨H,k,?_⟩
  intro x hx w
  obtain ⟨i,hi⟩ := mem_iUnion.mp (d.deleted_cover hr hx)
  let W := d.U i ∩ deleted p R
  have o : IsOpen W := (d.opened i).inter (deleted_open hr)
  obtain ⟨F,c,z⟩ := d.ym i
  have s : SmoothOnForm W (d.A i) :=
    fun V hv hs => d.potential i V hv (hs.trans inter_subset_left)
  have c' : Curvature W (d.A i) F :=
    ⟨fun V hv hs => c.1 V hv (hs.trans inter_subset_left), fun y hy => c.2 y hy.1⟩
  have k' : Curvature W B H :=
    ⟨fun V hv hs => k.1 V hv (hs.trans inter_subset_right), fun y hy => k.2 y hy.2⟩
  have h : FrameChange W (u i) := ⟨su i,fun y hy => G.unitary _ (hu i y hy).1⟩
  have t := adjoint_change p.g o s c' k' h (fun y hy => (hu i y hy).2)
    (x := x) ⟨hi,hx⟩ w
  rw [z x hi w, zero_mul] at t
  simpa only [← mul_assoc, (h.2 x ⟨hi,hx⟩).1, one_mul, mul_zero] using
    congrArg ((u i x)ᴴ * ·) t

end PunctureOriginal

namespace Limit

theorem original_exists {n : ℕ} {G : StructureGroup n} {p : Patch}
    (d : Data p G) (hd : d.decay) :
    ∃ a : ℝ, 0 < a ∧ a ≤ p.R ∧
      ∀ R : ℝ, 0 < R → R < a → ∃ A F, original d R A F := by
  obtain ⟨a,ha,hp,h⟩ := d.smallFrames_of_decay hd
  refine ⟨a,ha,hp,?_⟩
  intro R hR hr
  obtain ⟨_,A,s,l,e,_⟩ := (h R hR hr 1 one_pos).exists
  have b := hr.le.trans hp
  have o := deleted_open b
  have c : Curvature (deleted p R) A (C601.F o s) := by
    refine ⟨Fs o s,?_⟩
    intro x hx v
    rw [Fe o s hx, C601.curv]
  exact ⟨A,_,e,s,l,c,PunctureOriginal.exterior_ym d b e c⟩

end Limit
end IndexGeometry.GEO12.YM.Puncture
