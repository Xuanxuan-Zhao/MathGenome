import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceDual
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TraceClass
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Topologies
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace IndexGeometry.AN10.TraceDual
open TraceClass InnerProductSpace
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem pairing_theta (T : H →L[ℂ] H) (x y : H) :
    pairing T (theta x y) = inner ℂ y (T x) := (rankFormula H x y T).2

theorem ext_theta {f g : S₁ H →L[ℂ] ℂ}
    (h : ∀ x y, f (theta x y) = g (theta x y)) : f = g := by
  ext s
  obtain ⟨x,y,_,_,hs⟩ := expansion H s
  apply (hs.map f f.continuous).unique
  exact (hs.map g g.continuous).congr_fun fun i => h _ _

def traceIsometry : (H →L[ℂ] H) →ₗᵢ[ℂ] (S₁ H →L[ℂ] ℂ) where
  toFun := pairing
  map_add' A B := by
    apply ext_theta
    intro x y
    simp only [add_apply, pairing_theta, inner_add_right]
  map_smul' c A := by
    apply ext_theta
    intro x y
    simp only [RingHom.id_apply, smul_apply, pairing_theta,
      inner_smul_right, smul_eq_mul]
  norm_map' T := by
    apply le_antisymm
    · exact (pairing T).opNorm_le_bound (norm_nonneg T)
        (fun s => (estimates H s T T).2.2.2.2.2.2)
    apply T.opNorm_le_bound (norm_nonneg _)
    intro x
    rw [← (toDual ℂ H).norm_map (T x)]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    rw [toDual_apply_apply, norm_inner_symm, ← pairing_theta, mul_assoc,
      ← (rankFormula H x y T).1]
    exact (pairing T).le_opNorm _

private def form (f : S₁ H →L[ℂ] ℂ) : H →L⋆[ℂ] H →L[ℂ] ℂ := by
  refine LinearMap.mkContinuous₂
    ({ toFun := fun y => { toFun := fun x => f (theta x y)
                           map_add' := ?_
                           map_smul' := ?_ }
       map_add' := ?_
       map_smul' := ?_ } : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) ‖f‖ ?_
  · intro x z
    rw [← map_add]
    apply congrArg f
    apply TraceClass.ext
    exact DFunLike.congr_fun (map_add (rankOne ℂ) x z) _
  · intro c x
    rw [RingHom.id_apply, ← map_smul]
    apply congrArg f
    apply TraceClass.ext
    exact DFunLike.congr_fun (map_smul (rankOne ℂ) c x) _
  · intro y z
    apply LinearMap.ext
    intro x
    change f (theta x (y+z)) = f (theta x y) + f (theta x z)
    rw [← map_add]
    apply congrArg f
    exact TraceClass.ext (map_add (rankOne ℂ x) y z)
  · intro c y
    apply LinearMap.ext
    intro x
    change f (theta x (c • y)) = starRingEnd ℂ c • f (theta x y)
    rw [← map_smul]
    apply congrArg f
    exact TraceClass.ext (map_smulₛₗ (rankOne ℂ x) c y)
  · intro y x
    change ‖f (theta x y)‖ ≤ _
    rw [mul_assoc, mul_comm ‖y‖, ← (rankFormula H x y 0).1]
    exact f.le_opNorm _

theorem traceSurjective : Function.Surjective (traceIsometry (H := H)) := by
  intro f
  refine ⟨ContinuousLinearMap.adjoint (continuousLinearMapOfBilin (form f)), ?_⟩
  apply ext_theta
  intro x y
  exact (pairing_theta _ x y).trans
    ((ContinuousLinearMap.adjoint_inner_right _ y x).trans
      (continuousLinearMapOfBilin_apply (form f) y x))

theorem duality : Spec.duality.{u} := by
  intro H _ _ _
  exact ⟨LinearIsometryEquiv.ofSurjective traceIsometry traceSurjective, fun _ _ => rfl⟩

private theorem induced_le {X I J : Type*} (a : X → I → ℂ) (b : X → J → ℂ)
    (h : ∀ j, ∃ i, ∀ x, a x i = b x j) :
    TopologicalSpace.induced a Pi.topologicalSpace ≤
      TopologicalSpace.induced b Pi.topologicalSpace := by
  let _ := TopologicalSpace.induced a Pi.topologicalSpace
  have ha : Continuous a := continuous_induced_dom
  apply Continuous.le_induced
  apply continuous_pi
  intro j
  obtain ⟨i,hi⟩ := h j
  simp_rw [← hi]
  exact (continuous_apply i).comp ha

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem square_iff (x : ℕ → H) : Square x ↔ Memℓp x 2 := by
  simpa [Square] using (memℓp_gen_iff (f := x) (p := 2) (by norm_num)).symm

theorem weakStar : Spec.weakStar.{u} := by
  intro H _ _ _
  unfold C05.Spec.ultraweak
  apply le_antisymm
  · apply induced_le
    intro s
    obtain ⟨x,y,hx,hy,hs⟩ := expansion H s
    obtain ⟨t,ht,h⟩ := convergence H x y hx hy
    have e := hs.unique ht
    subst t
    exact ⟨(⟨x,(square_iff x).mp hx⟩, ⟨y,(square_iff y).mp hy⟩), fun T => (h T).tsum_eq⟩
  · apply induced_le
    rintro ⟨x,y⟩
    obtain ⟨s,_,h⟩ := convergence H x y ((square_iff _).mpr (lp.memℓp x))
      ((square_iff _).mpr (lp.memℓp y))
    exact ⟨s, fun T => (h T).tsum_eq.symm⟩

def traceBilin : (H →L[ℂ] H) →ₗ[ℂ] S₁ H →ₗ[ℂ] ℂ :=
  (ContinuousLinearMap.coeLM ℂ).comp traceIsometry.toLinearMap

theorem functionals : Spec.functionals.{u} := by
  intro H _ _ _ f
  rw [weakStar H]
  let B := traceBilin (H := H)
  constructor
  · intro hf
    let g : WeakBilin B →L[ℂ] ℂ := { toLinearMap := f, cont := hf }
    obtain ⟨s,hs⟩ := LinearMap.dualEmbedding_surjective B g
    exact ⟨s, fun T => DFunLike.congr_fun hs.symm T⟩
  · rintro ⟨s,hs⟩
    rw [funext hs]
    exact WeakBilin.eval_continuous B s

end IndexGeometry.AN10.TraceDual
