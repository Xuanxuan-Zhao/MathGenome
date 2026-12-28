import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BParallel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInduced
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Bundles.C5_2
open SmoothManifolds ModelData Specs.Geo0702.Core.Principal
open BParallel ConnectionCharts Induced Set FormData
open scoped Topology
open private dr_ad dr_theta induced_ev md_pull pull_one from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInduced
noncomputable section
universe u v
set_option maxHeartbeats 1000000
variable {n d r : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G]
  [Group G] [TopologicalSpace P] {S : Manifold n .euclidean M}
  {L : Manifold d .euclidean G} {H : LieStructure L}
  {T : Line.{u}} {B : SmoothPrincipalBundle S L H P} (ω : PrincipalConnection B)
  {ι : Type v} (C : Cover B ι) (R : Rep L r)

private theorem columnEquation (g : G) (X : PrincipalLieAlgebra L)
    (Y : TangentData.TangentSpace L g)
    (h : principalAdjoint H g⁻¹ X + theta H g Y = 0) (w : Fin r → ℝ) :
    (val₁ (md R.entries) g Y).mulVec w +
      (dr R X).mulVec ((val₀ R.entries g).mulVec w) = 0 := by
  have e := congrArg (differentialRep R) h
  rw [map_add, map_zero] at e
  change dr R _ + dr R _ = 0 at e
  rw [dr_ad H, dr_theta H, inv_inv] at e
  have k := congrArg (fun A => val₀ R.entries g * A) e
  have inv : val₀ R.entries g * val₀ R.entries g⁻¹ = 1 := by
    rw [← R.mul, mul_inv_cancel, R.one]
  rw [mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inv, Matrix.one_mul,
    ← Matrix.mul_assoc, inv, Matrix.one_mul, mul_zero, add_comm] at k
  rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, k, Matrix.zero_mulVec]

private theorem localEquation {f : Time.{u} → P} (hf : IsSmooth T.T B.totalManifold f)
    (t : Time.{u}) (hor : ∀ v, principalOneForm B ω.form (f t)
      (differential T.T B.totalManifold f hf t v) = 0)
    (z : Param C T.T) (e : z.point =ᶠ[𝓝 t] f) : Equation T ω C R z.i z.a z.ha z.g z.hg t := by
  intro v w
  have h := (test_germ (principalOneForm B ω.form) z.smooth hf e v).trans (hor v)
  have hc : Compatible C 1 (ConnectionCharts.restrict C ω.form) :=
    (ConnectionCharts.connection B C).1 ω
  have hz : z.valAt 1 (ConnectionCharts.restrict C ω.form) t v = 0 := by
    rw [← glued_test hc]
    exact (determined (C := C) (conn_laws ω) rfl _ _).symm.trans h
  unfold Param.valAt ConnectionCharts.gauge at hz
  rw [one_smul] at hz
  rw [md_pull, pull_one, induced_ev]
  exact columnEquation (H := H) R _ _ _ hz w

private theorem solves {y : ℝ → P} {a b : ℝ} (h : Horizontal T B ω y a b) :
    Solves T ω C R y a b := by
  induction h with
  | point => exact .point _
  | join _ _ l r => exact .join l r
  | single lt h =>
    obtain ⟨f,hf,ef,hor⟩ := h
    refine .single lt ⟨f,hf,ef,fun t ht => ⟨?_,?_⟩⟩
    · let z := (chosen C (f ⟨t⟩)).pre hf
      exact ⟨z.i,z.a,z.g,z.ha,z.hg,(chosen_eq C (f ⟨t⟩)).comp_tendsto (hf ⟨t⟩).1⟩
    · intro i c g hc hg e
      exact localEquation ω C R hf _ (hor t ht) ⟨i,c,hc,g,hg⟩ e

private def actionEquiv (g : G) : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) where
  toLinearMap := (val₀ R.entries g).mulVecLin
  invFun := (val₀ R.entries g⁻¹).mulVec
  left_inv w := by
    change (val₀ R.entries g⁻¹).mulVec ((val₀ R.entries g).mulVec w) = w
    rw [Matrix.mulVec_mulVec, ← R.mul, inv_mul_cancel, R.one, Matrix.one_mulVec]
  right_inv w := by
    change (val₀ R.entries g).mulVec ((val₀ R.entries g⁻¹).mulVec w) = w
    rw [Matrix.mulVec_mulVec, ← R.mul, mul_inv_cancel, R.one, Matrix.one_mulVec]

theorem associated : associatedType.{u,v} := by
  intro n d r M G P _ _ _ _ S L H T B ω ι C R x a b
  refine ⟨fun _ h => solves ω C R h.1, ?_⟩
  intro hx p q hp hq
  obtain ⟨y,hy,ey⟩ := existence B ω hx p hp
  obtain ⟨k,ek,_⟩ := API.uniqueAction B.toPrincipalBundle q (y b)
    (hq.trans (hy.2 (right_mem_Icc.mpr hy.1.le)).symm)
  refine ⟨actionEquiv R k, ?_, ?_⟩
  · rintro g h ⟨z,hz,ez,ez'⟩ w
    have eq := BParallel.unique (equivariant hy g) hz (by simp [ey,ez])
    have he : B.action.act q (k*g) = B.action.act q h := by
      rw [← B.action.act_mul,ek]
      exact (eq (right_mem_Icc.mpr hy.1.le)).trans ez'
    have kh := (API.uniqueAction B.toPrincipalBundle q _ (B.proj_act q h).symm).unique he rfl
    change (val₀ R.entries k).mulVec _ = _
    rw [Matrix.mulVec_mulVec, ← R.mul, kh]
  · intro F hF
    apply LinearEquiv.ext
    intro w
    have e := hF 1 k ⟨y,hy,ey.trans (B.action.act_one p).symm,ek.symm⟩ w
    rw [R.one, Matrix.one_mulVec] at e
    exact e

theorem result : resultType.{u,v} :=
  ⟨line, parallel, glue, Induced.gauge, associated, Induced.sum, Induced.complex⟩
end
end JointTopology.Bundles.C5_2
