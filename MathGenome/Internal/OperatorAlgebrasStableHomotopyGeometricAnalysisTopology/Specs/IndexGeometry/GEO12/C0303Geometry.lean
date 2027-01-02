import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC03_03

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set Filter
namespace IndexGeometry.GEO12.Heat.Radial.C0303
open Geometry Sobolev
section Frames

private theorem orthogonal_basis {V : Type} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (g : InnerProductSpace.Core ℝ V) :
    ∃ c : Module.Basis (Fin n) ℝ V, ∀ i j, g.inner (c i) (c j) =
      if i = j then 1 else 0 := by
  letI : InnerProductSpace.Core ℝ V := g
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore g.toCore
  let : FiniteDimensional ℝ V := Module.Finite.of_basis b
  have e : Module.finrank ℝ V = n := by rw [Module.finrank_eq_card_basis b,Fintype.card_fin]
  let c := (stdOrthonormalBasis ℝ V).reindex (finCongr e)
  refine ⟨c.toBasis,fun i j => ?_⟩
  exact orthonormal_iff_ite.mp c.orthonormal i j

variable {M : Manifold} (g : RiemannianMetric M) (y : M)

theorem frame_exists : ∃ b : Frame M y, orthonormal g y b := by
  let G : InnerProductSpace.Core ℝ (Tangent M y) :=
    { inner := fun v w => g.g y v w
      conj_inner_symm := fun v w => g.symm y w v
      re_inner_nonneg := fun v => by
        by_cases hv : v = 0
        · simp [hv]
        exact (g.positive y v hv).le
      add_left := fun v w z => by rw [map_add]; rfl
      smul_left := fun v w c => by rw [map_smul]; rfl
      definite := fun v hv => by
        by_contra h
        exact (g.positive y v h).ne' hv }
  obtain ⟨b,hb⟩ := orthogonal_basis (basis y) G
  refine ⟨b,?_⟩
  unfold orthonormal
  ext i j
  rw [Matrix.one_apply]
  exact hb i j

end Frames

variable {M : Manifold} {E : SmoothBundle M ℂ}
  (A : Data E) {r₀ : ℝ} (N : Normal A.g r₀)

def radialVector {x y : M} (h : tube A N x y) : Tangent M x :=
  let v := (N.e y).symm x
  (N.e y).right_inv h.1 ▸
    (show Tangent M (N.e y v) from mfderiv 𝓘(ℝ, X M) M.model (N.e y) v v)

def radialFormula (y : M) (s : Field E) (x : M) (h : tube A N x y)
    (b : Frame M y) : E.fiber x :=
  let v := (N.e y).symm x
  let δ := deriv (fun t : ℝ => Real.log (jac A N y (t • v) b)) 1
  covD A.D s x (radialVector A N h) + ((δ / 2 : ℝ) : ℂ) • s x

def radialOp (y : M) (s : Field E) : Field E := fun x =>
  if h : tube A N x y then radialFormula A N y s x h (frame_exists A.g y).choose else 0

def centeredExp (b : ∀ x, Frame M x) (p : M × X M) :=
  N.e p.1 ((b p.1).equivFun.symm p.2)

def extendedRadius (a d : M) (p : ℝ × X M × X M) : ℝ :=
  let x := (chart a).symm p.2.1
  let y := (chart d).symm p.2.2
  if tube A N x y then radius A.g y ((N.e y).symm x) else r₀

abbrev patchTime (E : SmoothBundle M ℂ) (a d : M) :=
  Ioi (0:ℝ) ×ˢ domain E a univ ×ˢ domain E d univ

structure Properties : Prop where
  symmetry : ∀ x y, tube A N x y → tube A N y x ∧
    radius A.g y ((N.e y).symm x) = radius A.g x ((N.e x).symm y)
  center : ∀ y, N.e y 0 = y
  normalized : ∀ y b, orthonormal A.g y b → jac A N y 0 b = 1
  joint : ∀ a (b : ∀ x, Frame M x), FrameOn M (chart a).source b →
    (∀ x, orthonormal A.g x (b x)) →
    ∀ p : M × X M, p.1 ∈ (chart a).source → Real.sqrt (∑ i, p.2 i ^ 2) < N.R →
      ContinuousAt (centeredExp A N b) p ∧
      ∀ d, centeredExp A N b p ∈ (chart d).source →
        ContDiffAt ℝ ∞ (fun q : X M × X M =>
          chart d (centeredExp A N b ((chart a).symm q.1,q.2))) (chart a p.1,p.2)
  inverseSmooth : ∀ a (b : ∀ x, Frame M x), FrameOn M (chart a).source b →
    (∀ x, orthonormal A.g x (b x)) →
    ∀ d x y, tube A N x y → y ∈ (chart a).source → x ∈ (chart d).source →
      let v := fun p : X M × X M =>
        (N.e ((chart a).symm p.2)).symm ((chart d).symm p.1)
      ContDiffAt ℝ ∞ (fun p => (b ((chart a).symm p.2)).equivFun (v p))
        (chart d x, chart a y) ∧
      ContDiffAt ℝ ∞ (fun p => jac A N ((chart a).symm p.2) (v p)
        (b ((chart a).symm p.2))) (chart d x, chart a y)
  positive : ∀ x y, tube A N x y → ∀ b, 0 < jac A N y ((N.e y).symm x) b
  independent : ∀ x y, tube A N x y → ∀ b c, orthonormal A.g y b →
    orthonormal A.g y c → jac A N y ((N.e y).symm x) b = jac A N y ((N.e y).symm x) c
  continuous : ∀ a d, ContinuousOn (extendedRadius A N a d) (patchTime E a d)
  square : ∀ a d p, p ∈ patchTime E a d → extendedRadius A N a d p < r₀ →
    ContDiffWithinAt ℝ ∞ (fun q => extendedRadius A N a d q ^ 2) (patchTime E a d) p
  compact : ∀ c : ℝ, 0 ≤ c → c < r₀ → IsCompact {p : M × M |
    tube A N p.1 p.2 ∧ radius A.g p.2 ((N.e p.2).symm p.1) ≤ c}
  formula : ∀ y s x (h : tube A N x y) b, orthonormal A.g y b →
    radialOp A N y s x = radialFormula A N y s x h b
  outside : ∀ y s x, ¬tube A N x y → radialOp A N y s x = 0

def normalGeometryType : Prop :=
  ∀ {B : Manifold} {F : SmoothBundle B ℂ} (D : Data F) (_μ : Volume D.g)
    {r : ℝ} (P : Normal D.g r), Properties D P
end IndexGeometry.GEO12.Heat.Radial.C0303
