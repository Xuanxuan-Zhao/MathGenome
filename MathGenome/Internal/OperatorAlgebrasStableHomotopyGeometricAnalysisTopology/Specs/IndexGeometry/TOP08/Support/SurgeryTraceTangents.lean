import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SurgeryProductModel

noncomputable section
open scoped Manifold ContDiff Topology
open IndexGeometry.TOP05.BordismSpec Set
namespace IndexGeometry.TOP08.SurgeryTraceTangentsSpec
open Surgery Surgery.Normal NormalSpec NormalMapSpec PDSpec
set_option maxHeartbeats 2000000

def comparisons : Prop :=
  ∀ {X : TopCat.{0}} {n p r : ℕ} {Y : Set X} {z : H Y n}
    (R : PairMap Y n z) (A : Datum R.rep.M p r), p+1 ≤ n-1 →
  ∀ (G : Germs A) (P : Presentation A G), Rounding.Ends G P →
  ∀ (m : ℕ) (W : Set (Ambient (R.rep.b.ambient+m))) (e : Surgery.Trace A ≃ₜ W)
    (D : W → Submodule ℝ (Ambient (R.rep.b.ambient+m))),
  let f : P.W → Ambient (R.rep.b.ambient+m) := Subtype.val ∘ e ∘ P.body.symm
  (∀ y : P.W, (¬ ∃ (x : R.rep.M) (s : unitInterval), x ∈ bd R.rep.M ∧
      (s = 0 ∨ s = 1) ∧ P.body (cylinder A (x,s)) = y) →
    ContMDiffAt P.W.model 𝓘(ℝ, Ambient (R.rep.b.ambient+m)) ∞ f y ∧
    Function.Injective (mfderiv P.W.model 𝓘(ℝ, Ambient (R.rep.b.ambient+m)) f y) ∧
    LinearMap.range (mfderiv P.W.model 𝓘(ℝ, Ambient (R.rep.b.ambient+m)) f y).toLinearMap =
      D (e (P.body.symm y))) →
  ∀ (U : Set R.rep.M) (δ : ℝ), IsOpen U → bd R.rep.M ⊆ U → (∀ u, A.a u ∉ U) → 0 < δ →
  (∀ (x : R.rep.M) (s : unitInterval), x ∈ U ∨ s.val < δ →
    (e (cylinder A (x,s))).val = (s.val,Fin.append (R.rep.b.emb x) (0 : Coord m)) ∧
    (D (e (cylinder A (x,s))) : Set _) = Set.range (fun v : ℝ × GEO12.Tangent R.rep.M x =>
      (v.1, Fin.append (derivative R.rep.M R.rep.b.emb x v.2) (0 : Coord m)))) →
  let Tangents := {q : W × Ambient (R.rep.b.ambient+m) | q.2 ∈ D q.1}
  ∃ (L : ∀ z : R.rep.M × unitInterval, (ℝ × GEO12.Tangent R.rep.M z.1) ≃ₗ[ℝ] D (e (cylinder A z)))
    (J : ∀ h, Directions p r ≃ₗ[ℝ] D (e (Surgery.block A h))),
  (∀ u : Foot p r, ∀ t v,
    (L (A.a u,1) (t,differential (M := R.rep.M) A.a (u.1,u.2.val) v)).val =
      (J (wall u) (wallVector u t v)).val) ∧
  (Continuous fun a : (Prod.map (e ∘ cylinder A) id ⁻¹' Tangents) =>
    let v := (L a.val.1).symm ⟨a.val.2,a.property⟩
    (v.1,(⟨a.val.1.1,v.2⟩ : TangentBundle R.rep.M.model R.rep.M))) ∧
  (Continuous fun a : (Prod.map (e ∘ Surgery.block A) id ⁻¹' Tangents) =>
    (J a.val.1).symm ⟨a.val.2,a.property⟩) ∧
  (∀ x t v, (L (x,0) (t,v)).val =
    (t,Fin.append (derivative R.rep.M R.rep.b.emb x v) (0 : Coord m))) ∧
  ∀ x ∈ U, ∀ s : unitInterval,
      ∀ t v, (L (x,s) (t,v)).val =
        (t,Fin.append (derivative R.rep.M R.rep.b.emb x v) (0 : Coord m))
end IndexGeometry.TOP08.SurgeryTraceTangentsSpec
