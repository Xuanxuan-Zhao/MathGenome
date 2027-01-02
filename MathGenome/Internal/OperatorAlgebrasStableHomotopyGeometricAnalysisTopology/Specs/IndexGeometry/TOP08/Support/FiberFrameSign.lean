import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedFiberCap

open IndexGeometry.TOP05.BordismSpec
open scoped Matrix
namespace IndexGeometry.TOP08.FiberFrameSignSpec
open NormalSpec NormalMapSpec
set_option maxHeartbeats 1000000

def frameSignType : Prop :=
  ∀ {X : TopCat.{0}} {A : Oriented X} {n k : ℕ} (R : Representative n A),
    Even k → ∀ (h : R.b.ambient = k+n) (x : R.M)
      (b : IndexGeometry.GEO12.Frame R.M x) (ρ : ℝ), 0 < ρ →
    ∀ hk : (A.bundle.part (A.bundle.rank (R.f x))).rank + R.b.extra = k,
    let B := blockFrame A R.b.extra (R.f x)
    let c := (B.map (R.b.iso x).symm).reindex finSumFinEquiv
    let cols := Fin.append (fun i => derivative R.M R.b.emb x (b i)) (fun j => (c j).val)
    let F : Matrix (Fin R.b.ambient) (Fin R.b.ambient) ℝ :=
      fun i j => cols (Fin.cast (R.b.size x) j) i
    ∃ M : Matrix (Fin R.b.ambient) (Fin R.b.ambient) ℝ,
      M.det ≠ 0 ∧ (0 < M.det ↔ 0 < F.det) ∧
      ∀ (w : V k) (a : V n),
        ρ • derivative R.M R.b.emb x (b.equivFun.symm (fun j => a (Fin.cast R.dim j))) +
          ((R.b.iso x).symm ((B.reindex (finSumFinEquiv.trans (finCongr hk))).equivFun.symm w)).val =
          M *ᵥ (fun j => Fin.append w a (Fin.cast h j))

end IndexGeometry.TOP08.FiberFrameSignSpec
