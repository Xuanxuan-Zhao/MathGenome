import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1

noncomputable section
namespace IndexGeometry.TOP08.Surgery.CollarDeterminant
open GEO12 TOP05.BordismSpec NormalMapSpec NormalSpec
variable {X : TopCat.{0}} {n : ℕ} {A : Oriented X}
set_option maxHeartbeats 1000000

lemma dim_eq (T : Trace n A) (x : X) :
    T.d+1 = (n+1) + ((A.bundle.part (A.bundle.rank x)).rank + T.j) := by
  rw [A.bundle.dimension,T.size x]
  omega

def flatten (d : ℕ) : Ambient d ≃ₗ[ℝ] V (d+1) := Fin.consLinearEquiv ℝ (fun _ => ℝ)

/-- Height precedes space, and the normal columns follow the tangent frame. -/
def matrix (T : Trace n A) (w : T.W) (D : V (n+1) →L[ℝ] Ambient T.d) : Square (T.d+1) :=
  fun i j => Fin.append
    (fun k => flatten T.d (D (Pi.basisFun ℝ (Fin (n+1)) k)))
    (fun k => flatten T.d (T.lift w
      (((blockFrame A T.j (T.label w)).reindex finSumFinEquiv) k)))
    (Fin.cast (dim_eq T (T.label w)) j) i

def productSignType : Prop :=
  ∀ {X : TopCat.{0}} {n : ℕ} {A : Oriented X} {T : Trace n A}
    {R : Representative n A} {t : ℝ} (c : Collar T R t), IdentityTransport c.transport →
    ∀ (x : R.M) (b : Frame R.M x) (r : ℝ), r ∈ Set.Icc (0 : ℝ) 1 → |r-t| < c.width →
    ∀ w : T.W, w.val = (r,resize c.spatial (Fin.append (R.b.emb x) (0 : V c.pad))) →
    ∀ s : ℝ, s ≠ 0 → ∀ D : V (n+1) →L[ℝ] Ambient T.d,
    D (Pi.basisFun ℝ _ 0) = (s,0) →
    (∀ i : Fin R.M.dim, D (Pi.basisFun ℝ _ (Fin.cast R.dim i).succ) =
      (0,resize c.spatial (Fin.append (derivative R.M R.b.emb x (b i)) (0 : V c.pad)))) →
    polarity (matrix T w D).det * chartSign A (T.label w) = polarity s * R.o.sign x b

end IndexGeometry.TOP08.Surgery.CollarDeterminant
