import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonoAdaptedCells

noncomputable section
open Set Topology P202.Cellular
open scoped unitInterval
namespace IndexGeometry.TOP08.MonoCells

def rayDisk {n : ℕ} (t : I) (s : ↥(Sphere n)) : ↥(Disk n) :=
  ⟨(t : ℝ) • s.val, by
    have hs : ‖s.val‖ = 1 := by simpa [Metric.mem_sphere] using s.property
    simpa [Disk, Metric.mem_closedBall, norm_smul, hs, abs_of_nonneg t.property.1]
      using t.property.2⟩

structure Opening {k : ℕ} (f : C(↥(Disk (k+1)), ↥(Sphere (k+2))))
    (p : ↥(Sphere (k+2))) (r R : ℝ) where
  J : ↥(Sphere (k+2)) → ↥(Sphere (k+2))
  cont : ContinuousOn J {p}ᶜ
  bij : BijOn J {p}ᶜ {x | r < dist x p}
  fixed : ∀ x, R ≤ dist x p → J x = x
  collar : C(Cylinder k, ↥(Sphere (k+2)))
  collar_emb : IsEmbedding collar
  positive : ∀ (t : I) s, 0 < t → collar (t,s) = J (f (rayDisk t s))
  rim : range (fun s => collar (0,s)) = {x | dist x p = r}
  cap : C(↥(Disk (k+1)), ↥(Sphere (k+2)))
  cap_emb : IsEmbedding cap
  body : range cap = {x | dist x p ≤ r}
  core : cap '' {v | ‖v.val‖ < 1} = {x | dist x p < r}

def openingStatement : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd k →
  ∀ (f : C(↥(Disk (k+1)), ↥(Sphere (k+2)))) (p : ↥(Sphere (k+2))),
    IsEmbedding f → f ⟨0, Metric.mem_closedBall_self zero_le_one⟩ = p →
    (∃ g : Eucl (k+1) → Eucl (k+2), ContDiffAt ℝ ⊤ g 0 ∧
      Function.Injective (fderiv ℝ g 0) ∧
      ∀ᶠ v in 𝓝 (0 : Eucl (k+1)), ∀ h : v ∈ Disk (k+1), g v = (f ⟨v,h⟩).val) →
    ∀ r R : ℝ, 0 < r → r < R → R < 1 → Nonempty (Opening f p r R)

end IndexGeometry.TOP08.MonoCells
