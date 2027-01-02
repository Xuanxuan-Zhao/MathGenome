import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PowerAssembly

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointTopology.Homotopy.HPi.Spec
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.AssemblySpec
open OrthogonalSpec ConfigurationSpec
universe u

def Models (a : Action) : Prop :=
  ∀ m n (p : Total m n) c, atLabel (a (OnePoint.some p) c) = imageAt p c

abbrev Fixed (n : ℕ) := PowerSpec.space (PowerSpec.sphere n)

def coords {n : ℕ} (e : ℕ ≃ Exps n) : Sym n →ₗ[ℂ] PowerSpec.Vec where
  toFun p i := p.coeff (e i) * (Real.sqrt (∏ j, (Nat.factorial (e i j) : ℝ)) : ℂ)
  map_add' := by intros; ext; simp [add_mul]
  map_smul' := by intros; ext; simp [mul_assoc]

/-- Identify the larger universe with the fixed one by normalized monomials.
The smaller universe enters by Sym of the second summand inclusion. -/
def comparison : Prop :=
  ∀ (a : Action), IsSpectrum (diagram a) → Models a →
  ∀ n, 0 < n →
    ∃ (e : ℕ ≃ Exps (n+1))
      (s : OnePoint (V n) ≃ₜ PowerSpec.sphere n)
      (t : OnePoint (V (n+1)) ≃ₜ PowerSpec.sphere (n+1))
      (f : BasedMap (level n) (Fixed n)) (g : BasedMap (level (n+1)) (Fixed (n+1))),
      s ∞ = (PowerSpec.sphere n).point ∧ t ∞ = (PowerSpec.sphere (n+1)).point ∧
      (∀ c x, PowerSpec.atLabel (X := PowerSpec.sphere n) (f c) (s (OnePoint.some x)) =
        (atLabel c x).map ((coords e).comp (push (inclusion n)).toLinearMap)) ∧
      (∀ c x, PowerSpec.atLabel (X := PowerSpec.sphere (n+1)) (g c) (t (OnePoint.some x)) =
        (atLabel c x).map (coords e)) ∧
      weakEquivalence f.hom ∧ weakEquivalence g.hom ∧
      ∀ b : PowerSpec.Assembly (PowerSpec.sphere n), PowerSpec.IsAssembly b →
        ∀ c r, g (a (circle n r) c) = asPath (b (f c)) r

def positive : Prop :=
  ∀ (a : Action) (h : IsSpectrum (diagram a)), Models a → ∀ n, 0 < n →
    weakEquivalence (adjoint ((restrict ⟨diagram a,h⟩).obj.structureMap n)).hom

def connective : Prop :=
  ∀ (a : Action) (h : IsSpectrum (diagram a)), Models a → ∀ j : ℤ, j < 0 →
    Subsingleton (Sequential.stableGroup (restrict ⟨diagram a,h⟩) j)

def completion : Prop := PowerSpec.completion.{u}

end IndexGeometry.TOP05.AssemblySpec
