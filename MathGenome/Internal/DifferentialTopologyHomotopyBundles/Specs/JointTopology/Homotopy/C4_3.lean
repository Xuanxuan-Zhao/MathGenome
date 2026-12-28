import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HAttachBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFiberSystem

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite P202.Cellular
open P202Specs.UniversalCoefficientsHomology P202Specs.CohomologyPairs
open P202Specs.RelativeSingularChains
universe u v
namespace JointTopology.Homotopy.C4_3
open HLayer HAttachBoundary Incidence.Splitting HFiberSystem.Spec
set_option maxHeartbeats 800000

abbrev Window := ShortComplex (ModuleCat.{u} ℤ)
abbrev win (r : ℤ) := shortComplexFunctor' (ModuleCat.{u} ℤ) (.down ℤ) (r+1) r (r-1)
variable (M : Type v) [AddCommGroup M]
abbrev homCoeff : Window.{u} ⥤ ModuleCat.{max u v} ℤ :=
  (tensorFunctor ℤ M).mapShortComplex ⋙ ShortComplex.homologyFunctor _
abbrev cohCoeff : Window.{u}ᵒᵖ ⥤ ModuleCat.{max u v} ℤ :=
  ShortComplex.opFunctor _ ⋙ (dualFunctor ℤ M).mapShortComplex ⋙ ShortComplex.homologyFunctor _

/-- Total degree q+p, recursive so consecutive stages match definitionally. -/
def deg (q : ℤ) : ℕ → ℤ
  | 0 => q
  | p+1 => deg q p + 1

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
  (s : C(E,B)) (q : ℤ)
abbrev row (p : ℕ) := (win (deg q p)).obj (relC (layer s p))
abbrev entry (p : ℕ) (a : Cell B p) := (win q).obj (absC (fiber s p a))

/-- Positive triple connecting map. A graded section lifts relative chains.
Its commutator with d lands in the previous stage and is projected
modulo the next smaller stage. Dualization uses the very same map. -/
def Triple (p : ℕ) (d : row s q (p+1) ⟶ row s q p) : Prop :=
  let j := deg q p
  let P := layer s p
  let Q := layer s (p+1)
  ∃ (l : (relC Q).X (j+1) ⟶ C Q.space (j+1))
    (k : (relC Q).X j ⟶ C Q.space j)
    (b : (relC Q).X (j+1) ⟶ C P.space j),
    l ≫ proj Q (j+1) = 𝟙 _ ∧ k ≫ proj Q j = 𝟙 _ ∧
    l ≫ (K.obj Q.space).d (j+1) j - (relC Q).d (j+1) j ≫ k =
      b ≫ (K.map (inclusionStage s p)).f j ∧ d.τ₂ = b ≫ proj P j

abbrev Charts := ∀ p (a : Cell B p), entry s q p a ⟶ row s q p

def Decomposition (F : Charts s q) (p : ℕ) : Prop :=
  IsIso (Sigma.desc (fun a => (homCoeff M).map (F p a))) ∧
  IsIso (Pi.lift (fun a => (cohCoeff M).map (F p a).op))

def Formula (F : Charts s q) (d : ∀ p, row s q (p+1) ⟶ row s q p)
    (T : Moves s) {p n : ℕ} {a : Cell B (p+1)}
    (N : Normalization a n) (w : Fin n → ℤ) : Prop :=
  let t := fun i => (win q).map (K.map (TopCat.ofHom (T (route N i))))
  (homCoeff M).map (F (p+1) a) ≫ (homCoeff M).map (d p) =
    ∑ i, w i • ((homCoeff M).map (t i) ≫ (homCoeff M).map (F p (N.c i))) ∧
  (cohCoeff M).map (d p).op ≫ (cohCoeff M).map (F (p+1) a).op =
    ∑ i, w i • ((cohCoeff M).map (F p (N.c i)).op ≫ (cohCoeff M).map (t i).op)

/-- Integral windows compute ordinary singular groups with zero negative
chains. Each column (respectively row) uses the signed inverse disks of
the lifted attaching map and forward transport (respectively pullback). -/
def result : Prop :=
  ∀ {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] [CWStructure B]
    (s : C(E,B)) (η : ∀ p, Cell B p → Ori p), (∀ p a, Fundamental p (η p a)) →
  ∃ T : Moves s, Correct s T ∧
  ∀ q : ℤ, ∃ (F : Charts s q) (d : ∀ p, row s q (p+1) ⟶ row s q p),
    (∀ p, Triple s q p (d p)) ∧
    (∀ (M : Type v) [AddCommGroup M] p, Decomposition M s q F p) ∧
    ∀ p (a : Cell B (p+1)), ∃ (n : ℕ) (N : Normalization a n) (w : Fin n → ℤ),
      Signs N (η _ a) (η p) w ∧ Lifts N ∧
      ∀ (M : Type v) [AddCommGroup M], Formula M s q F d T N w
end JointTopology.Homotopy.C4_3
