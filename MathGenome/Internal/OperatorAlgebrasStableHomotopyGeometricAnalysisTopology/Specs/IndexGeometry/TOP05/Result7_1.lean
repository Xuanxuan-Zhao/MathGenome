import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FinitePowers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_9

noncomputable section
namespace IndexGeometry.TOP05.CoordinateSpec
open CategoryTheory JointGeometry.Spectra.Specs JointTopology.Bundles Projective
open SpaceBridge Cohomology OrientationSpec IncidenceSpec Multiplicative FinitePowersSpec
open ExactSpec Sequential
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Representability, in the convention of 1.9. -/
def Represented (E : Theory.{0}) : Prop :=
  ∃ p : Preadditive StableHomotopyCategory.{0}, letI := p
    ∃ F : SequentialSpectrum.{0},
    ∃ e : ∀ j X, E.H j X ≃+ (localizeSpectrum.obj (suspensionSpectrumOf (space X)) ⟶
      localizeSpectrum.obj (levelShift j F)),
    ∀ j {X Y : CW.{0}} (f : BasedMap X.val Y.val) a,
      e j X (E.pull j f a) = induced f ≫ e j Y a

variable {r : ℕ} {M : ProjectiveModel} {E : Theory.{0}}
abbrev bound (r n : ℕ) : Exp r := fun _ => n
abbrev Series (M : ProjectiveModel) (E : Theory.{0}) (r : ℕ) (q : ℤ) :=
  (a : Exp r) → E.H (q - weight a) (pointCW M)

def cut {n : Exp r} {q : ℤ} (c : Series M E r q) : Coeff M E n q :=
  fun a => c (powers a)

/-- A CW presentation of the compactly generated product, by its universal property. -/
structure ProductSpace (r : ℕ) where
  X : TopCat.{0}
  cw : IsObject (Spaces.plus X)
  chart : X ≃ (Fin r → LineSpaces.Infinite ℂ)
  proj : ∀ i, Continuous (fun z => chart z i)
  lift : ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (f : K → X), (∀ i, Continuous (fun k => chart (f k) i)) → Continuous f

abbrev whole (Z : ProductSpace r) : CW := ⟨_, Z.cw⟩
abbrev stageObj (Y : ∀ n : Exp r, Stage n) (k : ℕ) := obj (Y (bound r k))
abbrev Diag (W : CW.{0}) (f : Test W W W) := ∀ z, f z = smashPoint _ _ z z

def coordinate : Prop :=
  ∀ (M : ProjectiveModel) (E : Theory.{0}), Represented E →
  ∀ (R : RingData E M.zeroCW), CommutativeProducts (M := M) R →
  ∀ (x : ComplexOrientation M E R.one) (r : ℕ), 1 ≤ r → r ≤ 3 →
  ∃ (Y : ∀ n : Exp r, Stage n) (T : ∀ n, Term M E (Y n)),
    (∀ n, Polynomial R x (T n)) ∧
    (∀ n m (h : n ≤ m), Truncation h (T n) (T m)) ∧
    ∃ (Z : ProductSpace r)
      (j : ∀ k, BasedMap (stageObj Y k).val (whole Z).val)
      (i : ∀ k, BasedMap (stageObj Y k).val (stageObj Y (k+1)).val),
    (∀ k (z : (Y (bound r k)).X.X), j k (.inl z) =
      Sum.inl (Z.chart.symm fun l => ComplexProjectiveSpec.stage k ((Y (bound r k)).chart z l))) ∧
    (∀ k, (j (k+1)).comp (i k) = j k) ∧
    (∀ q (b : ∀ k, E.H q (stageObj Y k)), ∃ a : ∀ k, E.H q (stageObj Y k),
      ∀ k, a k - E.pull q (X := stageObj Y k) (Y := stageObj Y (k+1)) (i k) (a (k+1)) = b k) ∧
    ∃ (eval : ∀ q, Series M E r q ≃+ E.H q (whole Z))
      (f : Test (whole Z) (whole Z) (whole Z))
      (g : Test (pointCW M) (pointCW M) (pointCW M)),
    Diag (whole Z) f ∧ Diag (pointCW M) g ∧
    (∀ k q c, E.pull q (X := stageObj Y k) (Y := whole Z) (j k) (eval q c) =
      evaluate (T (bound r k)) q (cut c)) ∧
    -- Cauchy multiplication modulo each box, with out-of-box terms zero by Polynomial.
    ∀ k q u c d,
      E.pull (q+u) (X := stageObj Y k) (Y := whole Z) (j k)
        (R.prod f rfl (eval q c) (eval u d)) =
      ∑ a : Box (bound r k), ∑ b : Box (bound r k),
        T (bound r k) (powers a + powers b) (q+u)
          ((q - weight (powers a)) + (u - weight (powers b))) (by
            simp only [weight, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
            omega) (R.prod g rfl (c (powers a)) (d (powers b)))

end IndexGeometry.TOP05.CoordinateSpec
