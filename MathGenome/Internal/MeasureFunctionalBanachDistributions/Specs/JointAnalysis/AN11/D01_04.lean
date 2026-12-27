import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D01_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Forms

noncomputable section
open TopologicalSpace P102.U4
namespace JointAnalysis.AN11.D01_04Spec
open Expected
universe u

def LocalSquare : Prop :=
  ∀ {d k : ℕ} {U : Opens (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (ω : DistFormValue U E k), exteriorDValue (exteriorDValue ω) = 0

variable {d k : ℕ} {U : Opens (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

abbrev D (U : Opens (Space d)) (E : Type u) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] :=
  TestSpace ℂ U →L[ℂ] E

def altOp (A : Fin d → Module.End ℂ (D U E)) (w : DistFormValue U E k) :
    DistFormValue U E (k+1) :=
  AlternatingMap.alternatizeUncurryFin ((Pi.basisFun ℂ (Fin d)).constr ℂ
    (fun i => (A i).compAlternatingMap w))

/-- Exterior multiplication by a constant covector. -/
def prepend (a : Fin d → ℂ) (w : DistFormValue U E k) :=
  altOp (fun i => a i • LinearMap.id) w

def mult (a : SmoothCoefficient ℂ U) : Module.End ℂ (D U E) :=
  (ContinuousLinearMap.precomp E (testMultiplier a)).toLinearMap

def times (a : SmoothCoefficient ℂ U) (w : DistFormValue U E k) :=
  (mult a).compAlternatingMap w

def dfWedge (a : SmoothCoefficient ℂ U) (w : DistFormValue U E k) :=
  altOp (fun i => mult (coefficientPartial i a)) w

def ScalarLeibniz : Prop :=
  ∀ {d k : ℕ} {U : Opens (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (a : SmoothCoefficient ℂ U) (w : DistFormValue U E k),
    exteriorDValue (times a w) = dfWedge a w + times a (exteriorDValue w)

def ConstantLeibniz : Prop :=
  ∀ {d k : ℕ} {U : Opens (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (a : Fin d → ℂ) (w : DistFormValue U E k),
    exteriorDValue (prepend a w) = -prepend a (exteriorDValue w)


def restrict {V : Opens (Space d)} (h : V ≤ U) (w : DistFormValue U E k) :
    DistFormValue V E k :=
  (ContinuousLinearMap.precomp E (zeroExtension ℂ h)).toLinearMap.compAlternatingMap w

def Restriction : Prop :=
  ∀ {d k : ℕ} {U V : Opens (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (h : V ≤ U) (w : DistFormValue U E k),
    exteriorDValue (restrict h w) = restrict h (exteriorDValue w)

/-- The ordered covectors are multiplied from the left, in the displayed order. -/
def block (w : DistFormValue U E k) :
    (p : ℕ) → (Fin p → Fin d → ℂ) → DistFormValue U E (k+p)
  | 0, _ => w
  | p+1, a => prepend (a 0) (block w p (Fin.tail a))

/-- Same operation on an input of degree k+1 with the successor placed outside the sum. -/
def blockSucc (w : DistFormValue U E (k+1)) :
    (p : ℕ) → (Fin p → Fin d → ℂ) → DistFormValue U E (k+p+1)
  | 0, _ => w
  | p+1, a => prepend (a 0) (blockSucc w p (Fin.tail a))

def MonomialLeibniz : Prop :=
  ∀ {d k p : ℕ} {U : Opens (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (f : SmoothCoefficient ℂ U) (a : Fin p → Fin d → ℂ) (w : DistFormValue U E k),
    exteriorDValue (times f (block w p a)) =
      dfWedge f (block w p a) +
        (-1 : ℤ)^p • times f (blockSucc (exteriorDValue w) p a)

/-- Elementary complementary tests in the contraction basis
ι_{I_k} ... ι_{I_0} vol. Omitting I_j in the contraction gives
the sign (-1)^(k+j) in the exterior derivative of this test. -/
def ContractionTranspose : Prop :=
  ∀ {d k : ℕ} {U : Opens (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (w : DistFormValue U E k) (I : Fin (k+1) → Fin d) (φ : TestSpace ℂ U),
    coefficientValue (exteriorDValue w) I φ =
      (-1 : ℤ)^(k+1) • ∑ j : Fin (k+1), (-1 : ℤ)^(k+j.val) •
        coefficientValue w (j.removeNth I) (testPartialWord U [I j] φ)


variable {p : ℕ}

def indices (d p : ℕ) : Finset (Fin p → Fin d) := by
  classical
  exact Finset.univ.filter StrictMono

def dx (I : Fin p → Fin d) (j : Fin p) (i : Fin d) : ℂ :=
  if I j = i then 1 else 0

def component (a : SmoothFormValue U p) (I : Fin p → Fin d) : SmoothCoefficient ℂ U :=
  ⟨(coefficientValue a I).val, (coefficientValue a I).property.1⟩

/-- Coordinate expansion of α ∧ w, using k+p for the degree. -/
def wedge (a : SmoothFormValue U p) (w : DistFormValue U E k) :=
  ∑ I ∈ indices d p, times (component a I) (block w p (dx I))

/-- Coordinate expansion of dα ∧ w. -/
def dWedge (a : SmoothFormValue U p) (w : DistFormValue U E k) :=
  ∑ I ∈ indices d p, dfWedge (component a I) (block w p (dx I))

def wedgeSucc (a : SmoothFormValue U p) (w : DistFormValue U E (k+1)) :=
  ∑ I ∈ indices d p, times (component a I) (blockSucc w p (dx I))

def LocalLeibniz : Prop :=
  ∀ {d k p : ℕ} {U : Opens (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (a : SmoothFormValue U p) (w : DistFormValue U E k),
    exteriorDValue (wedge a w) = dWedge a w + (-1 : ℤ)^p • wedgeSucc a (exteriorDValue w)


/-- Smooth regular distributions suffice to compare transposed test operators,
including operators acting on distributions with incomplete targets. -/
def TransposeTransfer : Prop :=
  ∀ {d n : ℕ} {U : Opens (Space d)} {V : Opens (Space n)}
    (A B : TestSpace ℂ V →L[ℂ] TestSpace ℂ U),
    (∀ f : TestSpace ℂ U, (regularDistribution U (⇑f)).comp A =
      (regularDistribution U (⇑f)).comp B) →
    ∀ {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
      (T : TestSpace ℂ U →L[ℂ] E), T.comp A = T.comp B


/-- The transpose of scalar pullback is characterized on regular functions. -/
def ScalarPull {V : Opens (Space d)} (F : Space d → Space d)
    (L : TestSpace ℂ V →L[ℂ] TestSpace ℂ U) : Prop :=
  ∀ f : SmoothCoefficient ℂ U,
    (regularDistribution U f.val).comp L = regularDistribution V (f.val ∘ F)

def ScalarChain : Prop :=
  ∀ {d : ℕ} {U V : Opens (Space d)} (F : Space d → Space d),
    Set.MapsTo F V U → ContDiffOn ℝ (⊤ : ℕ∞) F V →
    ∀ (L : TestSpace ℂ V →L[ℂ] TestSpace ℂ U), ScalarPull F L →
    ∀ (i : Fin d) (a : Fin d → SmoothCoefficient ℂ V),
    (∀ x ∈ V, fderiv ℝ F x (coordinateVector d i) =
      ∑ j, ((a j).val x).re • coordinateVector d j) →
    (∀ j x, x ∈ V → ((a j).val x).im = 0) →
    ∀ {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] (T : D U E),
      coeffPartialValue i (T.comp L) =
        ∑ j, mult (a j) ((coeffPartialValue j T).comp L)


def ExactLeibniz : Prop :=
  ∀ {d k : ℕ} {U : Opens (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (f : SmoothCoefficient ℂ U) (w : DistFormValue U E k),
    exteriorDValue (dfWedge f w) = -dfWedge f (exteriorDValue w)

/-- Right multiplication by the ordered differentials of a list of functions. -/
def appendExact (w : DistFormValue U E k) (f : SmoothCoefficient ℂ U) :=
  (-1 : ℤ)^k • dfWedge f w

def appendList (w : DistFormValue U E k) :
    (p : ℕ) → (Fin p → SmoothCoefficient ℂ U) → DistFormValue U E (k+p)
  | 0, _ => w
  | p+1, a => appendExact (appendList w p (fun j => a j.castSucc)) (a (Fin.last p))

def pullTerm {V : Opens (Space d)} (L : TestSpace ℂ V →L[ℂ] TestSpace ℂ U)
    (y : Fin d → SmoothCoefficient ℂ V) (T : D U E) (I : Fin p → Fin d) :=
  appendList (zeroDegreeValue d (D V E) (T.comp L)) p (y ∘ I)

def pullTermD {V : Opens (Space d)} (L : TestSpace ℂ V →L[ℂ] TestSpace ℂ U)
    (y : Fin d → SmoothCoefficient ℂ V) (T : D U E) :
    (p : ℕ) → (Fin p → Fin d) → DistFormValue V E (0+p+1)
  | 0, _ => ∑ j, dfWedge (y j) (zeroDegreeValue d (D V E) ((coeffPartialValue j T).comp L))
  | p+1, I => appendExact (pullTermD L y T p (fun j => I j.castSucc)) (y (I (Fin.last p)))

/-- Compare the two coordinate expansions on T dy^I, with y_j the pulled-back
coordinate functions and each column of DF expressed in the target basis. -/
def TermChain : Prop :=
  ∀ {d p : ℕ} {U V : Opens (Space d)} (F : Space d → Space d),
    Set.MapsTo F V U → ContDiffOn ℝ (⊤ : ℕ∞) F V →
    ∀ (L : TestSpace ℂ V →L[ℂ] TestSpace ℂ U), ScalarPull F L →
    ∀ (y : Fin d → SmoothCoefficient ℂ V),
    (∀ i x, x ∈ V → fderiv ℝ F x (coordinateVector d i) =
      ∑ j, ((coefficientPartial i (y j)).val x).re • coordinateVector d j) →
    (∀ i j x, x ∈ V → ((coefficientPartial i (y j)).val x).im = 0) →
    ∀ {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] (T : D U E) (I : Fin p → Fin d),
      exteriorDValue (pullTerm L y T I) = pullTermD L y T p I


def axis (j : Fin d) : Space d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.coord j).toContinuousLinearMap)

def coordinates {V : Opens (Space d)} {F : Space d → Space d}
    (hs : ContDiffOn ℝ (⊤ : ℕ∞) F V) (j : Fin d) : SmoothCoefficient ℂ V :=
  ⟨axis j ∘ F, (axis j).contDiff.comp_contDiffOn hs⟩

/-- Pull back the coordinate expansion, and separately the unsorted
expansion ∑ ∂ⱼTᵢ dyʲ ∧ dyᴵ of its derivative. -/
def ExpansionChain : Prop :=
  ∀ {d p : ℕ} {U V : Opens (Space d)} (F : Space d → Space d),
    Set.MapsTo F V U → ∀ (hs : ContDiffOn ℝ (⊤ : ℕ∞) F V)
    (L : TestSpace ℂ V →L[ℂ] TestSpace ℂ U), ScalarPull F L →
    ∀ {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] (w : DistFormValue U E p),
      exteriorDValue (∑ I ∈ indices d p, pullTerm L (coordinates hs) (coefficientValue w I) I) =
        ∑ I ∈ indices d p, pullTermD L (coordinates hs) (coefficientValue w I) p I


abbrev dom (F : OpenPartialHomeomorph (Space d) (Space d)) : Opens (Space d) :=
  ⟨F.source, F.open_source⟩

def DensityTranspose (F : OpenPartialHomeomorph (Space d) (Space d))
    (L : TestSpace ℂ (dom F) →L[ℂ] TestSpace ℂ (dom F.symm)) : Prop :=
  ∀ φ x, x ∈ F.target →
    L φ x = (↑|(fderiv ℝ F.symm x).det| : ℂ) * φ (F.symm x)

def ScalarDiffeomorphism : Prop :=
  ∀ {d : ℕ} (F : OpenPartialHomeomorph (Space d) (Space d)),
    ContDiffOn ℝ (⊤ : ℕ∞) F F.source → ContDiffOn ℝ (⊤ : ℕ∞) F.symm F.target →
    ∃! L, DensityTranspose F L ∧ ScalarPull F L


def insertAxis (i : Fin d) (w : DistFormValue U E (k+1)) : DistFormValue U E k :=
  w.curryLeft (Pi.basisFun ℂ (Fin d) i)

/-- Pullback in the coordinate coframe. Recursively expand a positive-degree
form as the sum of dy^i ∧ ι_i w divided by its degree. -/
def coframePull {V : Opens (Space d)} (L : TestSpace ℂ V →L[ℂ] TestSpace ℂ U)
    (y : Fin d → SmoothCoefficient ℂ V) :
    (n : ℕ) → DistFormValue U E n → DistFormValue V E n
  | 0, w => zeroDegreeValue d (D V E) ((w (fun _ => 0)).comp L)
  | n+1, w => ((n : ℂ)+1)⁻¹ • ∑ i, dfWedge (y i) (coframePull L y n (insertAxis i w))

def LocalNaturality : Prop :=
  ∀ {d : ℕ} (F : OpenPartialHomeomorph (Space d) (Space d))
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) F F.source),
    ContDiffOn ℝ (⊤ : ℕ∞) F.symm F.target →
    ∃ L, DensityTranspose F L ∧
    ∀ {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
      [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] {k : ℕ}
      (w : DistFormValue (dom F.symm) E k),
      exteriorDValue (coframePull L (coordinates (V := dom F) hf) k w) =
        coframePull L (coordinates (V := dom F) hf) (k+1) (exteriorDValue w)

section Charts
open D01_03Spec
variable {B C : Charts (Space d)}

abbrev chartOpen (B : Charts (Space d)) (i : B.I) : Opens (Space d) :=
  ⟨(B.chart i).target,(B.chart i).open_target⟩

abbrev Family (B : Charts (Space d)) (E : Type u) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] (k : ℕ) :=
  ∀ i, DistFormValue (chartOpen B i) E k

def localD (w : Family B E k) : Family B E (k+1) :=
  fun i => exteriorDValue (w i)

/-- Pullback equation on every two-chart overlap, in the direction F : B → C. -/
def PullsForm (F : B.M ≃ₜ C.M) (w : Family C E k) (v : Family B E k) : Prop :=
  ∀ i j, let g := coord F i j
    ∃ (h : ContDiffOn ℝ (⊤ : ℕ∞) g g.source) (L : TestSpace ℂ (dom g) →L[ℂ] TestSpace ℂ (dom g.symm)),
      DensityTranspose g L ∧
      restrict (show dom g ≤ chartOpen B i from fun _ hx => hx.1) (v i) =
        coframePull L (coordinates (V := dom g) h) k
          (restrict (show dom g.symm ≤ chartOpen C j from fun _ hx => hx.1) (w j))

def Compatible (w : Family B E k) : Prop :=
  PullsForm (B := B) (C := B) (Homeomorph.refl B.M) w w

def ChartDifferential : Prop :=
  ∀ {d k : ℕ} {B : Charts (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (w : Family B E k), Compatible w →
      Compatible (localD w) ∧ localD (localD w) = 0 ∧
      ∀ {C : Charts (Space d)} (F : C.M ≃ₜ B.M), Smooth F → Smooth F.symm →
      ∀ v : Family C E k, PullsForm F w v → PullsForm F (localD w) (localD v)


/-- Use the charts y ∘ F on the source. Their targets are exactly those
of the charts y on the destination. -/
abbrev transportedCharts (B C : Charts (Space d)) (F : B.M ≃ₜ C.M) : Charts (Space d) where
  M := B.M
  I := C.I
  chart i := F.transOpenPartialHomeomorph (C.chart i)
  cover p := C.cover (F p)
  smooth := by
    intro i j p hi hj
    have he : ((F.transOpenPartialHomeomorph (C.chart j)) ∘
        (F.transOpenPartialHomeomorph (C.chart i)).symm) =
        ((C.chart j) ∘ (C.chart i).symm) := by
      funext x
      change C.chart j (F (F.symm ((C.chart i).symm x))) = _
      rw [F.apply_symm_apply]
      rfl
    rw [he]
    exact C.smooth i j (F p) hi hj

def TransportedNaturality : Prop :=
  ∀ {d k : ℕ} {B C : Charts (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (F : B.M ≃ₜ C.M), Smooth F → Smooth F.symm →
    let A := transportedCharts B C F
    Smooth (B := B) (C := A) (Homeomorph.refl B.M) ∧
    Smooth (B := A) (C := B) (Homeomorph.refl B.M) ∧
    ∀ w : Family C E k, Compatible w →
      ∃ v : Family A E k, Compatible v ∧
        (∀ i : C.I, v i = w i) ∧
        PullsForm (B := A) (C := C) F w v ∧
        PullsForm (B := A) (C := C) F (localD w) (localD v)

end Charts
/-- Contraction in any slot of the pulled-back tensor uses the corresponding
Jacobian column. Together with degree zero this determines all components. -/
def PullComponents : Prop :=
  ∀ {d k : ℕ} {U V : Opens (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (L : TestSpace ℂ V →L[ℂ] TestSpace ℂ U) (y : Fin d → SmoothCoefficient ℂ V)
    (w : DistFormValue U E (k+1)) (i : Fin d),
    insertAxis i (coframePull L y (k+1) w) =
      ∑ j, times (coefficientPartial i (y j)) (coframePull L y k (insertAxis j w))

def jacEntry (y : Fin d → SmoothCoefficient ℂ U) (x : Space d)
    (I J : Fin k → Fin d) : ℂ :=
  ∏ r, (coefficientPartial (I r) (y (J r))).val x

/-- Test coefficient multiplying the component indexed by J in the
I-th component of pullback. All ordered slots are retained. -/
def weightSlots (y : Fin d → SmoothCoefficient ℂ U) (I J : Fin k → Fin d) :
    SmoothCoefficient ℂ U :=
  ⟨fun x => jacEntry y x I J,
    contDiffOn_prod (fun r _ => (coefficientPartial (I r) (y (J r))).property)⟩

def TensorPull : Prop :=
  ∀ {d k : ℕ} {U V : Opens (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (L : TestSpace ℂ V →L[ℂ] TestSpace ℂ U) (y : Fin d → SmoothCoefficient ℂ V)
    (w : DistFormValue U E k) (I : Fin k → Fin d) (φ : TestSpace ℂ V),
    coefficientValue (coframePull L y k w) I φ =
      ∑ J, coefficientValue w J (L (testMultiplier (weightSlots y I J) φ))

open D01_03Spec ManifoldTestsSpec

abbrev Slots (d k : ℕ) := Fin k → Fin d

def componentChange (B : Charts (Space d)) (i j : B.I) (p : B.M) (r s : Fin d) : ℂ :=
  axis s (fderiv ℝ ((B.chart i) ∘ (B.chart j).symm) (B.chart j p) (coordinateVector d r))

/-- Full covariant tensor bundle. Forms are represented by its alternating
sections, retaining the redundant ordered coefficients also in degree > d. -/
def tensorBundle (B : Charts (Space d)) (k : ℕ) : Transitions (atlas B) (Slots d k) :=
  fun i j p => Matrix.of (fun I J => ∏ r, componentChange B i j p (I r) (J r))

def TensorBundleLaw : Prop :=
  ∀ {d : ℕ} (B : Charts (Space d)) (k : ℕ), IsBundle (tensorBundle B k)

open FrameChangeSpec

def columnAction (w : DistFormValue U E k) : Local U (Slots d k) →L[ℂ] E :=
  ∑ I, (coefficientValue w I).comp
    (TestFunction.postcompCLM (ContinuousLinearMap.proj (R := ℂ) I))

def RepresentsColumn {B : Charts (Space d)} (i : B.I)
    (ψ : Local (chartOpen B i) (Slots d k)) (f : tests (dualDensity (tensorBundle B k))) : Prop :=
  ∀ p, (p ∈ (B.chart i).source → f.val i p = ψ (B.chart i p)) ∧
    (p ∉ (B.chart i).source → ∀ j, f.val j p = 0)

def Realizes {B : Charts (Space d)} (w : Family B E k)
    (T : Distribution (tensorBundle B k) E) : Prop :=
  ∀ i ψ f, RepresentsColumn (B := B) (k := k) i ψ f → T f = columnAction (w i) ψ

def ChartGluing : Prop :=
  ∀ {d k : ℕ} {B : Charts (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] (w : Family B E k), Compatible w →
    ∃! T : Distribution (tensorBundle B k) E, Realizes w T


def GlobalDerivative : Prop :=
  ∀ {d k : ℕ} {B : Charts (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    (T : Distribution (tensorBundle B k) E),
    (∃ w : Family B E k, Compatible w ∧ Realizes w T) →
    ∃! S : Distribution (tensorBundle B (k+1)) E,
      ∀ w : Family B E k, Compatible w → Realizes w T →
        Realizes (localD w) S ∧ Realizes (localD (localD w)) (0 : Distribution (tensorBundle B (k+2)) E)


abbrev TensorTest (B : Charts (Space d)) (k : ℕ) :=
  tests (dualDensity (tensorBundle B k))

def Decomposes {B : Charts (Space d)} (f : TensorTest B k) (s : Finset B.I)
    (ψ : ∀ i, Local (chartOpen B i) (Slots d k)) : Prop :=
  ∃ g : B.I → TensorTest B k, (∀ i, RepresentsColumn i (ψ i) (g i)) ∧
    ∑ i ∈ s, g i = f

/-- Exterior differentiation in the contraction presentation of complementary
tests. An ordered tensor I represents contraction of the coordinate volume
by its successive entries. -/
def boundaryColumn (ψ : Local U (Slots d (k+1))) : Local U (Slots d k) :=
  ∑ I : Slots d (k+1), ∑ j : Fin (k+1), (-1 : ℤ)^(k+j.val) •
    TestFunction.postcompCLM
      (ContinuousLinearMap.single ℂ (fun _ : Slots d k => ℂ) (j.removeNth I))
      (testPartialWord U [I j]
        (TestFunction.postcompCLM (ContinuousLinearMap.proj (R := ℂ) I) ψ))

def TestDecomposition : Prop :=
  ∀ {d k : ℕ} {B : Charts (Space d)} (f : TensorTest B k), ∃ s ψ, Decomposes f s ψ

def BoundaryLift : Prop :=
  ∀ {d k : ℕ} {B : Charts (Space d)} (s : Finset B.I)
    (ψ : ∀ i, Local (chartOpen B i) (Slots d (k+1))),
    ∃ g : TensorTest B k, Decomposes g s (fun i => boundaryColumn (ψ i))

def TensorTranspose : Prop :=
  ∀ {d k : ℕ} {B : Charts (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (w : Family B E k) (T : Distribution (tensorBundle B k) E)
    (S : Distribution (tensorBundle B (k+1)) E), Realizes w T → Realizes (localD w) S →
    ∀ (f : TensorTest B (k+1)) (g : TensorTest B k) s ψ,
      Decomposes f s ψ → Decomposes g s (fun i => boundaryColumn (ψ i)) →
      S f = (-1 : ℤ)^(k+1) • T g


section Complement
abbrev TestArray (U : Opens (Space d)) (n : ℕ) := ArrayFormValue d n (TestSpace ℂ U)

def contractOne (i : Fin d) (a : TestArray U (k+1)) : TestArray U k :=
  a.curryLeft (Pi.basisFun ℂ (Fin d) i)

def contract (q : ℕ) : (m : ℕ) → TestArray U (q+m) → Slots d m → TestArray U q
  | 0, a, _ => a
  | m+1, a, I => contract q m (contractOne (I 0) a) (Fin.tail I)

/-- A successor on the input and output degrees avoids reassociating Fin types. -/
def contractNext (q : ℕ) : (m : ℕ) → TestArray U (q+m+1) → Slots d m → TestArray U (q+1)
  | 0, a, _ => a
  | m+1, a, I => contractNext q m (contractOne (I 0) a) (Fin.tail I)

def testPartial (i : Fin d) (a : TestArray U k) : TestArray U k :=
  (testPartialWord U [i]).toLinearMap.compAlternatingMap a

def testD (a : TestArray U k) : TestArray U (k+1) :=
  AlternatingMap.alternatizeUncurryFin ((Pi.basisFun ℂ (Fin d)).constr ℂ
    (fun i => testPartial i a))

def ComplementDerivative : Prop :=
  ∀ {d k q : ℕ} {U : Opens (Space d)}, q+k+1 = d →
    ∀ (a : TestArray U (q+k+1)) (I : Slots d (k+1)),
      testD (contract q (k+1) a I) =
        ∑ j : Fin (k+1), (-1 : ℤ)^(k+j.val) •
          contractNext q k (testPartial (I j) a) (j.removeNth I)

end Complement
end JointAnalysis.AN11.D01_04Spec

open scoped ContDiff
namespace JointAnalysis.AN11.D01_04Spec
open Expected
universe u
variable {d k p : ℕ} {U V : Opens (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

def alternate {A : Type u} [AddCommGroup A] [Module ℂ A]
    (v : Fin d → ArrayFormValue d k A) : ArrayFormValue d (k+1) A :=
  AlternatingMap.alternatizeUncurryFin ((Pi.basisFun ℂ (Fin d)).constr ℂ v)

/-- Expand in the coordinate coframe, alternating each added slot with the
ones already present. Division by p! accounts for using all ordered p-tuples. -/
def assembleSlots (k : ℕ) :
    (n : ℕ) → (Slots d n → DistFormValue U E k) → DistFormValue U E (k+n)
  | 0, A => A Fin.elim0
  | n+1, A => ((n : ℂ)+1)⁻¹ • alternate (fun i =>
      assembleSlots k n (fun I => A (Fin.cons i I)))

def smoothProduct (a : SmoothFormValue U p) (w : DistFormValue U E k) :=
  assembleSlots k p (fun I => times (component a I) w)

open scoped Classical in
def smoothPartial (i : Fin d) : SmoothFunctions ℂ U →ₗ[ℂ] SmoothFunctions ℂ U where
  toFun a := ⟨(U : Set (Space d)).indicator (fun x => fderiv ℝ a.val x (coordinateVector d i)),
    ((a.property.1.fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const).congr
      (fun _ hx => Set.indicator_of_mem hx _),
    fun _ hx => Set.indicator_of_notMem hx _⟩
  map_add' a b := by
    apply Subtype.ext
    funext x
    change (U : Set (Space d)).indicator (fun z => fderiv ℝ (a.val+b.val) z (coordinateVector d i)) x =
      (U : Set (Space d)).indicator (fun z => fderiv ℝ a.val z (coordinateVector d i)) x +
      (U : Set (Space d)).indicator (fun z => fderiv ℝ b.val z (coordinateVector d i)) x
    by_cases h : x ∈ U
    · simp only [Set.indicator_of_mem h]
      rw [fderiv_add ((a.property.1.contDiffAt (U.isOpen.mem_nhds h)).differentiableAt (by simp))
        ((b.property.1.contDiffAt (U.isOpen.mem_nhds h)).differentiableAt (by simp))]
      rfl
    · simp [Set.indicator_of_notMem h]
  map_smul' c a := by
    apply Subtype.ext
    funext x
    change (U : Set (Space d)).indicator (fun z => fderiv ℝ (c • a.val) z (coordinateVector d i)) x =
      c • (U : Set (Space d)).indicator (fun z => fderiv ℝ a.val z (coordinateVector d i)) x
    by_cases h : x ∈ U
    · simp only [Set.indicator_of_mem h]
      rw [fderiv_const_smul ((a.property.1.contDiffAt (U.isOpen.mem_nhds h)).differentiableAt (by simp))]
      rfl
    · simp [Set.indicator_of_notMem h]

def smoothD (a : SmoothFormValue U p) :=
  alternate (fun i => (smoothPartial i).compAlternatingMap a)

def smoothProductNext (a : SmoothFormValue U p) (w : DistFormValue U E (k+1)) :
    DistFormValue U E (k+p+1) :=
  Eq.mp (congrArg (DistFormValue U E) (Nat.succ_add k p)) (smoothProduct a w)
open D01_03Spec

abbrev SmoothFamily (B : Charts (Space d)) (p : ℕ) :=
  ∀ i, SmoothFormValue (chartOpen B i) p

def smoothFamilyD {B : Charts (Space d)} (a : SmoothFamily B p) : SmoothFamily B (p+1) :=
  fun i => smoothD (a i)

def smoothFamilyProduct {B : Charts (Space d)} (a : SmoothFamily B p)
    (w : Family B E k) : Family B E (k+p) :=
  fun i => smoothProduct (a i) (w i)

def SmoothCompatible {B : Charts (Space d)} (a : SmoothFamily B p) : Prop :=
  ∀ i j (x : B.M), x ∈ (B.chart i).source → x ∈ (B.chart j).source →
    ∀ I : Slots d p, (coefficientValue (a i) I).val (B.chart i x) =
      ∑ J, tensorBundle B p j i x I J * (coefficientValue (a j) J).val (B.chart j x)

def ProductCompatible : Prop :=
  ∀ {d p k : ℕ} {B : Charts (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (a : SmoothFamily B p) (w : Family B E k), SmoothCompatible a → Compatible w →
      Compatible (smoothFamilyProduct a w)

def SmoothDerivativeCompatible : Prop :=
  ∀ {d p : ℕ} {B : Charts (Space d)} (a : SmoothFamily B p), SmoothCompatible a →
    SmoothCompatible (smoothFamilyD a)

def GlobalLeibniz : Prop :=
  ∀ {d p k : ℕ} {B : Charts (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (a : SmoothFamily B p) (w : Family B E k), SmoothCompatible a → Compatible w →
      Compatible (smoothFamilyProduct a w) ∧
      Compatible (smoothFamilyProduct (smoothFamilyD a) w) ∧
      Compatible (smoothFamilyProduct a (localD w)) ∧
      localD (smoothFamilyProduct a w) =
        smoothFamilyProduct (smoothFamilyD a) w +
        (-1 : ℤ)^p • (fun i => smoothProductNext (a i) (localD w i))


end JointAnalysis.AN11.D01_04Spec

namespace JointAnalysis.AN11.D01_04Spec
open Expected D01_03Spec ManifoldTestsSpec FrameChangeSpec
universe u
variable {d : ℕ}
open scoped Classical in
def volumeSign (J : Slots d d) : ℂ :=
  if h : Function.Bijective J then Equiv.Perm.sign (Equiv.ofBijective J h) • (1 : ℂ) else 0

/-- Positivity written as the Leibniz formula for the Jacobian determinant
equalling its absolute value. -/
def PositiveAtlas (B : Charts (Space d)) : Prop :=
  ∀ i j (x : B.M), x ∈ (B.chart i).source → x ∈ (B.chart j).source →
    ∑ J, tensorBundle B d j i x id J * volumeSign J = jac (atlas B) i j x

def ScalarRepresentative {B : Charts (Space d)} (i : B.I)
    (φ : TestSpace ℂ (chartOpen B i)) (f : B.M → ℂ) : Prop :=
  ∀ p, (p ∈ (B.chart i).source → f p = φ (B.chart i p)) ∧
    (p ∉ (B.chart i).source → f p = 0)

def TopOverlap : Prop :=
  ∀ {d : ℕ} {B : Charts (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (w : Family B E d), PositiveAtlas B → Compatible w →
    ∀ i j φ ψ f, ScalarRepresentative (B := B) i φ f → ScalarRepresentative (B := B) j ψ f →
      coefficientValue (w i) id φ = coefficientValue (w j) id ψ
structure ChartWeight (B : Charts (Space d)) (i : B.I) where
  val : B.M → ℂ
  test : TestSpace ℂ (chartOpen B i)
  rep : ScalarRepresentative (B := B) i test val

structure ChartPartition (B : Charts (Space d)) (K : Set B.M) where
  s : Finset B.I
  w : ∀ i, ChartWeight B i
  unity : ∀ x ∈ K, ∀ᶠ y in nhds x, ∑ i ∈ s, (w i).val y = 1

def PartitionExists : Prop :=
  ∀ {d : ℕ} (B : Charts (Space d)) (K : Set B.M), IsCompact K → Nonempty (ChartPartition B K)

variable {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    {B : Charts (Space d)} {K : Set B.M} {k : ℕ}

def Supported (w : Family B E k) (K : Set B.M) : Prop :=
  ∀ i I (φ : TestSpace ℂ (chartOpen B i)),
    (∀ x ∈ (B.chart i).target, (B.chart i).symm x ∈ K → ⇑φ =ᶠ[nhds x] 0) →
    coefficientValue (w i) I φ = 0

def traceForm (P : ChartPartition B K) (w : Family B E d) : E :=
  ∑ i ∈ P.s, coefficientValue (w i) id (P.w i).test

def TraceIndependent : Prop :=
  ∀ {d : ℕ} {B : Charts (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (w : Family B E d), PositiveAtlas B → Compatible w →
    ∀ K L (P : ChartPartition B K) (Q : ChartPartition B L),
      Supported w K → Supported w L → traceForm P w = traceForm Q w

def Stokes : Prop :=
  ∀ {n : ℕ} {B : Charts (Space (n+1))} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (w : Family B E n), PositiveAtlas B → Compatible w →
    ∀ K (P : ChartPartition B K), Supported w K → traceForm P (localD w) = 0

def SmoothSupported {p : ℕ} (a : SmoothFamily B p) (S : Set B.M) : Prop :=
  ∀ i I x, x ∈ (B.chart i).target → (B.chart i).symm x ∉ S →
    (coefficientValue (a i) I).val x = 0

def changeDegree {m n : ℕ} (h : m = n) (v : Family B E m) : Family B E n :=
  fun i => Eq.mp (congrArg (DistFormValue (chartOpen B i) E) h) (v i)

/-- Integrate ω ∧ η using η ∧ ω and graded commutativity. -/
def pairing {p : ℕ} (P : ChartPartition B K) (w : Family B E k) (a : SmoothFamily B p)
    (h : k+p = d) : E :=
  (-1 : ℤ)^(k*p) • traceForm P (changeDegree h (smoothFamilyProduct a w))

def PairingIndependent : Prop :=
  ∀ {d k p : ℕ} {B : Charts (Space d)} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (w : Family B E k) (a : SmoothFamily B p), PositiveAtlas B → Compatible w →
    SmoothCompatible a → ∀ (h : k+p = d) K L (P : ChartPartition B K) (Q : ChartPartition B L),
      SmoothSupported a K → SmoothSupported a L → pairing P w a h = pairing Q w a h

def OrientedTranspose : Prop :=
  ∀ {k q : ℕ} {B : Charts (Space (k+q+1))} {E : Type u} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (w : Family B E k) (a : SmoothFamily B q), PositiveAtlas B → Compatible w →
    SmoothCompatible a → ∀ K, IsCompact K → SmoothSupported a K →
      SmoothSupported (smoothFamilyD a) K ∧
      ∀ P : ChartPartition B K,
        pairing P (localD w) a (Nat.succ_add k q) =
          (-1 : ℤ)^(k+1) • pairing P w (smoothFamilyD a) rfl

end JointAnalysis.AN11.D01_04Spec
