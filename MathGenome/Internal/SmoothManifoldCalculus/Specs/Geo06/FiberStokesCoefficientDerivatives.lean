import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothPartitions
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Algebra.BigOperators.Fin

/-! Fixed compact coordinate integrals and the base-first splitting in D04.05. -/
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped Topology BigOperators
open Set Filter MeasureTheory

namespace Specs.Geo06.FiberStokesCoefficientDerivatives

universe u v w

abbrev Form (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  E [⋀^Fin k]→L[ℝ] ℝ

/-- A local ambient extension on a specified relative domain. -/
def LocallyExtendsAt {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Set E) (f : E → F) (p : E) (order : ℕ∞ := 1) : Prop :=
  ∃ (N : Set E) (G : E → F), IsOpen N ∧ p ∈ N ∧ ContDiffOn ℝ order G N ∧
    EqOn G f (N ∩ D)

/-- A continuous linear contraction is specified by its exact base-first evaluation. -/
def fixBaseArgumentsType :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l r : ℕ}, (Fin l → E) → Form E (l + r) →L[ℝ] Form E r

def fixFiberArgumentsType :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l r : ℕ}, (Fin r → E) → Form E (l + r) →L[ℝ] Form E l

private theorem append_update_right {E : Type u} {l r : ℕ}
    [DecidableEq (Fin r)] [DecidableEq (Fin (l + r))] (v : Fin l → E)
    (w : Fin r → E) (i : Fin r) (x : E) :
    Fin.append v (Function.update w i x) = Function.update (Fin.append v w) (i.natAdd l) x := by
  funext j
  refine Fin.addCases (m := l) (n := r) (fun k => ?_) (fun k => ?_) j
  · have h : k.castAdd r ≠ i.natAdd l := by
      intro he
      have := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    simp [Function.update_of_ne h]
  · by_cases h : k = i
    · subst k
      simp
    · have h' : k.natAdd l ≠ i.natAdd l := fun he => h (Fin.ext (by
        have := congrArg Fin.val he
        simp only [Fin.val_natAdd] at this
        omega))
      simp [Function.update_of_ne h, Function.update_of_ne h']

private theorem append_update_left {E : Type u} {l r : ℕ}
    [DecidableEq (Fin l)] [DecidableEq (Fin (l + r))] (v : Fin l → E)
    (w : Fin r → E) (i : Fin l) (x : E) :
    Fin.append (Function.update v i x) w = Function.update (Fin.append v w) (i.castAdd r) x := by
  funext j
  refine Fin.addCases (m := l) (n := r) (fun k => ?_) (fun k => ?_) j
  · by_cases h : k = i
    · subst k
      simp
    · have h' : k.castAdd r ≠ i.castAdd r := fun he => h (Fin.ext (congrArg (@Fin.val (l + r)) he))
      simp [Function.update_of_ne h, Function.update_of_ne h']
  · have h : k.natAdd l ≠ i.castAdd r := by
      intro he
      have := congrArg Fin.val he
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    simp [Function.update_of_ne h]

/-- Fix the leading slots and retain the alternating form in the remaining slots. -/
def fixBaseArgumentsValue : fixBaseArgumentsType.{u} :=
  fun {E} _ _ {l r} v =>
    AlternatingMap.mkContinuousLinear
      { toFun := fun A =>
          { toFun := fun w => A (Fin.append v w)
            map_update_add' := fun [DecidableEq _] w i x y => by
              change A (Fin.append v (Function.update w i (x + y))) = _
              simp only [append_update_right]
              exact A.map_update_add (Fin.append v w) (i.natAdd l) x y
            map_update_smul' := fun [DecidableEq _] w i c x => by
              change A (Fin.append v (Function.update w i (c • x))) = _
              simp only [append_update_right]
              exact A.map_update_smul (Fin.append v w) (i.natAdd l) c x
            map_eq_zero_of_eq' := fun w i j h hij =>
              A.map_eq_zero_of_eq _ (i := i.natAdd l) (j := j.natAdd l)
                (by simpa only [Fin.append_right] using h)
                (fun he => hij (Fin.ext (by
                  have := congrArg Fin.val he
                  simp only [Fin.val_natAdd] at this
                  omega))) }
        map_add' := fun _ _ => by ext w; rfl
        map_smul' := fun _ _ => by ext w; rfl }
      (∏ i, ‖v i‖)
      (fun A w => by
        change ‖A (Fin.append v w)‖ ≤ (∏ i, ‖v i‖) * ‖A‖ * ∏ j, ‖w j‖
        rw [mul_comm (∏ i, ‖v i‖) ‖A‖]
        simpa only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, mul_assoc] using
          A.le_opNorm (Fin.append v w))

/-- Fix the trailing slots, preserving base-first order. -/
def fixFiberArgumentsValue : fixFiberArgumentsType.{u} :=
  fun {E} _ _ {l r} w =>
    AlternatingMap.mkContinuousLinear
      { toFun := fun A =>
          { toFun := fun v => A (Fin.append v w)
            map_update_add' := fun [DecidableEq _] v i x y => by
              change A (Fin.append (Function.update v i (x + y)) w) = _
              simp only [append_update_left]
              exact A.map_update_add (Fin.append v w) (i.castAdd r) x y
            map_update_smul' := fun [DecidableEq _] v i c x => by
              change A (Fin.append (Function.update v i (c • x)) w) = _
              simp only [append_update_left]
              exact A.map_update_smul (Fin.append v w) (i.castAdd r) c x
            map_eq_zero_of_eq' := fun v i j h hij =>
              A.map_eq_zero_of_eq _ (i := i.castAdd r) (j := j.castAdd r)
                (by simpa only [Fin.append_left] using h)
                (fun he => hij (Fin.ext (congrArg (@Fin.val (l + r)) he))) }
        map_add' := fun _ _ => by ext v; rfl
        map_smul' := fun _ _ => by ext v; rfl }
      (∏ j, ‖w j‖)
      (fun A v => by
        change ‖A (Fin.append v w)‖ ≤ (∏ j, ‖w j‖) * ‖A‖ * ∏ i, ‖v i‖
        rw [mul_comm (∏ j, ‖w j‖) ‖A‖, mul_assoc,
          mul_comm (∏ j, ‖w j‖) (∏ i, ‖v i‖)]
        simpa only [Fin.prod_univ_add, Fin.append_left, Fin.append_right] using
          A.le_opNorm (Fin.append v w))

def hasFDerivAt_integral_compact_of_mem_nhdsType : Prop :=
  ∀ {X : Type u} {Y : Type v} {Z : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (K : Set Y) (hK : IsCompact K) (s : Set X) (x₀ : X) (hs : s ∈ 𝓝 x₀)
    (F : X × Y → Z) (G : X × Y → X →L[ℝ] Z)
    (hF : ContinuousOn F (s ×ˢ K)) (hG : ContinuousOn G (s ×ˢ K))
    (hD : ∀ x ∈ s, ∀ y ∈ K, HasFDerivAt (fun z => F (z, y)) (G (x, y)) x),
    HasFDerivAt (fun x => ∫ y in K, F (x, y) ∂μ)
      (∫ y in K, G (x₀, y) ∂μ) x₀

def hasFDerivAt_sum_integral_compactType : Prop :=
  ∀ {ι : Type w} {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (I : Finset ι) (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (K : ι → Set Y) (hK : ∀ i ∈ I, IsCompact (K i))
    (s : Set X) (x₀ : X) (hs : s ∈ 𝓝 x₀)
    (F : ι → X × Y → ℝ) (G : ι → X × Y → X →L[ℝ] ℝ)
    (hF : ∀ i ∈ I, ContinuousOn (F i) (s ×ˢ K i))
    (hG : ∀ i ∈ I, ContinuousOn (G i) (s ×ˢ K i))
    (hD : ∀ i ∈ I, ∀ x ∈ s, ∀ y ∈ K i, HasFDerivAt (fun z => F i (z, y)) (G i (x, y)) x),
    HasFDerivAt (fun x => ∑ i ∈ I, ∫ y in K i, F i (x, y) ∂μ)
      (∑ i ∈ I, ∫ y in K i, G i (x₀, y) ∂μ) x₀

def hasFDerivAt_integral_compactType : Prop :=
  ∀ {X : Type u} {Y : Type v} {Z : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (K : Set Y) (hK : IsCompact K)
    (F : X × Y → Z) (G : X × Y → X →L[ℝ] Z) (x₀ : X)
    (hF : Continuous F) (hG : Continuous G)
    (hD : ∀ x y, HasFDerivAt (fun z => F (z, y)) (G (x, y)) x),
    HasFDerivAt (fun x => ∫ y in K, F (x, y) ∂μ)
      (∫ y in K, G (x₀, y) ∂μ) x₀

def removeNth_append_rightType : Prop :=
  ∀ {A : Type u} {l r : ℕ} (v : Fin l → A) (w : Fin (r + 1) → A) (j : Fin (r + 1)),
    (j.natAdd l).removeNth (Fin.append (m := l) (n := r + 1) v w) = Fin.append v (j.removeNth w)

def extDeriv_base_firstType : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l r : ℕ} {F : X × Y → ((X × Y) [⋀^Fin (l + r)]→L[ℝ] ℝ)} {z : X × Y}
    (hF : DifferentiableAt ℝ F z)
    (v : Fin l → X) (w : Fin (r + 1) → Y),
    let args := Fin.append (fun i => (v i, 0)) (fun i => (0, w i))
    extDeriv F z args =
      (∑ i : Fin l, (-1 : ℤ) ^ i.val •
        fderiv ℝ (fun x => F x ((i.castAdd (r + 1)).removeNth args)) z (v i, 0)) +
      (-1 : ℤ) ^ l • (∑ j : Fin (r + 1), (-1 : ℤ) ^ j.val •
        fderiv ℝ (fun x => F x (Fin.append (fun i => (v i, 0)) (j.removeNth (fun i => (0, w i))))) z (0, w j))

def extDeriv_base_first_partialsType : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l r : ℕ} {F : X × Y → ((X × Y) [⋀^Fin (l + r)]→L[ℝ] ℝ)}
    {x : X} {y : Y} (hF : DifferentiableAt ℝ F (x, y))
    (v : Fin l → X) (w : Fin (r + 1) → Y),
    let args := Fin.append (fun i => (v i, 0)) (fun i => (0, w i))
    extDeriv F (x, y) args =
      (∑ i : Fin l, (-1 : ℤ) ^ i.val •
        fderiv ℝ (fun u => F (u, y) ((i.castAdd (r + 1)).removeNth args)) x (v i)) +
      (-1 : ℤ) ^ l • (∑ j : Fin (r + 1), (-1 : ℤ) ^ j.val •
        fderiv ℝ (fun t => F (x, t) (Fin.append (fun i => (v i, 0))
          (j.removeNth (fun i => (0, w i))))) y (w j))

def extDeriv_integral_compactType : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {l : ℕ} (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (K : Set Y) (hK : IsCompact K) (s : Set X) (x₀ : X) (hs : s ∈ 𝓝 x₀)
    (F : X × Y → (X [⋀^Fin l]→L[ℝ] ℝ))
    (G : X × Y → X →L[ℝ] (X [⋀^Fin l]→L[ℝ] ℝ))
    (hF : ContinuousOn F (s ×ˢ K)) (hG : ContinuousOn G (s ×ˢ K))
    (hD : ∀ x ∈ s, ∀ y ∈ K, HasFDerivAt (fun z => F (z, y)) (G (x, y)) x),
    extDeriv (fun x => ∫ y in K, F (x, y) ∂μ) x₀ =
      ∫ y in K, extDeriv (fun x => F (x, y)) x₀ ∂μ

def removeNth_append_leftType : Prop :=
  ∀ {A : Type u} {l r : ℕ} (v : Fin (l + 1) → A) (w : Fin (r + 1) → A)
    (i : Fin (l + 1)),
    ((i.castAdd (r + 1)).removeNth (Fin.append (m := l + 1) (n := r + 1) v w)) ∘
        Fin.cast (Nat.add_right_comm l r 1) =
      Fin.append (i.removeNth v) w

def extDeriv_base_first_of_componentsType : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l r : ℕ} {F : X × Y → ((X × Y) [⋀^Fin ((l + 1) + r)]→L[ℝ] ℝ)}
    {x : X} {y : Y} (hF : DifferentiableAt ℝ F (x, y))
    (v : Fin (l + 1) → X) (w : Fin (r + 1) → Y)
    (A : X → (X [⋀^Fin l]→L[ℝ] ℝ)) (B : Y → (Y [⋀^Fin r]→L[ℝ] ℝ))
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B y)
    (horiz : ∀ u (v' : Fin l → X), A u v' =
      F (u, y) ((Fin.append (fun i => (v' i, 0)) (fun j => (0, w j))) ∘
        Fin.cast (Nat.add_right_comm l r 1).symm))
    (vert : ∀ t (w' : Fin r → Y), B t w' =
      F (x, t) (Fin.append (fun i => (v i, 0)) (fun j => (0, w' j)))),
    extDeriv F (x, y) (Fin.append (m := l + 1) (n := r + 1) (fun i => (v i, 0)) (fun i => (0, w i))) =
      extDeriv A x v + (-1 : ℤ) ^ (l + 1) • extDeriv B y w

def integral_extDeriv_base_firstType : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {l r : ℕ} (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (K : Set Y) (hK : IsCompact K) (s : Set X) (x : X) (hs : s ∈ 𝓝 x)
    (v : Fin (l + 1) → X) (w : Fin (r + 1) → Y)
    (F : X × Y → ((X × Y) [⋀^Fin ((l + 1) + r)]→L[ℝ] ℝ))
    (A : X × Y → (X [⋀^Fin l]→L[ℝ] ℝ)) (B : Y → (Y [⋀^Fin r]→L[ℝ] ℝ))
    (G : X × Y → X →L[ℝ] (X [⋀^Fin l]→L[ℝ] ℝ))
    (hF : ∀ y ∈ K, DifferentiableAt ℝ F (x, y))
    (hA : ContinuousOn A (s ×ˢ K)) (hG : ContinuousOn G (s ×ˢ K))
    (hD : ∀ u ∈ s, ∀ y ∈ K, HasFDerivAt (fun t => A (t, y)) (G (u, y)) u)
    (hB : ∀ y ∈ K, DifferentiableAt ℝ B y)
    (hBi : IntegrableOn (fun y => extDeriv B y w) K μ)
    (horiz : ∀ u y (v' : Fin l → X), A (u, y) v' =
      F (u, y) ((Fin.append (fun i => (v' i, 0)) (fun j => (0, w j))) ∘
        Fin.cast (Nat.add_right_comm l r 1).symm))
    (vert : ∀ t (w' : Fin r → Y), B t w' =
      F (x, t) (Fin.append (fun i => (v i, 0)) (fun j => (0, w' j)))),
    (∫ y in K, extDeriv F (x, y)
      (Fin.append (m := l + 1) (n := r + 1) (fun i => (v i, 0)) (fun i => (0, w i))) ∂μ) =
      extDeriv (fun u => ∫ y in K, A (u, y) ∂μ) x v +
        (-1 : ℝ) ^ (l + 1) • (∫ y in K, extDeriv B y w ∂μ)

def hasFDerivAt_integral_compact_of_local_extensionsType : Prop :=
  ∀ {X : Type u} {Y : Type v} {Z : Type w}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (K : Set Y) (hK : IsCompact K) (s : Set X) (hs : IsOpen s) {x₀ : X} (hx₀ : x₀ ∈ s)
    (F : X × Y → Z)
    (hF : ∀ p ∈ s ×ˢ K, ∃ (N : Set (X × Y)) (E : X × Y → Z),
      IsOpen N ∧ p ∈ N ∧ ContDiffOn ℝ 1 E N ∧ EqOn E F (N ∩ (s ×ˢ K))),
    HasFDerivAt (fun x => ∫ y in K, F (x, y) ∂μ)
      (∫ y in K, fderiv ℝ (fun z => F (z, y)) x₀ ∂μ) x₀

section LocalSplitting

variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {l r : ℕ}

private def reindexForm {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℕ} (h : a = b) : Form E a →L[ℝ] Form E b := by
  subst b
  exact ContinuousLinearMap.id ℝ _

private theorem reindexForm_apply {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℕ} (h : a = b) (ω : Form E a) (v : Fin b → E) :
    reindexForm h ω v = ω (v ∘ Fin.cast h) := by
  subst b
  rfl

/-- The horizontal (l)-form uses the entire fixed fiber tuple. -/
def horizontalCoefficient (w : Fin (r + 1) → Y) :
    Form (X × Y) ((l + 1) + r) →L[ℝ] Form X l :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inl ℝ X Y)).comp
    ((fixFiberArgumentsValue (l := l) (fun j => (0, w j))).comp
      (reindexForm (Nat.add_right_comm l r 1).symm))

/-- The vertical (r)-form uses all (l+1) fixed base arguments. -/
def verticalCoefficient (v : Fin (l + 1) → X) :
    Form (X × Y) ((l + 1) + r) →L[ℝ] Form Y r :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ X Y)).comp
    (fixBaseArgumentsValue (r := r) (fun i => (v i, 0)))

@[simp] theorem horizontalCoefficient_apply (w : Fin (r + 1) → Y)
    (A : Form (X × Y) ((l + 1) + r)) (v : Fin l → X) :
    horizontalCoefficient w A v =
      A (Fin.append (m := l) (n := r + 1) (fun i => (v i, 0)) (fun j => (0, w j)) ∘
        Fin.cast (Nat.add_right_comm l r 1).symm) := by
  change reindexForm (Nat.add_right_comm l r 1).symm A
    (Fin.append (m := l) (n := r + 1) (fun i => (v i, 0)) (fun j => (0, w j))) = _
  rw [reindexForm_apply]

@[simp] theorem verticalCoefficient_apply (v : Fin (l + 1) → X)
    (A : Form (X × Y) ((l + 1) + r)) (w : Fin r → Y) :
    verticalCoefficient v A w =
      A (Fin.append (fun i => (v i, 0)) (fun j => (0, w j))) := rfl

/-- On the fixed compact set the two output coefficients are evaluated from
the same local ambient extension of the given input. -/
def HasMixedDerivatives (s : Set X) (D K : Set Y) (x : X)
    (v : Fin (l + 1) → X) (w : Fin (r + 1) → Y)
    (P : X × Y → Form (X × Y) ((l + 1) + r)) (bulk vertical : Y → ℝ) : Prop :=
  ∀ y ∈ K, ∃ (N : Set (X × Y)) (G : X × Y → Form (X × Y) ((l + 1) + r)),
    IsOpen N ∧ (x, y) ∈ N ∧ ContDiffOn ℝ 1 G N ∧ EqOn G P (N ∩ (s ×ˢ D)) ∧
    bulk y = extDeriv G (x, y) (Fin.append (m := l + 1) (n := r + 1)
      (fun i => (v i, 0)) (fun i => (0, w i))) ∧
    vertical y = extDeriv (fun t => verticalCoefficient v (G (x, t))) y w

end LocalSplitting

/-- The horizontal derivative passes through a weighted fixed compact integral.
The vertical derivative acts on the contracted form before weighting. -/
def integral_extDeriv_base_first_of_local_extensionsType : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {l r : ℕ}
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (s : Set X) (hs : IsOpen s) (x : X) (hx : x ∈ s)
    (D K : Set Y), IsCompact K → K ⊆ D →
    ∀ (v : Fin (l + 1) → X) (w : Fin (r + 1) → Y)
      (P : X × Y → Form (X × Y) ((l + 1) + r)) (ρ bulk vertical : Y → ℝ),
    (∀ p ∈ s ×ˢ K, LocallyExtendsAt (s ×ˢ D) P p) →
    (∀ y ∈ K, LocallyExtendsAt D ρ y) →
    HasMixedDerivatives s D K x v w P bulk vertical →
    IntegrableOn (fun y => ρ y * vertical y) K μ →
    (∫ y in K, ρ y * bulk y ∂μ) =
      extDeriv (fun u => ∫ y in K, ρ y • horizontalCoefficient w (P (u, y)) ∂μ) x v +
      (-1 : ℝ) ^ (l + 1) * (∫ y in K, ρ y * vertical y ∂μ)

/-- The pieces of the fixed finite localization may use separate chart
domains, weights, compact supports and ambient representatives. -/
def sum_integral_extDeriv_base_first_of_local_extensionsType : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] {l r : ℕ}
    {ι : Type w} (I : Finset ι) (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (s : Set X) (hs : IsOpen s) (x : X) (hx : x ∈ s)
    (D K : ι → Set Y), (∀ i ∈ I, IsCompact (K i)) → (∀ i ∈ I, K i ⊆ D i) →
    ∀ (v : Fin (l + 1) → X) (w : ι → Fin (r + 1) → Y)
      (P : ι → X × Y → Form (X × Y) ((l + 1) + r)) (ρ bulk vertical : ι → Y → ℝ),
    (∀ i ∈ I, ∀ p ∈ s ×ˢ K i, LocallyExtendsAt (s ×ˢ D i) (P i) p) →
    (∀ i ∈ I, ∀ y ∈ K i, LocallyExtendsAt (D i) (ρ i) y) →
    (∀ i ∈ I, HasMixedDerivatives s (D i) (K i) x v (w i) (P i) (bulk i) (vertical i)) →
    (∀ i ∈ I, IntegrableOn (fun y => ρ i y * vertical i y) (K i) μ) →
    (∑ i ∈ I, ∫ y in K i, ρ i y * bulk i y ∂μ) =
      extDeriv (fun u => ∑ i ∈ I, ∫ y in K i,
        ρ i y • horizontalCoefficient (w i) (P i (u, y)) ∂μ) x v +
      (-1 : ℝ) ^ (l + 1) * (∑ i ∈ I, ∫ y in K i, ρ i y * vertical i y ∂μ)

section SignedCharts

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.PartitionData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.FormPullbackData _root_.SmoothManifolds.LocalIntegrationData

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

/-- The actual partition multiplier in the signed coordinate integral. -/
def chartMultiplier (s : SignedCharts S) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (ρ : M → ℝ) : Euclidean n → ℝ := by
  classical
  exact extendModel fun y => if hy : y ∈ c.target then
    signValue (s.sign c hc ⟨c.symm y, c.map_target hy⟩) * ρ (c.symm y) else 0

/-- Smooth partition weights times the locally constant sign extend smoothly
at every point in the relative chart domain, including on its face. -/
def chartMultiplier_locallyExtendsAtType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (s : SignedCharts S) (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val)
    (ρ : M → ℝ), ScalarSmooth S.smoothStructure.val ρ →
    ∀ y ∈ Subtype.val '' c.target,
      LocallyExtendsAt (Subtype.val '' c.target) (chartMultiplier s c hc ρ) y ⊤

def signedCoordinateCoefficient_eq_chartMultiplier_mulType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (s : SignedCharts S) (K : FiberCoordinates S) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (ρ : M → ℝ) (ω : Field S n) (y : Euclidean n),
    signedCoordinateCoefficient s K c hc (fun p => ρ p • ω p) y =
      chartMultiplier s c hc ρ y * coordinateCoefficient K c hc ω y

end SignedCharts

end Specs.Geo06.FiberStokesCoefficientDerivatives
