import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Graded
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvUnit
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMulti

open scoped BigOperators

namespace LocalUniformity.InvPolarizeSpec

open InvPolySpec InvMultidegreeDataSpec InvSizeSpec GradedSpec
open Classical

noncomputable section
set_option maxHeartbeats 3000000

universe u v w

/-- The head multiplicity and the sum of the remaining multiplicities.
On square-free indices this is the weight of the corresponding subset. -/
def weight {t : ℕ} (α : Fin (t + 1) → ℕ) : Fin 2 → ℕ :=
  ![α 0, ∑ i : Fin t, α i.succ]

theorem weight_add {t : ℕ} (a b : Fin (t + 1) → ℕ) :
    weight (a + b) = weight a + weight b := by
  funext i
  fin_cases i
  · rfl
  · exact Finset.sum_add_distrib (s := Finset.univ) (f := fun j : Fin t => a j.succ)
      (g := fun j : Fin t => b j.succ)

theorem weight_mono {t : ℕ} : Monotone (weight (t := t)) := by
  intro a b h i
  fin_cases i
  · exact h 0
  · exact Finset.sum_le_sum (s := Finset.univ) fun (j : Fin t) _ => h j.succ

theorem weight_degree {t : ℕ} (a : Fin (t + 1) → ℕ) :
    totalDegree (weight a) = totalDegree a := by
  rw [totalDegree, Fin.sum_univ_two]
  simp only [weight, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (Fin.sum_univ_succ a).symm

def inputTop (t : ℕ) : Fin 2 → ℕ := ![1,t]

def inputDegree (t : ℕ) : DegreeSet 2 where
  indices := Set.Iic (inputTop t)
  downwardClosed := fun _ _ h h' => h.trans h'
  bound := t + 1
  totalDegree_le a ha := by
    calc
      totalDegree a ≤ totalDegree (inputTop t) := Finset.sum_le_sum fun i _ => ha i
      _ = t + 1 := by simp [totalDegree, inputTop, Fin.sum_univ_two, Nat.add_comm]

def slotDegree (t : ℕ) : DegreeSet (t + 1) where
  indices := {a | weight a ∈ (inputDegree t).indices}
  downwardClosed := fun _ _ h h' => (inputDegree t).downwardClosed (weight_mono h) h'
  bound := t + 1
  totalDegree_le a ha := by
    rw [← weight_degree]
    exact (inputDegree t).totalDegree_le _ ha

def subsetDegree (t : ℕ) : DegreeSet (t + 1) where
  indices := Set.Iic (fun _ => 1)
  downwardClosed := fun _ _ h h' => h.trans h'
  bound := t + 1
  totalDegree_le a ha := by
    change (∑ i, a i) ≤ t + 1
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)

abbrev squareFree (t : ℕ) : LowerSet (Fin (t + 1) → ℕ) :=
  ⟨(subsetDegree t).indices, (subsetDegree t).downwardClosed⟩

theorem weight_squareFree {t : ℕ} {a : Fin (t + 1) → ℕ}
    (h : a ∈ squareFree t) : weight a ∈ (inputDegree t).indices := by
  change a ≤ (fun _ => 1) at h
  intro i
  fin_cases i
  · exact h 0
  · change (∑ j : Fin t, a j.succ) ≤ t
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin t) _ => h j.succ)

theorem weight_nonzero {t : ℕ} {a : Fin (t + 1) → ℕ} (h : a ≠ 0) : weight a ≠ 0 := by
  intro he
  apply h
  funext i
  have hn : totalDegree a = 0 := by rw [← weight_degree, he]; simp [totalDegree]
  have hi := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change a i ≤ totalDegree a at hi
  exact Nat.eq_zero_of_le_zero (hn ▸ hi)

def slotFiltration {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    (L : Filtration N (inputDegree t)) : Filtration N (slotDegree t) where
  layer a := L.layer (weight a)
  layer_zero := by
    have hw : weight (0 : Fin (t + 1) → ℕ) = 0 := by
      funext i
      fin_cases i <;> simp [weight]
    rw [hw, L.layer_zero]
  decreasing := fun _ _ h => L.decreasing (weight_mono h)
  trivial := fun _ h => L.trivial _ h
  bracket_mem := by
    intro a b X Y hX hY
    rw [weight_add]
    exact L.bracket_mem hX hY

def weightTag {t : ℕ} (a : Tag (slotDegree t)) : Tag (inputDegree t) :=
  ⟨⟨weight (index a), (inputDegree t).totalDegree_le _ a.property.1⟩,
    a.property.1, weight_nonzero a.property.2⟩

def diagonal {t : ℕ} (x : Fin 2 → ℝ) : Fin (t + 1) → ℝ :=
  Fin.cons (x 0) (fun _ => x 1)

def factorialWeight {t : ℕ} (a : Fin (t + 1) → ℕ) : ℝ :=
  ((weight a 1).factorial : ℝ)

def substituteTags {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {L : Filtration N (inputDegree t)} (x : Model L) :
    Model (slotFiltration L) :=
  fun a => if index a ∈ squareFree t then factorialWeight (index a) • x (weightTag a) else 0

def polarizedLog {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {L : Filtration N (inputDegree t)} (p : Trajectory L) (x : Fin (t + 1) → ℝ) :
    Model (slotFiltration L) :=
  fun a => if index a ∈ squareFree t then
    (monomial (index a) x * factorialWeight (index a)) •
      (⟨p.coefficient (weightTag a).val, p.mem_layer (weightTag a).val⟩ : L.layer (weight (index a)))
    else 0

def diagonalStatement.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {t : ℕ} {L : Filtration N (inputDegree t)}
    (p : Trajectory L) x, polarizedLog p (diagonal (t := t) x) =
      substituteTags (L := L) (lift p x)

def substitutionStatement.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {t : ℕ} (L : Filtration N (inputDegree t)),
    (∀ x, substituteTags (L := L) x ∈ supported (slotFiltration L) (squareFree t : Set _)) ∧
    (∀ x y, substituteTags (bracket L x y) =
      project (slotFiltration L) (squareFree t : Set _)
        (bracket (slotFiltration L) (substituteTags (L := L) x) (substituteTags (L := L) y))) ∧
    ∀ (p : Trajectory L) x, polarizedLog p (diagonal (t := t) x) = substituteTags (L := L) (lift p x)

def inputTopTag (t : ℕ) : Tag (inputDegree t) :=
  ⟨⟨inputTop t, (inputDegree t).totalDegree_le _ (show inputTop t ≤ inputTop t from le_rfl)⟩,
    (show inputTop t ≤ inputTop t from le_rfl), by
    intro h
    have := congrFun h 0
    simp [inputTop] at this⟩

def fullTag (t : ℕ) : Tag (slotDegree t) :=
  ⟨⟨fun _ => 1, by simp [slotDegree, totalDegree]⟩,
    weight_squareFree (show (fun _ : Fin (t + 1) => 1) ≤ _ from le_rfl), by
      intro h
      have := congrFun h 0
      simp at this⟩

def properInputTags (t : ℕ) : LowerSet (Fin 2 → ℕ) :=
  ⟨{a | ¬ inputTop t ≤ a}, fun _ _ hab hb hc => hb (hc.trans hab)⟩

/-- An affine map with rational linear coefficients and arbitrary real offsets. -/
structure AffineInput (r : ℕ) where
  slope : Fin 2 → Fin r → ℚ
  offset : Fin 2 → ℝ

def AffineInput.eval {r : ℕ} (f : AffineInput r) (x : Fin r → ℝ) : Fin 2 → ℝ :=
  fun i => f.offset i + ∑ j, (f.slope i j : ℝ) * x j

theorem weight_full (t : ℕ) : weight (index (fullTag t)) = inputTop t := by
  funext i
  fin_cases i <;> simp [weight, fullTag, inputTop]

/-- Scalar observables, one for each coordinate, on a common trajectory. -/
def ControlledObservables {P : NilpotentLieGroup.{u,v}} {k d m : ℕ}
    {Y : FilteredNilmanifold P k} (B : AdaptedIntegralBasis Y d)
    (A : ℝ) (C : ℕ) (f : Fin m → Y.Quotient → ℂ) : Prop :=
  ∀ j, ControlledObservable B A C (f j)

/-- Construction and cancellation on the actual full and proper-tag quotients.
The group maps are specified in exponential coordinates on the whole lifts.
The conclusion parameter allows a companion to retain data about the same slot grid. -/
def polarizationStatementWith.{a,b}
    (conclusion : ∀ {N : NilpotentLieGroup.{a,b}} {t : ℕ}
      {L : Filtration N (inputDegree t)} {bs : ComponentBases (slotFiltration L)}
      {qs : ℕ}, GridModel bs qs (squareFree t : Set _) → ℝ → ℕ → Prop → Prop) : Prop :=
  ∀ t k c n : ℕ, ∃ C : ℕ,
  ∀ {N : NilpotentLieGroup.{a,b}} {d e : ℕ}
    (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
    (L : Filtration N (inputDegree t)) (A : ℝ) (φ : ScalarTest L M)
    (btop : Module.Basis (Fin e) ℝ (L.layer (inputTop t)))
    (η : L.layer (inputTop t) →ₗ[ℝ] ℝ),
    1 ≤ t → 2 ≤ A → N.lowerCentral (n + 1) = ⊥ →
    φ.IsControlled B A c → InvUnitSpec.ControlledCentralBasis B A c btop →
    HasVerticalFrequency M η φ.observable → (∀ j, |η (btop j)| ≤ Q A c) →
    ∃ (a γ : N.G) (p : Trajectory L)
      (bs : ComponentBases (slotFiltration L)) (qs : ℕ)
      (P : GridModel bs qs (squareFree t : Set _))
      (bg : ComponentBases L) (qg : ℕ)
      (G : GridModel bg qg Set.univ)
      (R : GridModel bg qg (properInputTags t : Set _))
      (eG : G.group.G →* N.G) (iG : G.group.G →* P.group.G)
      (qG : G.group.G →* R.group.G)
      (LP : Filtration P.group (subsetDegree t))
      (p' : Trajectory LP)
      (m m₀ : ℕ) (χ : P.space.Quotient → EuclideanSpace ℂ (Fin m))
      (χ₀ : P.space.Quotient → EuclideanSpace ℂ (Fin m₀))
      (T : Submodule ℝ P.group.Algebra) (η₁ η₀ : T →ₗ[ℝ] ℝ)
      (LR : Filtration R.group (totalDegreeSet 2 t)) (q : Trajectory LR)
      (f : Fin m → R.space.Quotient → ℂ),
      conclusion P A C (
      γ ∈ M.lattice ∧ B.chainDistance 1 a ≤ Q A C ∧ p.logPolynomial 0 = 0 ∧
      (∀ x, p.eval x = a⁻¹ * φ.trajectory.eval x * γ⁻¹) ∧
      0 < qs ∧ (qs : ℝ) ≤ Q A C ∧ 0 < qg ∧ (qg : ℝ) ≤ Q A C ∧
      IsControlledBasis bs B A C ∧ IsControlledBasis bg B A C ∧
      (∀ x : supported L Set.univ, eG (G.expCoordinates x) = N.exp (evaluate L x)) ∧
      (∀ x : supported L Set.univ, ∃ y : supported (slotFiltration L) (squareFree t : Set _),
        y.val = substituteTags (L := L) x.val ∧ iG (G.expCoordinates x) = P.expCoordinates y) ∧
      (∀ x : supported L Set.univ, ∃ y : supported L (properInputTags t : Set _),
        y.val = project L (properInputTags t : Set _) x.val ∧
        qG (G.expCoordinates x) = R.expCoordinates y) ∧
      (∀ g ∈ G.space.lattice, eG g ∈ M.lattice ∧ iG g ∈ P.space.lattice ∧
        qG g ∈ R.space.lattice) ∧
      (∀ α, LP.layer α = P.filtration.layer α) ∧
      (∀ x, (P.coordinates.symm (p'.logPolynomial x)).val = polarizedLog p x) ∧
      (∀ z, z ∈ T ↔ z ∈ P.space.lieLayer (t + 1)) ∧
      (∀ z : T, ∀ w : L.layer (inputTop t),
        (w : N.Algebra) = ((P.coordinates.symm z.val).val (fullTag t) : N.Algebra) →
        η₁ z = η w / (t.factorial : ℝ) ∧
        η₀ z = η w / ((t + 1 : ℕ) * t.factorial : ℝ)) ∧
      ControlledFiltration P.basis A C LP ∧
      ControlledVectorObservable P.basis A C χ ∧ ControlledVectorObservable P.basis A C χ₀ ∧
      IsUnitVectorObservable χ ∧ IsUnitVectorObservable χ₀ ∧
      HasVectorVerticalFrequency η₁ χ ∧ HasVectorVerticalFrequency η₀ χ₀ ∧
      ControlledFiltration R.basis A C LR ∧ ControlledObservables R.basis A C f ∧
      (∀ x, q.eval x = qG (G.group.exp (G.coordinates
        ⟨lift p x, by ext i; simp [supported, project]⟩))) ∧
      (∀ j (g : G.group.G), f j (QuotientGroup.mk (qG g)) =
        φ.observable (QuotientGroup.mk (a * eG g)) *
          conjugate (χ (QuotientGroup.mk (iG g)) j)) ∧
      ∀ j x, f j (QuotientGroup.mk (q.eval x)) = φ.eval x *
        conjugate (χ (QuotientGroup.mk (p'.eval (diagonal (t := t) x))) j))

def polarizationStatement.{a,b} : Prop :=
  polarizationStatementWith.{a,b} (fun _ _ _ result => result)

/-- General affine substitution in a total-degree model. It leaves the quotient
and the entire family of observables fixed. -/
def affineStatement.{a,b} : Prop :=
  ∀ r t C : ℕ, ∃ C' : ℕ,
  ∀ {d k : ℕ} {N : NilpotentLieGroup.{a,b}} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (A : ℝ)
    (L : Filtration N (totalDegreeSet 2 t)) (p : Trajectory L),
    2 ≤ A → ControlledFiltration B A C L →
    ∃ L' : Filtration N (totalDegreeSet r t),
      ControlledFiltration B A C' L' ∧ Q A C ≤ Q A C' ∧
      ∀ (a : AffineInput r), (∀ i j, (rationalHeight (a.slope i j) : ℝ) ≤ Q A C) →
      ∃ p' : Trajectory L', ∀ x, p'.logPolynomial x = p.logPolynomial (a.eval x)

/-- A set of retained slots is identified with one free argument. The
projected filtration works for both unit vectors and all fixed values. -/
def specializationStatement.{a,b} : Prop :=
  ∀ t k C : ℕ, ∃ C' : ℕ,
  ∀ {N : NilpotentLieGroup.{a,b}} {d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (A : ℝ)
    (L : Filtration N (subsetDegree t)) (S : Finset (Fin (t + 1))),
    2 ≤ A → ControlledFiltration B A C L →
    ∃ (D : DegreeSet 1) (L' : Filtration N D),
      D.bound = S.card ∧ ControlledFiltration B A C' L' ∧ Q A C ≤ Q A C' ∧
      ∀ (p : Trajectory L) (c : Fin (t + 1) → ℝ), ∃ p' : Trajectory L',
        ∀ x, p'.logPolynomial x = p.logPolynomial (fun i => if i ∈ S then x 0 else c i)

end

end LocalUniformity.InvPolarizeSpec
