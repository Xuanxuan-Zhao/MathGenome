import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPolarize
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPolarizeGrids
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.MvPolynomial.Basic

open scoped BigOperators

namespace LocalUniformity.PolarSpec

open InvPolySpec InvMultidegreeDataSpec InvSizeSpec GradedSpec InvPolarizeSpec

noncomputable section

universe u v

/-- A real affine form with rational linear part. The offset has no size restriction. -/
structure AffineForm (r : ℕ) where
  slope : Fin r → ℚ
  offset : ℝ

def AffineForm.eval {r : ℕ} (L : AffineForm r) (x : Fin r → ℝ) : ℝ :=
  L.offset + ∑ i, (L.slope i : ℝ) * x i

inductive Kind
  | scalar
  | polarized
  | rescaled
  deriving DecidableEq

def Kind.arity (t : ℕ) : Kind → ℕ
  | .scalar => 2
  | .polarized | .rescaled => t + 1

def Kind.multiplier (t : ℕ) : Kind → ℚ
  | .scalar | .polarized => (t : ℚ) + 1
  | .rescaled => 1

structure Factor (t r : ℕ) where
  kind : Kind
  conj : Bool
  form : Fin (kind.arity t) → AffineForm r

def withConj (b : Bool) (z : ℂ) : ℂ :=
  if b then conjugate z else z

def Factor.conjugated {t r : ℕ} (f : Factor t r) : Factor t r :=
  { f with conj := !f.conj }

def Factor.sign {t r : ℕ} (f : Factor t r) : ℚ :=
  if f.conj then -1 else 1

def Factor.slopes {t r : ℕ} (f : Factor t r) : Fin (t + 1) → Fin r → ℚ :=
  match f with
  | ⟨.scalar, _, L⟩ => Fin.cons (L (0 : Fin 2)).slope (fun _ => (L (1 : Fin 2)).slope)
  | ⟨.polarized, _, L⟩ | ⟨.rescaled, _, L⟩ => fun i => (L i).slope

def Factor.Bounded {t r : ℕ} (A : ℝ) (c : ℕ) (f : Factor t r) : Prop :=
  ∀ i j, (rationalHeight ((f.form i).slope j) : ℝ) ≤ Q A c

/-- Permute the last slots and keep the first slot distinguished. -/
def permuteTail {t : ℕ} {X : Type*} (σ : Equiv.Perm (Fin t))
    (x : Fin (t + 1) → X) : Fin (t + 1) → X :=
  Fin.cons (x 0) (fun i => x (σ i).succ)

/-- In the coordinate basis of the rational dual, symmetrizing the last
`t` tensor factors realizes the symmetric-power tensor in full tensor
coordinates. The common normalization by `t!` is omitted. -/
def symmetrizedTensor {t r : ℕ} (ℓ : Fin (t + 1) → Fin r → ℚ) :
    (Fin (t + 1) → Fin r) → ℚ :=
  fun k => ∑ σ : Equiv.Perm (Fin t), ∏ i, permuteTail σ ℓ i (k i)

def Factor.tensor {t r : ℕ} (f : Factor t r) : (Fin (t + 1) → Fin r) → ℚ :=
  (f.sign * f.kind.multiplier t) • symmetrizedTensor f.slopes

def productTensor {t r n : ℕ} (F : Fin n → Factor t r) :
    (Fin (t + 1) → Fin r) → ℚ :=
  ∑ i, (F i).tensor

/-- Multilinear pairings invariant under all permutations of the tail slots
annihilate tensor relations. The scalars include the signs and frequency
multipliers of the individual factors. -/
def symmetricPairingStatement : Prop :=
  ∀ t r n : ℕ, ∀ (ℓ : Fin n → Fin (t + 1) → Fin r → ℚ) (a : Fin n → ℚ)
    (P : MultilinearMap ℚ (fun _ : Fin (t + 1) => Fin r → ℚ) ℝ),
    (∀ σ x, P (permuteTail σ x) = P x) →
    (∑ j, a j • symmetrizedTensor (ℓ j)) = 0 →
    ∑ j, a j • P (ℓ j) = 0

/-- A common nilmanifold and trajectory for an entire family of tests. -/
def CommonDegree {I : Type*} {r : ℕ} (t : ℕ) (A : ℝ) (C : ℕ)
    (f : I → (Fin r → ℝ) → ℂ) : Prop :=
  ∃ (P : NilpotentLieGroup.{0,0}) (k d : ℕ) (Y : FilteredNilmanifold P k)
    (B : AdaptedIntegralBasis Y d) (L : Filtration P (totalDegreeSet r t))
    (p : Trajectory L) (F : I → Y.Quotient → ℂ),
    ControlledFiltration B A C L ∧
    (∀ j, ControlledObservable B A C (F j)) ∧
    ∀ j x, f j x = F j (QuotientGroup.mk (p.eval x))

/-- A common representation with the ambient ordinary degree fixed in advance. -/
def CommonDegreeIn {I : Type*} {r : ℕ} (t k : ℕ) (A : ℝ) (C : ℕ)
    (f : I → (Fin r → ℝ) → ℂ) : Prop :=
  ∃ (P : NilpotentLieGroup.{0,0}) (d : ℕ) (Y : FilteredNilmanifold P k)
    (B : AdaptedIntegralBasis Y d) (L : Filtration P (totalDegreeSet r t))
    (p : Trajectory L) (F : I → Y.Quotient → ℂ),
    ControlledFiltration B A C L ∧
    (∀ j, ControlledObservable B A C (F j)) ∧
    ∀ j x, f j x = F j (QuotientGroup.mk (p.eval x))

/-- The two vectors along the tagged trajectory supplied by polarization. -/
structure PolarizedTests {N : NilpotentLieGroup.{u,v}} {t k : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    (φ : ScalarTest L M) (η : L.layer (inputTop t) →ₗ[ℝ] ℝ)
    (A : ℝ) (C : ℕ) where
  left : N.G
  right : N.G
  normalized : Trajectory L
  right_mem : right ∈ M.lattice
  normalized_at_zero : normalized.logPolynomial 0 = 0
  normalize : ∀ x, normalized.eval x = left⁻¹ * φ.trajectory.eval x * right⁻¹
  bases : ComponentBases (slotFiltration L)
  q : ℕ
  grid : GridModel bases q (squareFree t : Set _)
  filtration : Filtration grid.group (subsetDegree t)
  layers : ∀ α, filtration.layer α = grid.filtration.layer α
  trajectory : Trajectory filtration
  tagged_log : ∀ x, (grid.coordinates.symm (trajectory.logPolynomial x)).val =
    polarizedLog normalized x
  m : ℕ
  m₀ : ℕ
  χ : grid.space.Quotient → EuclideanSpace ℂ (Fin m)
  χ₀ : grid.space.Quotient → EuclideanSpace ℂ (Fin m₀)
  top : Submodule ℝ grid.group.Algebra
  η₁ : top →ₗ[ℝ] ℝ
  η₀ : top →ₗ[ℝ] ℝ
  top_eq : ∀ z, z ∈ top ↔ z ∈ grid.space.lieLayer (t + 1)
  frequency_values : ∀ z : top, ∀ w : L.layer (inputTop t),
    (w : N.Algebra) = ((grid.coordinates.symm z.val).val (fullTag t) : N.Algebra) →
    η₁ z = η w / (t.factorial : ℝ) ∧ η₀ z = η w / ((t + 1 : ℕ) * t.factorial : ℝ)
  controlled_filtration : ControlledFiltration grid.basis A C filtration
  controlled_χ : ControlledVectorObservable grid.basis A C χ
  controlled_χ₀ : ControlledVectorObservable grid.basis A C χ₀
  unit_χ : IsUnitVectorObservable χ
  unit_χ₀ : IsUnitVectorObservable χ₀
  freq_χ : HasVectorVerticalFrequency η₁ χ
  freq_χ₀ : HasVectorVerticalFrequency η₀ χ₀
  diagonal_error : CommonDegree t A C
    (fun j x => φ.eval x *
      conjugate (χ (QuotientGroup.mk (trajectory.eval (diagonal (t := t) x))) j))

variable {N : NilpotentLieGroup.{u,v}} {t k r n : ℕ}
  {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
  {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}

def PolarizedTests.coordCount (P : PolarizedTests φ η A C) : Kind → ℕ
  | .scalar => 1
  | .polarized => P.m
  | .rescaled => P.m₀

def PolarizedTests.eval (P : PolarizedTests φ η A C) (f : Factor t r) :
    Fin (P.coordCount f.kind) → (Fin r → ℝ) → ℂ :=
  match f with
  | ⟨.scalar, b, F⟩ => fun _ x =>
      withConj b (φ.eval (fun i => (F i).eval x))
  | ⟨.polarized, b, F⟩ => fun j x =>
      withConj b (P.χ (QuotientGroup.mk (P.trajectory.eval (fun i => (F i).eval x))) j)
  | ⟨.rescaled, b, F⟩ => fun j x =>
      withConj b (P.χ₀ (QuotientGroup.mk (P.trajectory.eval (fun i => (F i).eval x))) j)

/-- For fixed factor shapes the quotient is common to every choice of coordinates. -/
def Cancellation (P : PolarizedTests φ η A C) (r n slopeBound outputBound : ℕ) : Prop :=
  ∀ F : Fin n → Factor t r, (∀ i, (F i).Bounded A slopeBound) → productTensor F = 0 →
    CommonDegree t A outputBound
      (fun (j : ∀ i, Fin (P.coordCount (F i).kind)) x => ∏ i, P.eval (F i) (j i) x)

/-- The common quotient can be kept at a fixed ambient ordinary degree. -/
def CancellationIn (P : PolarizedTests φ η A C) (k r n slopeBound outputBound : ℕ) : Prop :=
  ∀ F : Fin n → Factor t r, (∀ i, (F i).Bounded A slopeBound) → productTensor F = 0 →
    CommonDegreeIn t k A outputBound
      (fun (j : ∀ i, Fin (P.coordCount (F i).kind)) x => ∏ i, P.eval (F i) (j i) x)

/-- Expansion by the unit vector consisting of all coordinate products. -/
def Expansion (P : PolarizedTests φ η A C) (r n slopeBound outputBound : ℕ) : Prop :=
  ∀ (f : Factor t r) (F : Fin n → Factor t r),
    f.Bounded A slopeBound → (∀ i, (F i).Bounded A slopeBound) →
    (∀ i, (F i).kind ≠ .scalar) → f.tensor = productTensor F →
    (Fintype.card (∀ i, Fin (P.coordCount (F i).kind)) : ℝ) ≤ Q A outputBound ∧
    ∃ D : (Fin (P.coordCount f.kind) × (∀ i, Fin (P.coordCount (F i).kind))) →
          (Fin r → ℝ) → ℂ,
      CommonDegree t A outputBound D ∧
      ∀ j x, P.eval f j x =
        ∑ a : (∀ i, Fin (P.coordCount (F i).kind)), (∏ i, P.eval (F i) (a i) x) * D (j, a) x

open LieAlgebrasAndRepresentations.NilpotentBCH

/-- Pointwise Lie algebra of the product of tagged copies. -/
instance pointwiseRealLieBracket (N : NilpotentLieGroup.{0,0}) (n : ℕ) :
    InvBCHSpec.RealLieBracket (Fin n → N.Algebra) where
  bracket x y j := ⁅x j,y j⁆
  add_lie x y z := funext fun j => add_lie (x j) (y j) (z j)
  lie_add x y z := funext fun j => lie_add (x j) (y j) (z j)
  lie_self x := funext fun j => lie_self (x j)
  leibniz_lie x y z := funext fun j => leibniz_lie (x j) (y j) (z j)
  lie_smul a x y := funext fun j => lie_smul a (x j) (y j)

def wordWeight (weight : ι → ℕ) : Word ι → ℕ
  | .letter a => weight a
  | .bracket v w => wordWeight weight v + wordWeight weight w

def weightedSpan {ι E : Type*} [LieRing E] [LieAlgebra ℝ E] (g : ι → E) (weight : ι → ℕ) (d : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ {z | ∃ w : Word ι, d ≤ wordWeight weight w ∧ w.eval (k := ℝ) g = z}

set_option maxHeartbeats 1000000 in
def gridOrdinaryLayer {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {L : Filtration N (inputDegree t)} {b : ComponentBases (slotFiltration L)} {q : ℕ}
    (G : GridModel b q (squareFree t : Set _)) (i : ℕ) : Submodule ℝ G.group.Algebra :=
  (ordinaryTail (slotFiltration L) i).comap
    ((supported (slotFiltration L) (squareFree t : Set _)).subtype.comp G.coordinates.symm.toLinearMap)

def slotSlopeCoeff {t r : ℕ} (ℓ : Fin (t + 1) → Fin r → ℚ)
    (β : Fin r → ℕ) (s : Finset (Fin (t + 1))) : ℚ :=
  (∏ i ∈ s, ∑ v, MvPolynomial.C (ℓ i v) * MvPolynomial.X v).coeff
    (Finsupp.equivFunOnFinite.symm β)

def factorFrequency {N : NilpotentLieGroup.{u,v}} {t k : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) : Kind → (P.top →ₗ[ℝ] ℝ)
  | .scalar | .polarized => P.η₁
  | .rescaled => P.η₀

def productFrequency {N : NilpotentLieGroup.{u,v}} {t k r n : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} {A : ℝ} {C : ℕ}
    (P : PolarizedTests φ η A C) (F : Fin n → Factor t r) :
    Submodule.pi Set.univ (fun _ : Fin n => P.top) →ₗ[ℝ] ℝ where
  toFun x := ∑ j, (F j).sign • factorFrequency P (F j).kind
    ⟨x.val j, x.property j (Set.mem_univ _)⟩
  map_add' x y := by
    change ∑ j, (F j).sign • factorFrequency P (F j).kind
        (⟨x.val j, x.property j (Set.mem_univ _)⟩ + ⟨y.val j, y.property j (Set.mem_univ _)⟩) = _
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    change ∑ j, (F j).sign • factorFrequency P (F j).kind
        (a • ⟨x.val j, x.property j (Set.mem_univ _)⟩) = _
    simp only [map_smul, smul_comm ((F _).sign), RingHom.id_apply, Finset.smul_sum]

def factorOffsets {t r : ℕ} : Factor t r → Fin (t + 1) → ℝ
  | ⟨.scalar, _, f⟩ => Fin.cons (f (0 : Fin 2)).offset (fun _ => (f (1 : Fin 2)).offset)
  | ⟨.polarized, _, f⟩ | ⟨.rescaled, _, f⟩ => fun i => (f i).offset


scoped instance finiteSupportedTags {p : ℕ} {D : DegreeSet p} (S : Set (Fin p → ℕ)) :
    Fintype {a : Tag D // index a ∈ S} := Fintype.ofFinite _

/-- Lie coordinates in the product of the packed component bases.
Each component grid is expressed directly in these coordinates. -/
def productCoordinates (P : PolarizedTests φ η A C) (n : ℕ) :
    (Fin n → P.grid.group.Algebra) ≃ₗ[ℝ]
      (Fin (n * Fintype.card (InvPolarizeGridsSpec.GridIndex P.bases (squareFree t : Set _))) → ℝ) :=
  let J := InvPolarizeGridsSpec.GridIndex P.bases (squareFree t : Set _)
  let e := (Equiv.sigmaEquivProd (Fin n) J).trans
    (((Equiv.refl (Fin n)).prodCongr (Fintype.equivFin J)).trans finProdFinEquiv)
  (LinearEquiv.piCongrRight fun _ => (InvPolarizeGridsSpec.gridBasis P.grid).equivFun).trans
    ((LinearEquiv.piCurry ℝ (fun (_ : Fin n) (_ : J) => ℝ)).symm.trans
      (LinearEquiv.funCongrLeft ℝ ℝ e.symm))

/-- The forms used in the tagged lift, with diagonal substitution for scalar factors. -/
def Factor.taggedInput (f : Factor t r) (x : Fin r → ℝ) : Fin (t + 1) → ℝ :=
  fun i => factorOffsets f i + ∑ v, (f.slopes i v : ℝ) * x v

set_option maxHeartbeats 1000000 in
open Classical in
/-- Synchronized generators and the resulting weighted layers. The weight-zero
errors retain the affine constant term on the ambient product. -/
def taggedLayersStatement.{a,b} : Prop :=
  ∀ t r n C c : ℕ, ∃ E : ℕ,
  ∀ {N : NilpotentLieGroup.{a,b}} {k d : ℕ}
    {L : Filtration N (inputDegree t)} {M : FilteredNilmanifold N k}
    {φ : ScalarTest L M} {η : L.layer (inputTop t) →ₗ[ℝ] ℝ} (A : ℝ)
    (P : PolarizedTests φ η A C) (B : AdaptedIntegralBasis M d)
    (b : ComponentBases L) (F : Fin n → Factor t r),
    1 ≤ t → 2 ≤ A → ControlledCount A C d → IsControlledBasis b B A C → IsControlledBasis P.bases B A C →
    (∀ j, (F j).Bounded A c) → productTensor F = 0 →
    let I := Σ a : Tag (inputDegree t), MultiIndex r (t + 1) × Fin (b.dim a)
    let ambient i := Submodule.pi Set.univ (fun _ : Fin n => gridOrdinaryLayer P.grid i)
    ∃ (m : ℕ → ℕ) (g : I → Fin n → P.grid.group.Algebra)
      (e : ∀ d, Module.Basis (Fin (m d)) ℝ (ambient (d + 1)))
      (W : ℕ → Submodule ℝ (Fin n → P.grid.group.Algebra))
      (coeff : MultiIndex r (t + 1) → Fin n → P.grid.group.Algebra),
      (∀ (a : I) j (z : Tag (slotDegree t)),
        ((P.grid.coordinates.symm (g a j)).val z : N.Algebra) =
          if index z ∈ squareFree t ∧ weight (index z) = index a.1 then
            (slotSlopeCoeff (F j).slopes a.2.1.val
              (Finset.univ.filter fun i => index z i = 1) : ℝ) •
              (b.basis a.1 a.2.2 : N.Algebra) else 0) ∧
      (∀ d, W d = weightedSpan
        (Sum.elim g (fun a : Σ d, Fin (m d) => (e a.1 a.2 : Fin n → P.grid.group.Algebra)))
        (Sum.elim (fun a => totalDegree (index a.1)) Sigma.fst) d) ∧
      W 0 = ⊤ ∧ Antitone W ∧ W (t + 2) = ⊥ ∧
      (∀ i j x y, x ∈ W i → y ∈ W j → ⁅x,y⁆ ∈ W (i + j)) ∧
      (∀ d, ControlledSubspace A E ((W d).map (productCoordinates P n).toLinearMap)) ∧
      (∀ β, coeff β ∈ W (totalDegree β.val)) ∧
      (∀ j x, (∑ β, monomial β.val x • coeff β j) =
        P.trajectory.logPolynomial ((F j).taggedInput x)) ∧
      (∀ x ∈ W (t + 1), ∀ y : Fin n → P.grid.group.Algebra, ⁅x,y⁆ = 0) ∧
      ∃ h : W (t + 1) ≤ Submodule.pi Set.univ (fun _ : Fin n => P.top),
        ∀ x : W (t + 1), productFrequency P F ⟨x.val, h x.property⟩ = 0

end

end LocalUniformity.PolarSpec
