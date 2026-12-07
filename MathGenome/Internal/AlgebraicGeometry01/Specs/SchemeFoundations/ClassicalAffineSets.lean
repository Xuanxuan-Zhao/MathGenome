import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.Sets.Opens

/-! Classical affine algebraic sets and their local coordinate fractions. -/

open Set TopologicalSpace
noncomputable section

namespace Specs.SchemeFoundations.ClassicalAffineSets

universe u
variable {k : Type u} [Field k] {n m l : ℕ}

/-- The points of affine (n)-space over (k). -/
abbrev Point (k : Type u) (n : ℕ) := Fin n → k

private theorem zeroLocus_mul (I J : Ideal (MvPolynomial (Fin n) k)) :
    MvPolynomial.zeroLocus k (I * J) =
      MvPolynomial.zeroLocus k I ∪ MvPolynomial.zeroLocus k J := by
  classical
  ext x
  constructor
  · intro hx
    by_cases hi : x ∈ MvPolynomial.zeroLocus k I
    · exact Or.inl hi
    · right
      simp only [MvPolynomial.mem_zeroLocus_iff, not_forall] at hi
      obtain ⟨p, hp, hpx⟩ := hi
      intro q hq
      have h := hx (p * q) (Ideal.mul_mem_mul hp hq)
      rw [map_mul] at h
      exact (mul_eq_zero.mp h).resolve_left hpx
  · rintro (hi | hj)
    · exact MvPolynomial.zeroLocus_anti_mono Ideal.mul_le_left hi
    · exact MvPolynomial.zeroLocus_anti_mono Ideal.mul_le_right hj

/-- The affine Zariski topology, with exactly the polynomial zero loci as closed sets. -/
@[instance_reducible]
def zariskiTopology (k : Type u) [Field k] (n : ℕ) : TopologicalSpace (Point k n) :=
  TopologicalSpace.ofClosed (Set.range (MvPolynomial.zeroLocus k))
    ⟨⊤, MvPolynomial.zeroLocus_top⟩
    (by
      intro C hC
      refine ⟨MvPolynomial.vanishingIdeal k (⋂₀ C), ?_⟩
      apply le_antisymm _ (MvPolynomial.zeroLocus_vanishingIdeal_le _)
      intro x hx
      refine Set.mem_sInter.mpr fun s hs => ?_
      obtain ⟨I, rfl⟩ := hC hs
      exact MvPolynomial.zeroLocus_anti_mono
        (MvPolynomial.le_zeroLocus_iff_le_vanishingIdeal.mp (Set.sInter_subset_of_mem hs)) hx)
    (by
      rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩
      exact ⟨I * J, zeroLocus_mul I J⟩)

/-- An affine algebraic set in a fixed finite-dimensional affine space. -/
structure AlgebraicSet (k : Type u) [Field k] (n : ℕ) where
  carrier : Set (Point k n)
  isZeroLocus : ∃ I : Ideal (MvPolynomial (Fin n) k), MvPolynomial.zeroLocus k I = carrier

namespace AlgebraicSet

/-- The algebraic set defined by the common zeros of an ideal. -/
def ofIdeal (I : Ideal (MvPolynomial (Fin n) k)) : AlgebraicSet k n :=
  ⟨MvPolynomial.zeroLocus k I, I, rfl⟩

abbrev Points (Z : AlgebraicSet k n) := ↥Z.carrier

instance (Z : AlgebraicSet k n) : TopologicalSpace Z.Points :=
  (zariskiTopology k n).induced Subtype.val

/-- The coordinate ring uses the whole vanishing ideal of the set. -/
abbrev CoordinateRing (Z : AlgebraicSet k n) :=
  MvPolynomial (Fin n) k ⧸ MvPolynomial.vanishingIdeal k Z.carrier

/-- Evaluation of coordinate functions at a point. -/
def eval {Z : AlgebraicSet k n} (x : Z.Points) : Z.CoordinateRing →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval x.val) fun _ hp => hp x.val x.property

/-- The nonvanishing locus of a coordinate function. -/
def distinguishedOpen {Z : AlgebraicSet k n} (a : Z.CoordinateRing) : Opens Z.Points where
  carrier := {x | eval x a ≠ 0}
  is_open' := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    apply isClosed_compl_iff.mp
    let I := Ideal.span ({p} : Set (MvPolynomial (Fin n) k))
    change @IsClosed _ ((zariskiTopology k n).induced Subtype.val) _
    let : TopologicalSpace (Point k n) := zariskiTopology k n
    refine isClosed_induced_iff.mpr ⟨MvPolynomial.zeroLocus k I, ?_, ?_⟩
    · apply isOpen_compl_iff.mp
      change _ᶜᶜ ∈ Set.range (MvPolynomial.zeroLocus k)
      rw [compl_compl]
      exact ⟨I, rfl⟩
    · ext x
      rw [Set.mem_preimage, MvPolynomial.zeroLocus_span]
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq, Set.mem_compl_iff,
        not_not]
      rfl

/-- A function is regular if on an open neighborhood of each point it is a coordinate
fraction with nowhere vanishing denominator. -/
def IsRegular {Z : AlgebraicSet k n} (U : Opens Z.Points) (f : U → k) : Prop :=
  ∀ x : U, ∃ (V : Opens Z.Points) (hVU : V ≤ U), x.val ∈ V ∧
    ∃ a b : Z.CoordinateRing, ∀ y : V,
      eval y.val b ≠ 0 ∧ f ⟨y.val, hVU y.property⟩ = eval y.val a / eval y.val b

private theorem regular_const {Z : AlgebraicSet k n} (U : Opens Z.Points) (c : k) :
    IsRegular U (fun _ => c) := by
  intro x
  refine ⟨U, le_rfl, x.property, algebraMap k Z.CoordinateRing c, 1, fun y => ?_⟩
  simp

private theorem regular_add {Z : AlgebraicSet k n} {U : Opens Z.Points} {f g : U → k}
    (hf : IsRegular U f) (hg : IsRegular U g) : IsRegular U (f + g) := by
  intro x
  obtain ⟨V, hVU, hxV, a, b, hV⟩ := hf x
  obtain ⟨W, hWU, hxW, c, d, hW⟩ := hg x
  refine ⟨V ⊓ W, inf_le_left.trans hVU, ⟨hxV, hxW⟩, a * d + c * b, b * d, fun y => ?_⟩
  obtain ⟨hb, hfb⟩ := hV ⟨y.val, y.property.1⟩
  obtain ⟨hd, hgd⟩ := hW ⟨y.val, y.property.2⟩
  simp only [Pi.add_apply, map_mul, map_add, hfb, hgd]
  refine ⟨mul_ne_zero hb hd, ?_⟩
  simpa only [mul_comm (eval y.val b) (eval y.val c)] using
    div_add_div (eval y.val a) (eval y.val c) hb hd

private theorem regular_mul {Z : AlgebraicSet k n} {U : Opens Z.Points} {f g : U → k}
    (hf : IsRegular U f) (hg : IsRegular U g) : IsRegular U (f * g) := by
  intro x
  obtain ⟨V, hVU, hxV, a, b, hV⟩ := hf x
  obtain ⟨W, hWU, hxW, c, d, hW⟩ := hg x
  refine ⟨V ⊓ W, inf_le_left.trans hVU, ⟨hxV, hxW⟩, a * c, b * d, fun y => ?_⟩
  obtain ⟨hb, hfb⟩ := hV ⟨y.val, y.property.1⟩
  obtain ⟨hd, hgd⟩ := hW ⟨y.val, y.property.2⟩
  simp only [Pi.mul_apply, map_mul, hfb, hgd]
  exact ⟨mul_ne_zero hb hd, div_mul_div_comm _ _ _ _⟩

/-- Regular functions, as a subalgebra of all functions with pointwise operations. -/
def regularFunctions {Z : AlgebraicSet k n} (U : Opens Z.Points) :
    Subalgebra k (U → k) where
  carrier := {f | IsRegular U f}
  zero_mem' := regular_const U 0
  one_mem' := regular_const U 1
  add_mem' := regular_add
  mul_mem' := regular_mul
  algebraMap_mem' := regular_const U

private theorem regular_restrict {Z : AlgebraicSet k n} {U V : Opens Z.Points}
    (h : V ≤ U) {f : U → k} (hf : IsRegular U f) :
    IsRegular V (fun x => f ⟨x.val, h x.property⟩) := by
  intro x
  obtain ⟨W, _, hxW, a, b, hW⟩ := hf ⟨x.val, h x.property⟩
  exact ⟨V ⊓ W, inf_le_left, ⟨x.property, hxW⟩, a, b,
    fun y => hW ⟨y.val, y.property.2⟩⟩

/-- Restriction is precomposition with the inclusion of opens. -/
def restrict {Z : AlgebraicSet k n} {U V : Opens Z.Points} (h : V ≤ U) :
    regularFunctions U →ₐ[k] regularFunctions V where
  toFun f := ⟨fun x => f.val ⟨x.val, h x.property⟩, regular_restrict h f.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- A regular map is continuous and pulls regular functions on each open back to
regular functions on its inverse image. -/
def IsRegularMap {Z : AlgebraicSet k n} {W : AlgebraicSet k m} (f : Z.Points → W.Points) :
    Prop :=
  ∃ hf : Continuous f, ∀ (U : Opens W.Points) (g : U → k), IsRegular U g →
    IsRegular (Opens.comap (⟨f, hf⟩ : C(Z.Points, W.Points)) U)
      (fun x => g ⟨f x.val, x.property⟩)

abbrev RegularMap (Z : AlgebraicSet k n) (W : AlgebraicSet k m) :=
  {f : Z.Points → W.Points // IsRegularMap f}

namespace RegularMap

instance {Z : AlgebraicSet k n} {W : AlgebraicSet k m} :
    CoeFun (RegularMap Z W) (fun _ => Z.Points → W.Points) := ⟨Subtype.val⟩

def toContinuousMap {Z : AlgebraicSet k n} {W : AlgebraicSet k m}
    (f : RegularMap Z W) : C(Z.Points, W.Points) :=
  ⟨f.val, f.property.elim fun hf _ => hf⟩

def id (Z : AlgebraicSet k n) : RegularMap Z Z :=
  ⟨fun x => x, continuous_id, fun _ _ hg => hg⟩

def comp {Z : AlgebraicSet k n} {W : AlgebraicSet k m} {T : AlgebraicSet k l}
    (g : RegularMap W T) (f : RegularMap Z W) : RegularMap Z T := by
  refine ⟨g ∘ f, ?_⟩
  obtain ⟨hf, hfreg⟩ := f.property
  obtain ⟨hg, hgreg⟩ := g.property
  refine ⟨hg.comp hf, fun U a ha => ?_⟩
  exact hfreg _ _ (hgreg U a ha)

/-- Pointwise pullback on the regular functions of an open. -/
def pullback {Z : AlgebraicSet k n} {W : AlgebraicSet k m}
    (f : RegularMap Z W) (U : Opens W.Points) :
    regularFunctions U →ₐ[k] regularFunctions (Opens.comap f.toContinuousMap U) where
  toFun g := ⟨fun x => g.val ⟨f x.val, x.property⟩, by
    obtain ⟨_, hf⟩ := f.property
    exact hf U g.val g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end RegularMap
end AlgebraicSet
end Specs.SchemeFoundations.ClassicalAffineSets

namespace Specs.SchemeFoundations.ClassicalAffineSets

universe u

/- The common data above are available to downstream specifications. The types below
   specify the public declarations and their required behavior. -/

def PointType := Type u → ℕ → Type u

def AlgebraicSetType := (k : Type u) → [Field k] → ℕ → Type u

abbrev AlgebraicSetValue : AlgebraicSetType.{u} := @AlgebraicSet

def ZariskiTopologyType :=
  (k : Type u) → [Field k] → (n : ℕ) → TopologicalSpace (Point k n)

def OfIdealType :=
  ∀ {k : Type u} [Field k] {n : ℕ},
    Ideal (MvPolynomial (Fin n) k) → AlgebraicSet k n

def PointsType := ∀ {k : Type u} [Field k] {n : ℕ}, AlgebraicSet k n → Type u

def CoordinateRingType := ∀ {k : Type u} [Field k] {n : ℕ}, AlgebraicSet k n → Type u

def EvalType :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n},
    Z.Points → Z.CoordinateRing →ₐ[k] k

def DistinguishedOpenType :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n},
    Z.CoordinateRing → Opens Z.Points

def IsRegularType :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n},
    (U : Opens Z.Points) → (U → k) → Prop

def RegularFunctionsType :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n},
    (U : Opens Z.Points) → Subalgebra k (U → k)

def RestrictType :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n} {U V : Opens Z.Points},
    V ≤ U → AlgebraicSet.regularFunctions U →ₐ[k] AlgebraicSet.regularFunctions V

def IsRegularMapType :=
  ∀ {k : Type u} [Field k] {n m : ℕ} {Z : AlgebraicSet k n} {W : AlgebraicSet k m},
    (Z.Points → W.Points) → Prop

def RegularMapType :=
  ∀ {k : Type u} [Field k] {n m : ℕ}, AlgebraicSet k n → AlgebraicSet k m → Type u

open AlgebraicSet in
def ToContinuousMapType :=
  ∀ {k : Type u} [Field k] {n m : ℕ} {Z : AlgebraicSet k n} {W : AlgebraicSet k m},
    RegularMap Z W → C(Z.Points, W.Points)

open AlgebraicSet in
def IdType :=
  ∀ {k : Type u} [Field k] {n : ℕ} (Z : AlgebraicSet k n), RegularMap Z Z

open AlgebraicSet in
def CompType :=
  ∀ {k : Type u} [Field k] {n m l : ℕ}
    {Z : AlgebraicSet k n} {W : AlgebraicSet k m} {T : AlgebraicSet k l},
    RegularMap W T → RegularMap Z W → RegularMap Z T

open AlgebraicSet in
def PullbackType :=
  ∀ {k : Type u} [Field k] {n m : ℕ} {Z : AlgebraicSet k n} {W : AlgebraicSet k m}
    (f : RegularMap Z W) (U : Opens W.Points),
    regularFunctions U →ₐ[k] regularFunctions (Opens.comap f.toContinuousMap U)

def IsClosedIffZeroLocus : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} (S : Set (Point k n)),
    @IsClosed _ (zariskiTopology k n) S ↔
      ∃ I : Ideal (MvPolynomial (Fin n) k), MvPolynomial.zeroLocus k I = S

def IsClosedIffRelativeZeroLocus : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n} (S : Set Z.Points),
    IsClosed S ↔ ∃ I : Ideal (MvPolynomial (Fin n) k),
      Subtype.val ⁻¹' MvPolynomial.zeroLocus k I = S

def CoordinateRingSubsingletonIff : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} (Z : AlgebraicSet k n),
    Subsingleton Z.CoordinateRing ↔ Z.carrier = ∅

def EvalMk : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n} (x : Z.Points)
    (p : MvPolynomial (Fin n) k),
    AlgebraicSet.eval x (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal k Z.carrier) p) =
      MvPolynomial.aeval x.val p

def EvalExt : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n} {a b : Z.CoordinateRing},
    (∀ x : Z.Points, AlgebraicSet.eval x a = AlgebraicSet.eval x b) → a = b

def RegularFraction : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n} {U : Opens Z.Points}
    (a b : Z.CoordinateRing),
    (∀ x : U, AlgebraicSet.eval x.val b ≠ 0) →
    AlgebraicSet.IsRegular U (fun x => AlgebraicSet.eval x.val a / AlgebraicSet.eval x.val b)

def RestrictRefl : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n} (U : Opens Z.Points),
    AlgebraicSet.restrict (le_refl U) = AlgHom.id k (AlgebraicSet.regularFunctions U)

def RestrictTrans : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n} {U V W : Opens Z.Points}
    (hWV : W ≤ V) (hVU : V ≤ U),
    (AlgebraicSet.restrict hWV).comp (AlgebraicSet.restrict hVU) =
      AlgebraicSet.restrict (hWV.trans hVU)

open AlgebraicSet in
def IdComp : Prop :=
  ∀ {k : Type u} [Field k] {n m : ℕ} {Z : AlgebraicSet k n} {W : AlgebraicSet k m}
    (f : RegularMap Z W), (RegularMap.id W).comp f = f

open AlgebraicSet in
def CompId : Prop :=
  ∀ {k : Type u} [Field k] {n m : ℕ} {Z : AlgebraicSet k n} {W : AlgebraicSet k m}
    (f : RegularMap Z W), f.comp (RegularMap.id Z) = f

open AlgebraicSet in
def CompAssoc : Prop :=
  ∀ {k : Type u} [Field k] {n m l r : ℕ}
    {Z : AlgebraicSet k n} {W : AlgebraicSet k m} {T : AlgebraicSet k l}
    {S : AlgebraicSet k r} (h : RegularMap T S) (g : RegularMap W T) (f : RegularMap Z W),
    (h.comp g).comp f = h.comp (g.comp f)

end Specs.SchemeFoundations.ClassicalAffineSets
