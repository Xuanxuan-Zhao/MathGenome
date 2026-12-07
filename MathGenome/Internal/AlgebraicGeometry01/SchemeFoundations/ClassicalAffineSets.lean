import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalAffineSets

/-! The classical affine interface, with the topology and local-fraction operations
on the shared affine algebraic sets. -/

open Set TopologicalSpace

noncomputable section

namespace SchemeFoundations.ClassicalAffineSets

universe u

/-- The points of affine space of dimension `n`. -/
abbrev Point (k : Type u) (n : ℕ) :=
  Specs.SchemeFoundations.ClassicalAffineSets.Point k n

/-- A subset of affine space given by the common zeros of an ideal. -/
abbrev AlgebraicSet (k : Type u) [Field k] (n : ℕ) :=
  Specs.SchemeFoundations.ClassicalAffineSets.AlgebraicSet k n

/-- The Zariski topology on affine space. -/
@[instance_reducible]
def zariskiTopology (k : Type u) [Field k] (n : ℕ) : TopologicalSpace (Point k n) :=
  Specs.SchemeFoundations.ClassicalAffineSets.zariskiTopology k n

variable {k : Type u} [Field k] {n m l r : ℕ}

theorem isClosed_iff_zeroLocus (S : Set (Point k n)) :
    @IsClosed _ (zariskiTopology k n) S ↔
      ∃ I : Ideal (MvPolynomial (Fin n) k), MvPolynomial.zeroLocus k I = S := by
  let : TopologicalSpace (Point k n) := zariskiTopology k n
  rw [← isOpen_compl_iff]
  change Sᶜᶜ ∈ Set.range (MvPolynomial.zeroLocus k) ↔ _
  rw [compl_compl]
  rfl

namespace AlgebraicSet

abbrev ofIdeal (I : Ideal (MvPolynomial (Fin n) k)) : AlgebraicSet k n :=
  Specs.SchemeFoundations.ClassicalAffineSets.AlgebraicSet.ofIdeal I

abbrev Points (Z : AlgebraicSet k n) :=
  Specs.SchemeFoundations.ClassicalAffineSets.AlgebraicSet.Points Z

/-- The coordinate ring is the quotient by all polynomials vanishing on the set. -/
abbrev CoordinateRing (Z : AlgebraicSet k n) :=
  Specs.SchemeFoundations.ClassicalAffineSets.AlgebraicSet.CoordinateRing Z

variable {Z : AlgebraicSet k n} {W : AlgebraicSet k m} {T : AlgebraicSet k l}

theorem isClosed_iff_relativeZeroLocus (S : Set Z.Points) :
    IsClosed S ↔ ∃ I : Ideal (MvPolynomial (Fin n) k),
      Subtype.val ⁻¹' MvPolynomial.zeroLocus k I = S := by
  let : TopologicalSpace (Point k n) := zariskiTopology k n
  change @IsClosed _ ((zariskiTopology k n).induced Subtype.val) S ↔ _
  rw [isClosed_induced_iff]
  constructor
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨I, rfl⟩ := (isClosed_iff_zeroLocus C).mp hC
    exact ⟨I, rfl⟩
  · rintro ⟨I, rfl⟩
    exact ⟨_, (isClosed_iff_zeroLocus _).mpr ⟨I, rfl⟩, rfl⟩

theorem coordinateRing_subsingleton_iff (Z : AlgebraicSet k n) :
    Subsingleton Z.CoordinateRing ↔ Z.carrier = ∅ := by
  change Subsingleton (_ ⧸ MvPolynomial.vanishingIdeal k Z.carrier) ↔ _
  rw [Ideal.Quotient.subsingleton_iff]
  constructor
  · intro hI
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    have h1 : (1 : MvPolynomial (Fin n) k) ∈ MvPolynomial.vanishingIdeal k Z.carrier :=
      hI.symm ▸ Submodule.mem_top
    exact one_ne_zero (((MvPolynomial.aeval x).map_one).symm.trans (h1 x hx))
  · rintro hZ
    rw [hZ, MvPolynomial.vanishingIdeal_empty]

/-- Evaluation of a coordinate function at a point of the algebraic set. -/
abbrev eval (x : Z.Points) : Z.CoordinateRing →ₐ[k] k :=
  Specs.SchemeFoundations.ClassicalAffineSets.AlgebraicSet.eval x

@[simp] theorem eval_mk (x : Z.Points) (p : MvPolynomial (Fin n) k) :
    eval x (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal k Z.carrier) p) =
      MvPolynomial.aeval x.val p :=
  rfl

theorem eval_ext {a b : Z.CoordinateRing} (h : ∀ x : Z.Points, eval x a = eval x b) :
    a = b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  apply sub_eq_zero.mp
  rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  intro x hx
  rw [map_sub, sub_eq_zero]
  exact h ⟨x, hx⟩

/-- The open set where a coordinate function is nonzero. -/
abbrev distinguishedOpen (a : Z.CoordinateRing) : Opens Z.Points :=
  Specs.SchemeFoundations.ClassicalAffineSets.AlgebraicSet.distinguishedOpen a

abbrev IsRegular (U : Opens Z.Points) (f : U → k) : Prop :=
  Specs.SchemeFoundations.ClassicalAffineSets.AlgebraicSet.IsRegular U f

theorem regular_fraction {U : Opens Z.Points} (a b : Z.CoordinateRing)
    (hb : ∀ x : U, eval x.val b ≠ 0) :
    IsRegular U (fun x => eval x.val a / eval x.val b) := by
  intro x
  exact ⟨U, le_rfl, x.property, a, b, fun y => ⟨hb y, rfl⟩⟩

/-- The algebra of local coordinate fractions, with pointwise operations. -/
abbrev regularFunctions (U : Opens Z.Points) : Subalgebra k (U → k) :=
  Specs.SchemeFoundations.ClassicalAffineSets.AlgebraicSet.regularFunctions U

/-- Restriction along the inclusion of open sets. -/
abbrev restrict {U V : Opens Z.Points} (h : V ≤ U) :
    regularFunctions U →ₐ[k] regularFunctions V :=
  Specs.SchemeFoundations.ClassicalAffineSets.AlgebraicSet.restrict h

@[simp] theorem restrict_refl (U : Opens Z.Points) :
    restrict (le_refl U) = AlgHom.id k (regularFunctions U) := by
  apply AlgHom.ext
  intro f
  apply Subtype.ext
  rfl

theorem restrict_trans {U V P : Opens Z.Points} (hPV : P ≤ V) (hVU : V ≤ U) :
    (restrict hPV).comp (restrict hVU) = restrict (hPV.trans hVU) := by
  apply AlgHom.ext
  intro f
  apply Subtype.ext
  rfl

abbrev IsRegularMap (f : Z.Points → W.Points) : Prop :=
  Specs.SchemeFoundations.ClassicalAffineSets.AlgebraicSet.IsRegularMap f

abbrev RegularMap (Z : AlgebraicSet k n) (W : AlgebraicSet k m) :=
  Specs.SchemeFoundations.ClassicalAffineSets.AlgebraicSet.RegularMap Z W

namespace RegularMap

abbrev toContinuousMap (f : RegularMap Z W) : C(Z.Points, W.Points) :=
  Specs.SchemeFoundations.ClassicalAffineSets.AlgebraicSet.RegularMap.toContinuousMap f

abbrev id (Z : AlgebraicSet k n) : RegularMap Z Z :=
  Specs.SchemeFoundations.ClassicalAffineSets.AlgebraicSet.RegularMap.id Z

abbrev comp (g : RegularMap W T) (f : RegularMap Z W) : RegularMap Z T :=
  Specs.SchemeFoundations.ClassicalAffineSets.AlgebraicSet.RegularMap.comp g f

abbrev pullback (f : RegularMap Z W) (U : Opens W.Points) :
    regularFunctions U →ₐ[k] regularFunctions (Opens.comap (toContinuousMap f) U) :=
  Specs.SchemeFoundations.ClassicalAffineSets.AlgebraicSet.RegularMap.pullback f U

@[simp] theorem id_comp (f : RegularMap Z W) : comp (id W) f = f := by
  apply Subtype.ext
  rfl

@[simp] theorem comp_id (f : RegularMap Z W) : comp f (id Z) = f := by
  apply Subtype.ext
  rfl

theorem comp_assoc {S : AlgebraicSet k r}
    (h : RegularMap T S) (g : RegularMap W T) (f : RegularMap Z W) :
    comp (comp h g) f = comp h (comp g f) := by
  apply Subtype.ext
  rfl

end RegularMap
end AlgebraicSet
end SchemeFoundations.ClassicalAffineSets
