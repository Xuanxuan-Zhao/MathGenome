import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.AnalyticData
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.CategoryTheory.Sites.LeftExact
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05
open private seriesConst from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Manifold
universe u
namespace JointExpansions.AN19.OperatorSpec
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)

/-- Index k denotes order strictly less than k. -/
def below {R : Type u} [Ring R] : ℕ → AddSubgroup (AddMonoid.End R)
  | 0 => ⊥
  | k+1 =>
    { carrier := {P | ∀ a : R, P * AddMonoid.End.mulLeft a - AddMonoid.End.mulLeft a * P ∈ below k}
      zero_mem' := by intro a; simp
      add_mem' := by
        intro P Q h g a
        rw [add_mul, mul_add, add_sub_add_comm]
        exact (below k).add_mem (h a) (g a)
      neg_mem' := by
        intro P h a
        have e := (below (R := R) k).neg_mem (h a)
        simp only [neg_sub] at e
        have d : (-P) * AddMonoid.End.mulLeft a = -(P * AddMonoid.End.mulLeft a) := rfl
        rw [d, mul_neg, neg_sub_neg]
        exact e }

section
variable {R : Type u} [Ring R] {P Q : AddMonoid.End R}

theorem below_product {P Q : AddMonoid.End R} (k l : ℕ) (h : P ∈ below k) (g : Q ∈ below l) :
    P * Q ∈ below (k+l-1) := by
  match k, l with
  | 0, l =>
    have : P = 0 := h
    simp [this]
  | k+1, 0 =>
    have : Q = 0 := g
    simp [this]
  | k+1, l+1 =>
    rw [show k+1+(l+1)-1 = (k+l)+1 by omega, below]
    intro a
    let M := AddMonoid.End.mulLeft a
    have t := below_product k (l+1) (P := P*M-M*P) (h a) g
    have s := below_product (k+1) l (Q := Q*M-M*Q) h (g a)
    rw [show k+(l+1)-1 = k+l by omega] at t
    rw [show k+1+l-1 = k+l by omega] at s
    have e := (below (R := R) (k+l)).add_mem s t
    rw [mul_sub, sub_mul, mul_assoc, mul_assoc, sub_add_sub_cancel] at e
    rw [mul_assoc]
    exact e
termination_by k+l
end

abbrev Germ (x : X) := ↥(AnalyticSpec.holomorphicGerms O x)
abbrev Action (x : X) := AddMonoid.End (Germ O x)

def constant (c : ℂ) : Scalars O.ring ⊤ :=
  ((O.image ⊤ (fun _ => c)).mpr (by
    intro x n e he hx
    exact ⟨fun _ => c, seriesConst _ c, ⊤, trivial, fun _ _ => rfl⟩)).choose

def germScalar (x : X) (c : ℂ) : Germ O x :=
  TopCat.Presheaf.germ O.ring.obj ⊤ x trivial (constant O c)

abbrev Fields (U : Opens X) := (x : U) → Action O x.val

/-- Preservation of sections on every subopen enforces compatibility with restriction.
Linearity is expressed by additivity and commuting with every complex constant. -/
def regular (U : Opens X) : Subring (Fields O U) where
  carrier := {P | (∀ (x : U) (c : ℂ) (a : Germ O x.val),
      P x (germScalar O x.val c * a) = germScalar O x.val c * P x a) ∧
    ∀ {V : Opens X} (i : V ⟶ U) (s : Scalars O.ring V), ∃ t : Scalars O.ring V,
      ∀ x : V, P (i x) (TopCat.Presheaf.germ O.ring.obj V x.val x.property s) =
        TopCat.Presheaf.germ O.ring.obj V x.val x.property t}
  zero_mem' := by
    refine ⟨fun x c a => (mul_zero _).symm, fun i s => ⟨0, fun x => ?_⟩⟩
    exact (map_zero (TopCat.Presheaf.germ O.ring.obj _ x.val x.property).hom).symm
  one_mem' := ⟨fun _ _ _ => rfl, fun _ s => ⟨s, fun _ => rfl⟩⟩
  add_mem' := by
    intro P Q h g
    refine ⟨fun x c a => ?_, fun {V} i s => ?_⟩
    · exact (congrArg₂ (· + ·) (h.1 x c a) (g.1 x c a)).trans (mul_add _ _ _).symm
    · obtain ⟨t,ht⟩ := h.2 i s
      obtain ⟨u,hu⟩ := g.2 i s
      exact ⟨t+u, fun x => (congrArg₂ (· + ·) (ht x) (hu x)).trans
        (map_add (TopCat.Presheaf.germ O.ring.obj V x.val x.property).hom t u).symm⟩
  neg_mem' := by
    intro P h
    refine ⟨fun x c a => (congrArg Neg.neg (h.1 x c a)).trans (mul_neg _ _).symm,
      fun {V} i s => ?_⟩
    obtain ⟨t,ht⟩ := h.2 i s
    exact ⟨-t, fun x => (congrArg Neg.neg (ht x)).trans
      (map_neg (TopCat.Presheaf.germ O.ring.obj V x.val x.property).hom t).symm⟩
  mul_mem' := by
    intro P Q h g
    refine ⟨fun x c a => (congrArg (P x) (g.1 x c a)).trans (h.1 x c _),
      fun {V} i s => ?_⟩
    obtain ⟨t,ht⟩ := g.2 i s
    obtain ⟨u,hu⟩ := h.2 i t
    exact ⟨u, fun x => (congrArg (P (i x)) (ht x)).trans (hu x)⟩

theorem below_mono {R : Type u} [Ring R] : Monotone (below (R := R)) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    intro P h a
    exact ih (h a)

def bounded : TopCat.PrelocalPredicate (Action O) where
  pred {U} P := P ∈ regular O U ∧ ∃ k : ℕ, ∀ x : U, P x ∈ below k
  res i P h := by
    obtain ⟨⟨lin,act⟩, k,hk⟩ := h
    exact ⟨⟨fun x => lin (i x), fun j => act (j ≫ i)⟩, k, fun x => hk (i x)⟩

def operators (U : Opens X) : Subring (Fields O U) where
  carrier := {P | (bounded O).sheafify.pred (U := U) P}
  zero_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := bounded O)
    ⟨(regular O U).zero_mem, 0, fun _ => (below _).zero_mem⟩
  one_mem' := by
    apply TopCat.PrelocalPredicate.sheafifyOf (P := bounded O)
    refine ⟨(regular O U).one_mem, 1, fun x => ?_⟩
    intro a
    change (1 : Action O x.val) * AddMonoid.End.mulLeft a - AddMonoid.End.mulLeft a * 1 = 0
    rw [one_mul, mul_one, sub_self]
  neg_mem' := by
    intro P h
    apply (bounded O).sheafify_inductionOn' (fun a => -a) _ h
    rintro V a ⟨ha,k,hk⟩
    exact ⟨(regular O V).neg_mem ha, k, fun x => (below k).neg_mem (hk x)⟩
  add_mem' := by
    intro P Q h g
    let B := bounded O
    apply B.sheafify_inductionOn₂' B B (fun a b => a+b) _ h g
    intro V W a b ha hb
    obtain ⟨s,k,hk⟩ := B.res (V.infLELeft W) a ha
    obtain ⟨t,l,hl⟩ := B.res (V.infLERight W) b hb
    exact ⟨(regular O _).add_mem s t, max k l, fun x =>
      (below _).add_mem (below_mono (le_max_left _ _) (hk x)) (below_mono (le_max_right _ _) (hl x))⟩
  mul_mem' := by
    intro P Q h g
    let B := bounded O
    apply B.sheafify_inductionOn₂' B B (fun a b => a*b) _ h g
    intro V W a b ha hb
    obtain ⟨s,k,hk⟩ := B.res (V.infLELeft W) a ha
    obtain ⟨t,l,hl⟩ := B.res (V.infLERight W) b hb
    exact ⟨(regular O _).mul_mem s t, k+l-1, fun x => below_product k l (hk x) (hl x)⟩

variable {U V W : Opens X}

def restrictOp (i : V ⟶ U) : operators O U →+* operators O V where
  toFun P := ⟨fun x => P.val (i x), (bounded O).sheafify.res i _ P.property⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def operatorPresheaf : X.Presheaf RingCat.{u} where
  obj U := RingCat.of (operators O U.unop)
  map i := RingCat.ofHom (restrictOp O i.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def operatorSheaf : Rings X :=
  ⟨operatorPresheaf O, by
    apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)).mpr
    exact TopCat.subpresheafToTypes.isSheaf (bounded O).sheafify⟩

def composeOp (P Q : operators O U) : operators O U := P * Q

def filtration (U : Opens X) (p : ℤ) : AddSubgroup (operators O U) where
  carrier := {P | ∀ x : U, P.val x ∈ below (p+1).toNat}
  zero_mem' _ := (below _).zero_mem
  add_mem' h g x := (below _).add_mem (h x) (g x)
  neg_mem' h x := (below _).neg_mem (h x)

theorem filtration_mul {i j : ℤ} {P Q : operators O U} (h : P ∈ filtration O U i)
    (g : Q ∈ filtration O U j) : P*Q ∈ filtration O U (i+j) := by
  intro x
  by_cases hi : i < 0
  · have e := h x
    rw [show (i+1).toNat = 0 by omega] at e
    change P.val x * Q.val x ∈ below _
    rw [show P.val x = 0 from e, zero_mul]
    exact (below _).zero_mem
  by_cases hj : j < 0
  · have e := g x
    rw [show (j+1).toNat = 0 by omega] at e
    change P.val x * Q.val x ∈ below _
    rw [show Q.val x = 0 from e, mul_zero]
    exact (below _).zero_mem
  rw [show (i+j+1).toNat = (i+1).toNat + (j+1).toNat - 1 by omega]
  exact below_product _ _ (h x) (g x)

/-- The coefficient of T^n belongs to F_(n+d). -/
def weight (U : Opens X) (d : ℤ) : AddSubgroup (Polynomial ↥(operators O U)) where
  carrier := {f | ∀ n : ℕ, f.coeff n ∈ filtration O U (n+d)}
  zero_mem' n := by rw [Polynomial.coeff_zero]; exact (filtration _ _ _).zero_mem
  add_mem' h g n := by rw [Polynomial.coeff_add]; exact (filtration _ _ _).add_mem (h n) (g n)
  neg_mem' h n := by rw [Polynomial.coeff_neg]; exact (filtration _ _ _).neg_mem (h n)

theorem weight_mul {d e : ℤ} {f g : Polynomial ↥(operators O U)}
    (h : f ∈ weight O U d) (s : g ∈ weight O U e) :
    f*g ∈ weight O U (d+e) := by
  intro n
  rw [Polynomial.coeff_mul]
  apply AddSubgroup.sum_mem
  rintro ⟨i,j⟩ hij
  have t : i+j = n := Finset.mem_antidiagonal.mp hij
  rw [show (n : ℤ)+(d+e) = (i+d)+(j+e) by omega]
  exact filtration_mul O (h i) (s j)

/-- Rees ring with central indeterminate and composition of coefficients. -/
def rees (U : Opens X) : Subring (Polynomial ↥(operators O U)) where
  __ := weight O U 0
  one_mem' := by
    intro n
    cases n with
    | zero =>
      rw [Polynomial.coeff_one_zero]
      intro x
      change (1 : Action O x.val) ∈ below 1
      intro a
      change (1 : Action O x.val) * AddMonoid.End.mulLeft a - AddMonoid.End.mulLeft a * 1 = 0
      rw [one_mul, mul_one, sub_self]
    | succ n =>
      rw [Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
      exact (filtration _ _ _).zero_mem
  mul_mem' h g := weight_mul O (d := 0) (e := 0) h g

def lower (U : Opens X) : Ideal ↥(rees O U) where
  carrier := {f | f.val ∈ weight O U (-1)}
  zero_mem' := (weight _ _ _).zero_mem
  add_mem' h g := (weight _ _ _).add_mem h g
  smul_mem' f g h := by
    have t := weight_mul O (d := 0) (e := -1) f.property h
    rw [zero_add] at t
    exact t

instance lowerTwoSided (U : Opens X) : (lower O U).IsTwoSided where
  mul_mem_of_left {f} g h := by
    have t := weight_mul O (d := -1) (e := 0) h g.property
    rw [add_zero] at t
    exact t

abbrev gradedRing (U : Opens X) := ↥(rees O U) ⧸ lower O U

theorem weight_res (i : V ⟶ U) {d : ℤ} {f : Polynomial ↥(operators O U)}
    (h : f ∈ weight O U d) : f.map (restrictOp O i) ∈ weight O V d := by
  intro n
  rw [Polynomial.coeff_map]
  exact fun x => h n (i x)

def restrictRees (i : V ⟶ U) : rees O U →+* rees O V :=
  ((Polynomial.mapRingHom (restrictOp O i)).comp (rees O U).subtype).codRestrict
    (rees O V) (fun f => weight_res O i (d := 0) f.property)

def restrictGraded (i : V ⟶ U) : gradedRing O U →+* gradedRing O V :=
  Ideal.Quotient.lift (lower O U) ((Ideal.Quotient.mk (lower O V)).comp (restrictRees O i))
    (fun _f h => (Ideal.Quotient.eq_zero_iff_mem).mpr (weight_res O i (d := -1) h))

def gradedPresheaf : X.Presheaf RingCat.{u} where
  obj U := RingCat.of (gradedRing O U.unop)
  map i := RingCat.ofHom (restrictGraded O i.unop)
  map_id U := by
    apply RingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro f
    change Ideal.Quotient.mk _ (restrictRees O _ f) = Ideal.Quotient.mk _ f
    congr 1
    apply Subtype.ext
    apply Polynomial.ext
    intro n
    change (Polynomial.map _ f.val).coeff n = _
    rw [Polynomial.coeff_map]
    rfl
  map_comp i j := by
    apply RingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro f
    change Ideal.Quotient.mk _ (restrictRees O (i ≫ j).unop f) =
      Ideal.Quotient.mk _ (restrictRees O j.unop (restrictRees O i.unop f))
    congr 1
    apply Subtype.ext
    apply Polynomial.ext
    intro n
    change (Polynomial.map _ f.val).coeff n = (Polynomial.map _ (Polynomial.map _ f.val)).coeff n
    rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coeff_map]
    rfl

/-- Sheafification allows both the finite sum and its representatives to be local. -/
def associatedGraded : Rings X :=
  (presheafToSheaf (Opens.grothendieckTopology X) RingCat.{u}).obj (gradedPresheaf O)

theorem filtration_negative (p : ℤ) (hp : p < 0) : filtration O U p = ⊥ := by
  apply eq_bot_iff.mpr
  intro P h
  change P = 0
  apply Subtype.ext
  funext x
  have t := h x
  rw [show (p+1).toNat = 0 by omega] at t
  exact t

/-- A homogeneous class is represented by P T^p, modulo F_(p-1) T^p. -/
def principalClass (p : ℤ) (P : filtration O U p) : gradedRing O U :=
  if hp : p < 0 then 0 else
    Ideal.Quotient.mk (lower O U) ⟨Polynomial.monomial p.toNat P.val, by
      intro n
      rw [Polynomial.coeff_monomial]
      split
      · next h =>
        rw [show (n : ℤ) + 0 = p by omega]
        exact P.property
      · exact (filtration _ _ _).zero_mem⟩

def principalSection (p : ℤ) (P : filtration O U p) : Scalars (associatedGraded O) U :=
  (toSheafify (Opens.grothendieckTopology X) (gradedPresheaf O)).app (Opposite.op U)
    (principalClass O p P)

def homogeneousClass (p : ℤ) (s : Scalars (associatedGraded O) U) : Prop :=
  ∀ x : U, ∃ (V : Opens X) (_ : x.val ∈ V) (i : V ⟶ U) (P : filtration O V p),
    (associatedGraded O).obj.map i.op s = principalSection O p P
-- Binding types
def belowType := type_of% (@below.{u})
def GermType := type_of% (@Germ.{u})
def ActionType := type_of% (@Action.{u})
def constantType := type_of% (@constant.{u})
def germScalarType := type_of% (@germScalar.{u})
def FieldsType := type_of% (@Fields.{u})
def regularType := type_of% (@regular.{u})
def boundedType := type_of% (@bounded.{u})
def operatorsType := type_of% (@operators.{u})
def restrictOpType := type_of% (@restrictOp.{u})
def operatorPresheafType := type_of% (@operatorPresheaf.{u})
def operatorSheafType := type_of% (@operatorSheaf.{u})
def composeOpType := type_of% (@composeOp.{u})
def filtrationType := type_of% (@filtration.{u})
def weightType := type_of% (@weight.{u})
def reesType := type_of% (@rees.{u})
def lowerType := type_of% (@lower.{u})
def gradedRingType := type_of% (@gradedRing.{u})
def restrictReesType := type_of% (@restrictRees.{u})
def restrictGradedType := type_of% (@restrictGraded.{u})
def gradedPresheafType := type_of% (@gradedPresheaf.{u})
def associatedGradedType := type_of% (@associatedGraded.{u})
def principalClassType := type_of% (@principalClass.{u})
def principalSectionType := type_of% (@principalSection.{u})
def homogeneousClassType := type_of% (@homogeneousClass.{u})

end JointExpansions.AN19.OperatorSpec
