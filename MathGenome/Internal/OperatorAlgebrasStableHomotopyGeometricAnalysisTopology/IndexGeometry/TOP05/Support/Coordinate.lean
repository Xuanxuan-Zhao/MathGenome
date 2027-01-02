import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Coordinate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result7_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.FinitePowers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Incidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LineClasses
import Mathlib.Algebra.DirectSum.Ring

/-!
# The formal law of a complex orientation

The classification of lines gives identities in ordinary degree two that
detect homotopies. The atlas translates these to identities of formal series.
Its substitution property is proved below by evaluating on finite products.
All even parts used in this argument are direct sums, so neither commutativity
on odd classes nor vanishing of odd coefficients is required.
-/

noncomputable section
namespace IndexGeometry.TOP05.TensorLaw
open JointGeometry.Spectra.Specs JointTopology JointTopology.Bundles
open Cohomology OrientationSpec IncidenceSpec
open IndexGeometry.TOP05.Multiplicative (RingData Test smashDiagonal)
open FinitePowersSpec CoordinateSpec SpaceBridge P202.Cellular TensorSpec
open scoped Classical DirectSum
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {M : ProjectiveModel} {E : Theory.{0}} {r : ℕ} {R : RingData E M.zeroCW}

section Even
variable {W : CW.{0}} (R : RingData E M.zeroCW) (b : Test W W W)
abbrev EvenPart (E : Theory.{0}) (W : CW.{0}) (i : ℤ) := ↥(E.H (2*i) W)
abbrev Total (E : Theory.{0}) (W : CW.{0}) := Σ i : ℤ, ↥(E.H i W)
def unpack (z : GradedMonoid (EvenPart E W)) : Total E W := ⟨2*z.1,z.2⟩

lemma unpack_inj : Function.Injective (unpack (E := E) (W := W)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have e : 2*i = 2*j := congrArg Sigma.fst h
  have : i = j := by omega
  subst j
  exact congrArg (GradedMonoid.mk i) (eq_of_heq (Sigma.mk.inj h).2)

def product (x y : Total E W) : Total E W := ⟨_,R.prod b rfl x.2 y.2⟩

lemma product_eq {s t u : ℤ} (h : u = s+t) (x : E.H s W) (y : E.H t W) :
    product (M := M) R b ⟨s,x⟩ ⟨t,y⟩ = ⟨u,R.prod b h x y⟩ := by subst u; rfl

@[instance_reducible] def evenMul : GradedMonoid.GMul (EvenPart E W) where
  mul {i j} a c := R.prod b (mul_add (2 : ℤ) i j) a c

lemma unpack_mul (x y : GradedMonoid (EvenPart E W)) :
    letI := evenMul (M := M) R b
    unpack (x*y) = product (M := M) R b (unpack x) (unpack y) :=
  (product_eq (M := M) R b (mul_add (2 : ℤ) x.1 y.1) x.2 y.2).symm

@[instance_reducible] def graded (hb : Diag W b) (hc : CommutativeProducts (M := M) R) (e : E.H 0 W)
    (hu : ∀ n (a : E.H n W), R.prod b (show n = 0+n by omega) e a = a) :
    DirectSum.GCommRing (EvenPart E W) := by
  letI := evenMul (M := M) R b
  letI : GradedMonoid.GOne (EvenPart E W) := ⟨e⟩
  have comm (x y : GradedMonoid (EvenPart E W)) : x*y = y*x := by
    apply unpack_inj
    rw [unpack_mul,unpack_mul]
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    have h := hc W b hb (2*i) (2*j) x y
    rw [PageProducts.sign,ite_eq_left (by rw [mul_assoc]; omega)] at h
    exact (congrArg (Sigma.mk (β := fun n => ↥(E.H n W)) _) h).trans
      (product_eq (M := M) R b (add_comm _ _) y x).symm
  have unit (x : GradedMonoid (EvenPart E W)) : 1*x = x := by
    apply unpack_inj
    rw [unpack_mul]
    exact (product_eq (M := M) R b (zero_add (2*x.1)).symm e x.2).trans
      (congrArg (Sigma.mk (β := fun n => ↥(E.H n W)) _) (hu _ x.2))
  refine {
    mul := @GradedMonoid.GMul.mul _ _ _ (evenMul (M := M) R b)
    one := e
    mul_zero := fun a => map_zero _
    zero_mul := fun a => by change R.prod b _ 0 a = 0; rw [map_zero]; rfl
    mul_add := fun a c d => map_add _ _ _
    add_mul := fun a c d => by change R.prod b _ (a+c) d = _; rw [map_add]; rfl
    one_mul := unit
    mul_one := fun x => (comm x 1).trans (unit x)
    mul_comm := comm
    mul_assoc := ?_
    natCast := fun n => n • e
    natCast_zero := zero_smul _ _
    natCast_succ := fun n => succ_nsmul e n
    intCast := fun n => n • e
    intCast_ofNat := fun n => natCast_zsmul e n
    intCast_negSucc_ofNat := fun n => by rw [show Int.negSucc n = -((↑(n+1 : ℕ)) : ℤ) by omega, neg_smul, natCast_zsmul] }
  intro x y z
  apply unpack_inj
  simp only [unpack_mul]
  generalize unpack x = a
  generalize unpack y = c
  generalize unpack z = d
  obtain ⟨i,a⟩ := a
  obtain ⟨j,c⟩ := c
  obtain ⟨k,d⟩ := d
  have h := R.assoc b b b b (fun t => .inl ⟨t,t,t,t,t,hb t,hb t,hb t,hb t⟩) rfl a c d
  exact (congrArg (Sigma.mk (β := fun n => ↥(E.H n W)) _) h).trans
    (product_eq (M := M) R b (add_assoc i j k) a (R.prod b rfl c d)).symm
end Even

lemma coefficients (hc : CommutativeProducts (M := M) R)
    (b : Test (pointCW M) (pointCW M) (pointCW M)) (hb : Diag (pointCW M) b) :
    ∃ (A : Type) (inst : CommRing A), letI := inst
      Nonempty (Coefs R A b) := by
  have hu : ∀ n (a : E.H n (pointCW M)), R.prod b (show n = 0+n by omega) R.one a = a := by
    apply R.leftUnit b
    rintro (z|z)
    · cases z
      exact hb _
    · cases z
      exact b.point_eq.trans (show smashPoint _ _ _ _ = _ from Quot.sound ⟨Or.inr rfl,Or.inl rfl⟩).symm
  let := graded (M := M) R b hb hc R.one hu
  refine ⟨⨁ i, EvenPart E (pointCW M) i, inferInstance, ⟨⟨AddEquiv.refl _,rfl,?_⟩⟩⟩
  intro i j a c
  exact (DirectSum.of_mul_of a c).symm

section Geometry
open LineClass

/-- The detecting class is the ordinary first Chern class of the universal dual line. -/
structure Operations (L : JointTopology.VBundle ℂ P) where
  a : H ℤ 2 P
  zero : ∀ {X : Type} [TopologicalSpace X] [CWStructure X] [Nonempty X] (p : P), pull (ContinuousMap.const X p) a = 0
  detect : ∀ {X : Type} [TopologicalSpace X] [CWStructure X] (f g : C(X,P)),
    pull f a = pull g a ↔ f.Homotopic g
  tensor : ∀ (V : ProductSpace 2) [CWStructure V.X],
    (∃ m, Tensor L V m) ∧ ∀ m, Tensor L V m →
      pull m a = pull (projection V 0) a + pull (projection V 1) a
  dual : ∀ (U : ProductSpace 1) [CWStructure U.X],
    (∃ d, Dual L U d) ∧ ∀ d, Dual L U d → pull d a = -pull (projection U 0) a

lemma operations : ∃ T : JointTopology.VBundle ℂ P, Taut T ∧ T.rank = 1 ∧ Nonempty (Operations T.dual) := by
  obtain ⟨⟨cw⟩,_,a,c,hc,laws,_,_,_,_,line⟩ := LineClasses.classification
  obtain ⟨T,ht,h⟩ := hc.1
  obtain ⟨_,univ,d,_,hd,_⟩ := line T ht h
  refine ⟨T,ht,h,⟨⟨-a,?_,?_,?_,?_⟩⟩⟩
  · intro X _ _ _ p
    let := cw
    exact constantZero hc p (-a)
  · intro X _ _ f g
    erw [← hd f, ← hd g, (hc.2.2 (T.dual.pullback f) d).1 (T.dual.pullback g) d, (univ (X := X)).2]
  · intro V _
    obtain ⟨t,eq⟩ := (laws (T.dual.pullback (projection V 0)) d).1
      (T.dual.pullback (projection V 1)) d
    refine ⟨(univ (X := V.X)).1 _ t,fun m hm => ?_⟩
    exact (hd m).symm.trans ((((hc.2.2 _ t).1 (T.dual.pullback m) d).mpr hm).symm.trans
      (eq.trans (congrArg₂ (· + ·) (hd _) (hd _))))
  · intro U _
    obtain ⟨t,eq⟩ := (laws (T.dual.pullback (projection U 0)) d).2
    refine ⟨(univ (X := U.X)).1 _ t,fun m hm => ?_⟩
    exact (hd m).symm.trans ((((hc.2.2 _ t).1 (T.dual.pullback m) d).mpr hm).symm.trans
      (eq.trans (congrArg Neg.neg (hd _))))

variable {L : JointTopology.VBundle ℂ P} (O : Operations L) {U : ProductSpace 1} {V : ProductSpace 2}
  [CWStructure U.X] [CWStructure V.X] {X : Type} [TopologicalSpace X]

lemma Operations.tensor_pull {m : C(V.X,P)} (hm : Tensor L V m) (f : C(X,V.X)) :
    pull (m.comp f) O.a =
      pull ((projection V 0).comp f) O.a + pull ((projection V 1).comp f) O.a := by
  rw [← pullComp,(O.tensor V).2 m hm,pullAdd,pullComp,pullComp]

lemma Operations.dual_pull {d : C(U.X,P)} (hd : Dual L U d) (f : C(X,U.X)) :
    pull (d.comp f) O.a = -pull ((projection U 0).comp f) O.a := by
  rw [← pullComp,(O.dual U).2 d hd,← pullComp]
  exact map_neg _ _
end Geometry

section Formal
open MvPowerSeries Finsupp
variable {A : Type} [CommRing A]
abbrev PS (r : ℕ) (A : Type) [CommRing A] := MvPowerSeries (Fin r) A

lemma linear (F : PS 2 A) (l : F.subst ![X (0 : Fin 1), 0] = (X 0 : PS 1 A))
    (r : F.subst ![0, X (0 : Fin 1)] = (X 0 : PS 1 A)) :
    F.coeff (single 0 1) = 1 ∧ F.coeff (single 1 1) = 1 := by
  have h := congrArg (coeff (single 0 1)) l
  have k := congrArg (coeff (single 0 1)) r
  constructor
  · rw [coeff_subst HasSubst.X_zero, finsum_eq_single _ (single 0 1)] at h
    · simpa using h
    · intro d hd
      by_cases h₁ : d 1 = 0
      · have h₀ : d 0 ≠ 1 := by
          intro e
          apply hd
          ext i
          fin_cases i <;> simp [h₁,e]
        by_cases hz : d 0 = 0
        · simp [h₁,hz,coeff_one]
        simp [h₁,coeff_X_pow,Ne.symm h₀]
      simp [h₁]
  · rw [coeff_subst HasSubst.zero_X, finsum_eq_single _ (single 1 1)] at k
    · simpa using k
    · intro d hd
      by_cases h₀ : d 0 = 0
      · have h₁ : d 1 ≠ 1 := by
          intro e
          apply hd
          ext i
          fin_cases i <;> simp [h₀,e]
        by_cases hz : d 1 = 0
        · simp [h₀,hz,coeff_one]
        simp [h₀,coeff_X_pow,Ne.symm h₁]
      simp [h₀]

lemma homogeneous {b : Test (pointCW M) (pointCW M) (pointCW M)}
    (C : Coefs R A b) (c : Series M E 2 2) (d : Fin 2 →₀ ℕ) :
    let k : ℤ := 1 - (d 0 : ℤ) - (d 1 : ℤ)
    ∃ a : piece M E k, (encode C c).coeff d =
      C.assemble (DirectSum.of (piece M E) k a) := by
  dsimp only
  rw [show (1 : ℤ) - d 0 - d 1 = 1 - ∑ i, (d i : ℤ) by rw [Fin.sum_univ_two]; omega]
  exact ⟨_,rfl⟩

open LineClass
variable {b : Test (pointCW M) (pointCW M) (pointCW M)}
    {L : JointTopology.VBundle ℂ P} {U : ProductSpace 1} {V : ProductSpace 2}
    {W : ProductSpace 3}
abbrev Orient (M : ProjectiveModel) (E : Theory.{0}) (R : RingData E M.zeroCW) :=
  ComplexOrientation M E R.one

def tuple {s : ℕ} (Z : ProductSpace s) [CWStructure Z.X] (Y : ProductSpace r)
    (f : Fin r → C(Z.X,P)) : C(Z.X,Y.X) := by
  let g := fun z : Z.X => Y.chart.symm (fun i => f i z)
  refine ⟨g,continuous_iff_isClosed.mpr fun t ht => (CWStructure.weak_topology _).mpr ?_⟩
  intro n c
  apply ht.preimage
  apply Y.lift
  intro i
  simp only [g,Equiv.apply_symm_apply]
  exact (f i).continuous.comp (characteristic Z.X n c).continuous

lemma project_tuple {s : ℕ} (Z : ProductSpace s) [CWStructure Z.X] (Y : ProductSpace r)
    (f : Fin r → C(Z.X,P)) (i : Fin r) :
    (projection Y i).comp (tuple Z Y f) = f i := by
  ext z
  exact congrFun (Y.chart.apply_symm_apply _) i

/-- Coordinate identities used in the formal argument. The last field allows the
source and target of a substitution to carry different orientations. -/
structure Atlas (R : RingData E M.zeroCW) (C : Coefs R A b)
    (O : Operations L) (U : ProductSpace 1) (V : ProductSpace 2) (W : ProductSpace 3) where
  D : ∀ x : Orient M E R, Chart R x U
  B : ∀ x : Orient M E R, Chart R x V
  J : ∀ x : Orient M E R, Chart R x W
  constant : ∀ {s} {Z : ProductSpace s} [CWStructure Z.X]
    {x : Orient M E R} (D' : Chart R x Z) (u : C(Z.X,P)) y,
      (expansion C D' u y).constantCoeff = 0
  equal : ∀ {s} {Z : ProductSpace s} [CWStructure Z.X]
    {x : Orient M E R} (D' : Chart R x Z) (u v : C(Z.X,P)) y,
      pull u O.a = pull v O.a → expansion C D' u y = expansion C D' v y
  zero : ∀ {s} {Z : ProductSpace s} [CWStructure Z.X]
    {x : Orient M E R} (D' : Chart R x Z) (u : C(Z.X,P)) y,
      pull u O.a = 0 → expansion C D' u y = 0
  proj : ∀ {s} {Z : ProductSpace s} [CWStructure Z.X]
    {x : Orient M E R} (D' : Chart R x Z) i,
      expansion C D' (projection Z i) x = X i
  strict : ∀ x y, Strict (expansion C (D x) (projection U 0) y)
  subst : ∀ {r s} {Y : ProductSpace r} {Z : ProductSpace s}
    [CWStructure Y.X] [CWStructure Z.X] {x y : Orient M E R}
    (D' : Chart R x Z) (B' : Chart R y Y) (u : C(Y.X,P)) (z : Orient M E R)
    (f : Fin r → C(Z.X,P)),
      (expansion C B' u z).subst (fun i => expansion C D' (f i) y) =
        expansion C D' (u.comp (tuple Z Y f)) z

variable {C : Coefs R A b} {O : Operations L}
  [CWStructure U.X] [CWStructure V.X] [CWStructure W.X]
  (S : Atlas R C O U V W)
  {m : C(V.X,P)} (hm : Tensor L V m)

def combine (m : C(V.X,P)) {Z : ProductSpace r} [CWStructure Z.X]
    (f g : C(Z.X,P)) := m.comp (tuple Z V ![f,g])

include hm in
lemma plus_pull {Z : ProductSpace r} [CWStructure Z.X] (f g : C(Z.X,P)) :
    pull (combine (Z := Z) m f g) O.a = pull f O.a + pull g O.a := by
  unfold combine
  rw [O.tensor_pull hm,project_tuple,project_tuple]
  rfl

lemma Atlas.plus {Z : ProductSpace r} [CWStructure Z.X] {x : Orient M E R}
    (D : Chart R x Z) (y : Orient M E R) (m : C(V.X,P)) (f g : C(Z.X,P)) :
    (expansion C (S.B y) m y).subst ![expansion C D f y,expansion C D g y] =
      expansion C D (combine (Z := Z) m f g) y := by
  convert S.subst D (S.B y) m y ![f,g] using 2
  · funext i
    fin_cases i <;> rfl
  · rfl

lemma Atlas.unary {Z : ProductSpace r} [CWStructure Z.X] {x : Orient M E R}
    (D : Chart R x Z) (y z : Orient M E R) (u : C(U.X,P)) (f : C(Z.X,P)) :
    (expansion C (S.D y) u z).subst ![expansion C D f y] =
      expansion C D (u.comp (tuple Z U ![f])) z := by
  convert S.subst D (S.D y) u z ![f] using 2
  funext i
  fin_cases i
  rfl

def transition (S : Atlas R C O U V W) (x y : Orient M E R) :=
  expansion C (S.D x) (projection U 0) y

lemma Atlas.transform {Z : ProductSpace r} [CWStructure Z.X] {x : Orient M E R}
    (D : Chart R x Z) (y z : Orient M E R) (f : C(Z.X,P)) :
    (transition S y z).subst ![expansion C D f y] = expansion C D f z := by
  unfold transition
  rw [S.unary, project_tuple]
  rfl

lemma Atlas.reversion (x y : Orient M E R) :
    (transition S x y).subst ![transition S y x] = X 0 := by
  exact (S.transform (S.D y) x y (projection U 0)).trans (S.proj _ _)

include hm in
lemma Atlas.unit (x : Orient M E R) :
    let F := expansion C (S.B x) m x
    F.subst ![X (0 : Fin 1), 0] = (X 0 : PS 1 A) ∧
    F.subst ![0, X (0 : Fin 1)] = (X 0 : PS 1 A) := by
  let f := projection U 0
  let p : P := (infiniteCW M).val.point
  let z := ContinuousMap.const U.X p
  let : Nonempty U.X := ⟨U.chart.symm fun _ => p⟩
  have hz : pull z O.a = 0 := O.zero p
  have ez := S.zero (S.D x) z x hz
  have ef : expansion C (S.D x) f x = X 0 := S.proj _ _
  constructor
  · rw [← ef,← ez,S.plus]
    apply S.equal
    rw [plus_pull hm,hz,add_zero]
  · rw [← ef,← ez,S.plus]
    apply S.equal
    rw [plus_pull hm,hz,zero_add]

include hm in
lemma Atlas.assoc (x : Orient M E R) :
    let F := expansion C (S.B x) m x
    F.subst ![F.subst ![X (0 : Fin 3), X 1], X 2] =
      F.subst ![X 0, F.subst ![X 1, X 2]] (S := A) := by
  dsimp only
  rw [← S.proj (S.J x) 0,← S.proj (S.J x) 1,← S.proj (S.J x) 2,
    S.plus,S.plus,S.plus,S.plus]
  apply S.equal
  simp only [plus_pull hm,add_assoc]

def Atlas.law (hm : Tensor L V m) (x : Orient M E R) : GradedLaw C where
  law := {
    toPowerSeries := expansion C (S.B x) m x
    zero_constantCoeff := S.constant _ _ _
    lin_coeff_X := (linear _ (S.unit hm x).1 (S.unit hm x).2).1
    lin_coeff_Y := (linear _ (S.unit hm x).1 (S.unit hm x).2).2
    assoc := S.assoc hm x }
  comm := by
    constructor
    change expansion C (S.B x) m x =
      (expansion C (S.B x) m x).subst ![X (1 : Fin 2),X 0]
    rw [← S.proj (S.B x) 1,← S.proj (S.B x) 0,S.plus]
    apply S.equal
    rw [plus_pull hm,(O.tensor V).2 m hm,add_comm]
  homogeneous := homogeneous C _

include hm in
lemma Atlas.inverse (x : Orient M E R) (d : C(U.X,P)) (hd : Dual L U d) :
    let i := expansion C (S.D x) d x
    i.constantCoeff = 0 ∧ (S.law hm x).law.toPowerSeries.subst ![X 0,i] = 0 ∧
      (S.law hm x).law.toPowerSeries.subst ![i,X 0] = 0 := by
  refine ⟨S.constant _ _ _,?_,?_⟩
  · dsimp only [Atlas.law]
    rw [← S.proj (S.D x) 0,S.plus]
    apply S.zero
    rw [plus_pull hm,(O.dual U).2 d hd,add_neg_cancel]
  · dsimp only [Atlas.law]
    rw [← S.proj (S.D x) 0,S.plus]
    apply S.zero
    rw [plus_pull hm,(O.dual U).2 d hd,neg_add_cancel]

include hm in
lemma Atlas.change (x y : Orient M E R) :
    Change (S.law hm x).law (S.law hm y).law (transition S x y) (transition S y x) := by
  refine ⟨S.strict _ _,S.strict _ _,S.reversion _ _,S.reversion _ _,?_⟩
  dsimp only [Atlas.law]
  rw [← S.proj (S.B y) 0,← S.proj (S.B y) 1,S.transform,S.transform,S.plus,S.transform]
  apply S.equal
  rw [plus_pull hm,(O.tensor V).2 m hm]

include S hm in
lemma Atlas.laws : Laws C L U V := by
  refine ⟨S.D,S.B,S.law hm,?_,S.inverse hm,S.change hm⟩
  intro x n hn
  change expansion C (S.B x) m x = _
  apply S.equal
  rw [(O.tensor V).2 m hm,(O.tensor V).2 n hn]
end Formal

section Reading
open LineClass MvPowerSeries
variable {A : Type} [CommRing A] {b : Test (pointCW M) (pointCW M) (pointCW M)}
    (C : Coefs R A b) {L : JointTopology.VBundle ℂ P} (O : Operations L)
    {Z : ProductSpace r} {x : Orient M E R} (D : Chart R x Z)

lemma equal [CWStructure Z.X] (u v : C(Z.X,P)) (y : Orient M E R)
    (h : pull u O.a = pull v O.a) : expansion C D u y = expansion C D v y := by
  obtain ⟨F⟩ := (O.detect u v).mp h
  unfold expansion
  congr 2
  apply DFunLike.congr_fun
  apply E.homotopy
  refine ⟨{ toFun := fun z => Sum.elim (fun w => F (z.1,w)) (fun _ => (infiniteCW M).val.point) z.2
            continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · exact ((continuous_sumElim.mpr ⟨F.continuous,continuous_const⟩).comp
      Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,a|a⟩ <;> rfl)
  · rintro (z|z)
    · exact F.apply_zero z
    · rfl
  · rintro (z|z)
    · exact F.apply_one z
    · rfl
  · rintro t _ (rfl : _ = (whole Z).val.point)
    rfl

lemma read_stage {k : ℕ} (u v : C(Z.X,P)) (y z : Orient M E R)
    (h : E.pull 2 (X := stageObj D.Y k) (Y := infiniteCW M)
        ((basedClass M Z u).comp (D.j k)) y.val =
      E.pull 2 (X := stageObj D.Y k) (Y := infiniteCW M)
        ((basedClass M Z v).comp (D.j k)) z.val)
    (d : Fin r →₀ ℕ) (hd : ∀ i, d i ≤ k) :
    (expansion C D u y).coeff d = (expansion C D v z).coeff d := by
  rw [E.composition,E.composition,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply] at h
  let c := D.eval.symm (E.pull 2 (X := whole Z) (Y := infiniteCW M) (basedClass M Z u) y.val)
  let e := D.eval.symm (E.pull 2 (X := whole Z) (Y := infiniteCW M) (basedClass M Z v) z.val)
  have he : (cut c : Coeff M E (bound r k) 2) = cut e := by
    apply ((D.poly _).2.2.2.2 _).1
    rw [← D.restrict,← D.restrict]
    simpa only [c,e,AddEquiv.apply_symm_apply] using h
  have hd' : c (fun i => d i) = e (fun i => d i) :=
    congrFun he (fun i => ⟨d i,Nat.lt_succ_of_le (hd i)⟩)
  change encode C c d = encode C e d
  unfold encode
  rw [hd']

lemma projection_map (k : ℕ) (i : Fin r) :
    E.pull 2 (X := stageObj D.Y k) (Y := infiniteCW M)
      ((basedClass M Z (projection Z i)).comp (D.j k)) x.val =
    D.T (bound r k) (variableExp i) 2 0 (by simp [weight, variableExp, Pi.single_apply]) R.one := by
  obtain ⟨f,hf,h⟩ := (D.poly (bound r k)).2.1 i
  rw [h]
  have eq : (basedClass M Z (projection Z i)).comp (D.j k) = f := by
    ext z
    cases z with
    | inl z =>
      change basedClass M Z (projection Z i) (D.j k (.inl z)) = _
      erw [D.atStage,hf]
      exact congrFun (Z.chart.apply_symm_apply _) i
    | inr z =>
      cases z
      exact ((basedClass M Z (projection Z i)).comp (D.j k)).point_eq.trans f.point_eq.symm
  rw [eq]

def monomialSeries (R : RingData E M.zeroCW) (i : Fin r) : Series M E r 2 :=
  fun a => if h : a = variableExp i then
    cast (congrArg (fun t => ↥(E.H t (pointCW M)))
      (show 0 = 2 - weight a by simp [h,weight,variableExp,Pi.single_apply])) R.one
    else 0

lemma term_cast {n : Exp r} {Y : Stage n} (T : Term M E Y)
    (a : Exp r) (q s t : ℤ) (hs : q = s + weight a) (ht : q = t + weight a)
    (c : E.H t (pointCW M)) (h : t = s) :
    T a q s hs (cast (congrArg (fun k => ↥(E.H k (pointCW M))) h) c) = T a q t ht c := by
  subst s
  rfl

lemma projection_series (i : Fin r) :
    D.eval (monomialSeries (M := M) R i) =
      E.pull 2 (X := whole Z) (Y := infiniteCW M) (basedClass M Z (projection Z i)) x.val := by
  let c := D.eval.symm (E.pull 2 (X := whole Z) (Y := infiniteCW M)
    (basedClass M Z (projection Z i)) x.val)
  suffices monomialSeries (M := M) R i = c by rw [this]; exact D.eval.apply_symm_apply _
  funext a
  let k := (Finset.univ.sup a) + 1
  let v : Box (bound r k) := fun j => ⟨variableExp i j, by
    simp [bound,k,variableExp,Pi.single_apply]; split <;> omega⟩
  have he : (cut (monomialSeries (M := M) R i) : Coeff M E (bound r k) 2) = cut c := by
    apply ((D.poly _).2.2.2.2 _).1
    rw [← D.restrict k c]
    dsimp only [c]
    rw [D.eval.apply_symm_apply,← AddMonoidHom.comp_apply,← E.composition,projection_map]
    unfold evaluate
    rw [Finset.sum_eq_single v]
    · change D.T _ (variableExp i) 2 _ _ (monomialSeries (M := M) R i (variableExp i)) = _
      rw [monomialSeries,dite_eq_left rfl]
      apply term_cast; change (0 : ℤ) = 2 - weight (variableExp i); simp [weight,variableExp,Pi.single_apply]
    · intro j _ hj
      have h : powers j ≠ variableExp i := by
        intro e
        exact hj (funext fun l => Fin.ext (congrFun e l))
      simp [cut,monomialSeries,h]
    · simp
  exact congrFun he (fun j => ⟨a j,Nat.lt_succ_of_le
    ((Finset.le_sup (f := a) (Finset.mem_univ j)).trans (Nat.le_succ _))⟩)

lemma cast_zero' {s t : ℤ} (h : t = s) :
    cast (congrArg (fun n => ↥(E.H n (pointCW M))) h) 0 = 0 := by subst s; rfl

lemma unit_cast (k : ℤ) (hk : k = 0) (t : ℤ) (h : 0 = t) (h' : t = 2*k) :
    C.assemble (DirectSum.of (piece M E) k
      (cast (congrArg (fun n => ↥(E.H n (pointCW M))) h')
        (cast (congrArg (fun n => ↥(E.H n (pointCW M))) h) R.one))) = 1 := by
  subst k t
  exact C.unit

lemma proj (i : Fin r) : expansion C D (projection Z i) x = X i := by
  unfold expansion
  rw [← projection_series,D.eval.symm_apply_apply]
  ext d
  rw [coeff_X]
  change encode C _ d = _
  simp only [encode,monomialSeries]
  split
  next h =>
    have hd : d = Finsupp.single i 1 := by
      ext j
      exact (congrFun h j).trans (by simp [variableExp,Pi.single_apply,Finsupp.single_apply,eq_comm])
    rw [ite_eq_left hd]
    apply unit_cast
    all_goals simp [hd,weight,Finsupp.single_apply]
  next h =>
    have hd : d ≠ Finsupp.single i 1 := by
      rintro rfl
      exact h (funext fun j => by simp [variableExp,Pi.single_apply,Finsupp.single_apply,eq_comm])
    rw [ite_eq_right hd,cast_zero',map_zero,map_zero]; simp only [weight]; omega

lemma strict {Z : ProductSpace 1} (D : Chart R x Z) (y : Orient M E R) :
    Strict (expansion C D (projection Z 0) y) := by
  have eq (d : Fin 1 →₀ ℕ) (hd : ∀ i, d i ≤ 1) :
      (expansion C D (projection Z 0) y).coeff d = (X 0 : PS 1 A).coeff d := by
    rw [← proj C D]
    apply read_stage C D _ _ _ _ _ d hd
    let Y := D.Y (bound 1 1)
    let f : BasedMap (obj Y).val (sphereCW M).val :=
      ⟨⟨Sum.elim (fun z : Y.X.X => M.chart.symm (Y.chart z 0)) (fun _ => (sphereCW M).val.point),
        (M.chart.symm.continuous.comp
          ((continuous_apply 0).comp Y.chart.continuous)).sumElim continuous_const⟩,rfl⟩
    have ef : (basedClass M Z (projection Z 0)).comp (D.j 1) = (bottomCell M).comp f := by
      ext z
      cases z with
      | inl z =>
        change basedClass M Z (projection Z 0) (D.j 1 (.inl z)) = _
        erw [D.atStage]
        change (Z.chart (Z.chart.symm _) 0) =
          LineSpaces.incl ℂ (M.chart (M.chart.symm (Y.chart z 0)))
        rw [Equiv.apply_symm_apply,Homeomorph.apply_symm_apply]
        rfl
      | inr z =>
        cases z
        exact ((basedClass M Z (projection Z 0)).comp (D.j 1)).point_eq.trans
          ((bottomCell M).comp f).point_eq.symm
    rw [ef,E.composition]
    exact congrArg (E.pull 2 (X := obj Y) (Y := sphereCW M) f) (y.property.trans x.property.symm)
  constructor
  · rw [← coeff_zero_eq_constantCoeff_apply,eq 0 (by simp)]
    simp
  · rw [eq _ (by intro i; simp [Finsupp.single_apply]; split <;> decide)]
    simp

lemma zero [CWStructure Z.X] [Nonempty Z.X] (u : C(Z.X,P)) (y : Orient M E R)
    (h : pull u O.a = 0) : expansion C D u y = 0 := by
  let v := ContinuousMap.const Z.X (show P from (infiniteCW M).val.point)
  rw [equal C O D u v y (h.trans (O.zero _).symm)]
  have e : basedClass M Z v = BasedMap.const _ _ := by
    ext z
    cases z <;> rfl
  unfold expansion
  rw [e, Incidence.pullZero, map_zero]
  ext d
  change encode C 0 d = 0
  simp only [encode,Pi.zero_apply]
  rw [cast_zero',map_zero,map_zero]; simp only [weight]; omega

open Grass Schubert
lemma stage_bottom (M : ProjectiveModel) (w : Projective.Lines ℂ 0) :
    ComplexProjectiveSpec.stage 0 w = (infiniteCW M).val.point := by
  apply FinitePowers.bottom_line
  have h := (stage_iff (ComplexProjectiveSpec.stage 0 w) 1).mp ⟨w,rfl⟩
  rw [inf_eq_left.mpr h]
  exact plane_rank _

include O in
lemma constant [CWStructure Z.X] (u : C(Z.X,P)) (y : Orient M E R) :
    (expansion C D u y).constantCoeff = 0 := by
  let p : P := (infiniteCW M).val.point
  let z := Z.chart.symm (fun _ => p)
  let v := ContinuousMap.const Z.X (u z)
  let : Nonempty Z.X := ⟨z⟩
  have hv := zero C O D v y (O.zero _)
  have e : (basedClass M Z u).comp (D.j 0) = (basedClass M Z v).comp (D.j 0) := by
    ext w
    cases w with
    | inl w =>
      change basedClass M Z u (D.j 0 (.inl w)) = basedClass M Z v (D.j 0 (.inl w))
      erw [D.atStage]
      have eq : (fun l => ComplexProjectiveSpec.stage 0 ((D.Y (bound r 0)).chart w l)) =
          fun _ => p := funext fun l => stage_bottom M _
      rw [eq]
      rfl
    | inr w =>
      cases w
      exact ((basedClass M Z u).comp (D.j 0)).point_eq.trans
        ((basedClass M Z v).comp (D.j 0)).point_eq.symm
  rw [← coeff_zero_eq_constantCoeff_apply,read_stage C D u v y y (k := 0)
    (by rw [e]) 0 (by simp),hv,map_zero]

lemma charts (rep : Represented E) (hc : CommutativeProducts (M := M) R)
    (x : Orient M E R) (Z : ProductSpace r) [CWStructure Z.X] (hr : 1 ≤ r) (hr' : r ≤ 3) :
    Nonempty (Chart R x Z) := by
  obtain ⟨Y,T,h,ht⟩ := FinitePowers.calculation M E R hc x r hr hr'
  have hp := fun n => (h n).1
  have sur := fun q k => (Coordinate.trunc hp ht q (k := k)).1
  have H := Coordinate.stageComplete Z Y rep sur
  obtain ⟨ev,he⟩ := Coordinate.seriesEquiv hp ht (Coordinate.into_comp Z Y) H 2
  exact ⟨⟨Y,T,hp,Coordinate.into Z Y,fun _ _ => rfl,ev,he⟩⟩
end Reading

section TestRing
open FinitePowers (terminal)
open IndexGeometry.TOP05.Multiplicative (unitLeft smashCongr)
variable {n : Exp r} {Y : Stage n} {A B : Type} [CommRing A] [CommRing B]
  {b : Test (pointCW M) (pointCW M) (pointCW M)}
  (C : Coefs R A b)

abbrev EV (Y : Stage n) (E : Theory.{0}) := EvenPart E (obj Y)

structure StageRing (R : RingData E M.zeroCW) (Y : Stage n) (B : Type) [CommRing B] where
  iso : (⨁ i, EV Y E i) ≃+ B
  unit : iso (DirectSum.of (EV Y E) 0
    (E.pull 0 (X := obj Y) (Y := pointCW M) (terminal Y) R.one)) = 1
  mul : ∀ i j (a : EV Y E i) (c : EV Y E j),
    iso (DirectSum.of (EV Y E) (i+j) (R.prod (smashDiagonal (obj Y)) (mul_add 2 i j) a c)) =
      iso (DirectSum.of (EV Y E) i a) * iso (DirectSum.of (EV Y E) j c)

lemma stage_ring (hc : CommutativeProducts (M := M) R) (Y : Stage n) :
    ∃ (B : Type) (inst : CommRing B), letI := inst
      Nonempty (StageRing (M := M) R Y B) := by
  let e := E.pull 0 (X := obj Y) (Y := pointCW M) (terminal Y) R.one
  have hu (q : ℤ) (a : E.H q (obj Y)) :
      R.prod (smashDiagonal (obj Y)) (show q = 0+q by omega) e a = a := by
    have hh := R.natural (smashDiagonal (obj Y)) (unitLeft (obj Y))
      (terminal Y) (.id _) (.id _) (by
        intro u v w h
        refine Eq.trans ?_ (smashCongr (terminal Y) (BasedMap.id (obj Y).val) (x := u) (y := u) h)
        cases u with
        | inl => rfl
        | inr z => cases z; exact (unitLeft (obj Y)).point_eq)
      (show q = 0+q by omega) R.one a
    rw [E.identity,R.leftUnit (unitLeft (obj Y)) (fun _ => rfl)] at hh
    exact hh.symm
  let := graded (M := M) R (smashDiagonal (obj Y)) (fun _ => rfl) hc e hu
  refine ⟨⨁ i, EV Y E i, inferInstance, ⟨⟨AddEquiv.refl _,rfl,?_⟩⟩⟩
  intro i j a c
  exact (DirectSum.of_mul_of a c).symm

variable (S : StageRing (M := M) R Y B)
abbrev inc (i : ℤ) := S.iso.toAddMonoidHom.comp (DirectSum.of (EV Y E) i)
abbrev base (i : ℤ) := C.assemble.toAddMonoidHom.comp (DirectSum.of (piece M E) i)

def scalars : A →+ B :=
  (DirectSum.toAddMonoid (fun i => (inc S i).comp
    (E.pull (2*i) (X := obj Y) (Y := pointCW M) (terminal Y)))).comp C.assemble.symm.toAddMonoidHom

lemma scalars_base (i : ℤ) (a : piece M E i) :
    scalars C S (base C i a) = inc S i (E.pull (2*i) (X := obj Y) (Y := pointCW M) (terminal Y) a) := by
  simp only [scalars,base,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply,DirectSum.toAddMonoid_of]

lemma base_induction {p : A → Prop} (a : A) (hz : p 0)
    (hb : ∀ i c, p (base C i c)) (ha : ∀ u v, p u → p v → p (u+v)) : p a := by
  obtain ⟨c,rfl⟩ := C.assemble.surjective a
  induction c using DirectSum.induction_on with
  | zero => rwa [map_zero]
  | of i c => exact hb i c
  | add u v hu hv => rw [map_add]; exact ha _ _ hu hv

def scalarHom (hb : Diag (pointCW M) b) : A →+* B where
  __ := scalars C S
  map_one' := by
    change scalars C S 1 = 1
    rw [← show base C 0 R.one = 1 from C.unit,scalars_base]
    exact S.unit
  map_mul' := by
    intro a c
    change scalars C S (a*c) = scalars C S a * scalars C S c
    induction a using base_induction C with
    | hz => simp
    | ha u v hu hv => rw [add_mul,map_add,map_add,hu,hv,add_mul]
    | hb i a =>
      induction c using base_induction C with
      | hz => simp
      | ha u v hu hv => rw [mul_add,map_add,map_add,hu,hv,mul_add]
      | hb j c =>
        have h : base C i a * base C j c = base C (i+j) (times R b i j a c) := (C.product _ _ _ _).symm
        rw [h,scalars_base,scalars_base,scalars_base]
        have eq : b = smashDiagonal (pointCW M) := by ext z; exact hb z
        subst b
        unfold times
        rw [R.natural (smashDiagonal (obj Y)) (smashDiagonal (pointCW M))
          (terminal Y) (terminal Y) (terminal Y)
          (fun z _ _ hz => smashCongr (terminal Y) (terminal Y) (x := z) (y := z) hz)]
        exact S.mul _ _ _ _

open Finsupp (single single_add)
variable {s : ℕ} {m : Exp s} {W : Stage m} {x : Orient M E R} {T : Term M E W}
  (hp : Polynomial R x T) (f : BasedMap (obj Y).val (obj W).val)
  (hf : (terminal W).comp f = terminal Y)
  (hb : Diag (pointCW M) b)

abbrev gen (T : Term M E W) (i : Fin s) :=
  T (variableExp i) 2 0 (by simp [weight,variableExp,Pi.single_apply]) R.one

lemma prod_regrade {V : CW.{0}} {p q u : ℤ} (e : u = p+q) (a : E.H p V) (c : E.H q V) :
    HEq (R.prod (smashDiagonal V) e a c) (R.prod (smashDiagonal V) rfl a c) := by
  subst u
  rfl

lemma termHEq (T : Term M E W) {a d : Exp s} {q t u v : ℤ}
    {h : q = t + weight a} {k : u = v + weight d}
    {c : E.H t (pointCW M)} {e : E.H v (pointCW M)}
    (ha : a = d) (ht : t = v) (hc : HEq c e) : HEq (T a q t h c) (T d u v k e) := by
  subst d v q u
  rw [eq_of_heq hc]

include hp in
lemma stepTerm (a : Exp s) (l : Fin s) (i j : ℤ) (v : piece M E i)
    (h : 2*j = 2*i + weight a)
    (h' : 2*(j+1) = 2*i + weight (a+variableExp l)) :
    T (a+variableExp l) _ _ h' v =
    R.prod (smashDiagonal (obj W)) (mul_add 2 j 1) (T a _ _ h v) (gen (R := R) T l) := by
  obtain ⟨u,w,hu,hw,hm⟩ := hp.2.2.2.1
  have eu : u = smashDiagonal (obj W) := by ext z; exact hu z
  have ew : w = smashDiagonal (pointCW M) := by ext z; exact hw z
  subst u w
  have e := hm a (variableExp l) _ _ 2 0 h (by simp [weight,variableExp,Pi.single_apply]) v R.one
  have er : R.prod (smashDiagonal (pointCW M)) (show 2*i = 2*i+0 by omega) v R.one = v := by
    apply R.rightUnit
    rintro (z|z)
    · cases z; rfl
    · cases z; exact (Multiplicative.unitRight (pointCW M)).point_eq.symm
  have he := (prod_regrade (M := M) (R := R) (V := pointCW M) (show 2*i = 2*i+0 by omega)
    v R.one).symm.trans (heq_of_eq er)
  symm
  apply eq_of_heq
  refine (prod_regrade (M := M) (R := R) (V := obj W) (mul_add 2 j 1) _ _).trans
    ((heq_of_eq e).trans ?_)
  exact termHEq T rfl (add_zero _) he

def values (T : Term M E W) (l : Fin s) : B :=
  inc S 1 (E.pull 2 (X := obj Y) (Y := obj W) f (gen (R := R) T l))

lemma exponent_induction {p : (Fin s →₀ ℕ) → Prop} (d : Fin s →₀ ℕ)
    (hz : p 0) (hs : ∀ d l, p d → p (d + single l 1)) : p d := by
  induction d using Finsupp.induction₂ with
  | zero => exact hz
  | add_single l k d _ hne ih =>
    clear hne
    induction k with
    | zero => simpa
    | succ k hk => rw [single_add,← add_assoc]; exact hs _ _ hk

include hp hf in
lemma monomialValue (d : Fin s →₀ ℕ) (i j : ℤ) (v : piece M E i)
    (h : 2*j = 2*i + weight (fun l => d l)) :
    inc S j (E.pull _ (X := obj Y) (Y := obj W) f (T _ _ _ h v)) =
      scalarHom C S hb (base C i v) * d.prod (fun l k => values S f T l ^ k) := by
  induction d using exponent_induction generalizing j with
  | hz =>
    have eq : j = i := by simp [weight] at h; omega
    subst j
    rw [Finsupp.prod_zero_index,mul_one]
    change inc S i (E.pull _ (X := obj Y) (Y := obj W) f (T 0 _ _ _ v)) = scalars C S _
    rw [hp.1,scalars_base]
    have hh := E.composition (2*i) (X := obj Y) (Y := obj W) (Z := pointCW M) f (terminal W)
    rw [hf] at hh
    exact congrArg (inc S i) (DFunLike.congr_fun hh.symm v)
  | hs d l ih =>
    obtain ⟨j,rfl⟩ : ∃ k : ℤ, j = k+1 := ⟨j-1,by omega⟩
    have eq : (fun t => (d + single l 1 : Fin s →₀ ℕ) t) = (fun t => d t) + variableExp l := by
      funext t
      simp [variableExp,Pi.single_apply,Finsupp.single_apply,eq_comm]
    have hd : 2*j = 2*i + weight (fun t => d t) := by
      rw [eq] at h
      simp [weight,variableExp,Pi.single_apply,Finset.sum_add_distrib] at h ⊢
      omega
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun l k => values S f T l ^ k) (pow_zero _),pow_one,← mul_assoc,← ih j hd]
    have step := stepTerm hp (fun t => d t) l i j v hd (by rw [← eq]; exact h)
    have he : T (fun t => (d + single l 1 : Fin s →₀ ℕ) t) _ _ h v =
        R.prod (smashDiagonal (obj W)) (mul_add 2 j 1)
          (T _ _ _ hd v) (gen (R := R) T l) := by
      refine Eq.trans ?_ step
      exact eq_of_heq (termHEq T eq rfl HEq.rfl)
    rw [he,R.natural (smashDiagonal (obj Y)) (smashDiagonal (obj W)) f f f
      (fun z _ _ hz => smashCongr f f (x := z) (y := z) hz)]
    exact S.mul _ _ _ _

open MvPowerSeries
def index {s : ℕ} {m : Exp s} (a : Box m) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (powers a)

lemma index_inj : Function.Injective (index (m := m)) := by
  intro a c h
  exact funext fun i => Fin.ext (DFunLike.congr_fun h i)

/-- Evaluate using the discrete topology on a finite stage’s even cohomology. -/
def plug (φ : A →+* B) (v : Fin s → B) (F : PS s A) : B :=
  letI : UniformSpace A := ⊥
  letI : UniformSpace B := ⊥
  MvPowerSeries.eval₂ φ v F

lemma plug_subst (φ : A →+* B) (v : Fin r → B) (hv : ∀ i, IsNilpotent (v i))
    (g : Fin s → PS r A) (hg : ∀ i, (g i).constantCoeff = 0) (F : PS s A) :
    plug φ v (F.subst g) = plug φ (fun i => plug φ v (g i)) F := by
  let : UniformSpace A := ⊥
  let : UniformSpace B := ⊥
  let := φ.toAlgebra
  have he : HasEval v := ⟨fun i => (hv i).isTopologicallyNilpotent,by simp⟩
  have hs : HasSubst g := hasSubst_of_constantCoeff_nilpotent (fun i => by rw [hg]; exact IsNilpotent.zero)
  exact eval₂_subst hs he F

include C hp hf hb in
lemma outside (d : Fin s →₀ ℕ) (hd : ¬ (fun l => d l) ≤ m) :
    d.prod (fun l k => values S f T l ^ k) = 0 := by
  have h := monomialValue C S hp f hf hb d 0 (∑ i, (d i : ℤ)) R.one (by simp [weight])
  rw [hp.2.2.1 _ hd,AddMonoidHom.zero_apply,map_zero,map_zero,
    show base C 0 R.one = 1 from C.unit,map_one,one_mul] at h
  exact h.symm

include C hp hf hb in
lemma nil (l : Fin s) : IsNilpotent (values S f T l) := by
  have h : ¬ (fun t => (single l (m l + 1) : Fin s →₀ ℕ) t) ≤ m := by
    intro h
    simpa using h l
  have hh := outside C S hp f hf hb _ h
  rw [Finsupp.prod_single_index (h := fun l k => values S f T l ^ k) (pow_zero _)] at hh
  exact ⟨m l+1,hh⟩

include hp hf in
lemma plug_sum (F : PS s A) : plug (scalarHom C S hb) (values S f T) F =
    ∑ a : Box m, scalarHom C S hb (F.coeff (index a)) *
      (index a).prod (fun l k => values S f T l ^ k) := by
  let : UniformSpace A := ⊥
  let : UniformSpace B := ⊥
  have he : HasEval (values S f T) :=
    ⟨fun i => (nil C S hp f hf hb i).isTopologicallyNilpotent,by simp⟩
  let e : Box m ↪ (Fin s →₀ ℕ) := ⟨index,index_inj⟩
  unfold plug
  rw [eval₂_eq_tsum (show Continuous (scalarHom C S hb) from continuous_of_discreteTopology) he,
    tsum_eq_sum (s := Finset.univ.map e),Finset.sum_map]
  · rfl
  · intro d hd
    rw [outside C S hp f hf hb d,mul_zero]
    intro h
    exact hd (Finset.mem_map.mpr ⟨fun i => ⟨d i,Nat.lt_succ_of_le (h i)⟩,Finset.mem_univ _,
      Finsupp.ext fun _ => rfl⟩)

include hp hf in
lemma plug_encode (c : Series M E s 2) :
    plug (scalarHom C S hb) (values S f T) (encode C c) =
      inc S 1 (E.pull 2 (X := obj Y) (Y := obj W) f (evaluate T 2 (cut c))) := by
  rw [plug_sum C S hp f hf hb]
  simp only [evaluate,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  let k : ℤ := 1 - ∑ i, (powers a i : ℤ)
  have h : 2 - weight (powers a) = 2*k := by unfold weight; dsimp [k]; omega
  let v : piece M E k :=
    cast (congrArg (fun n => ↥(E.H n (pointCW M))) h) (c (powers a))
  change scalarHom C S hb (base C k v) * _ = _
  rw [← monomialValue C S hp f hf hb (index a) k 1 v
    (by change 2*1 = 2*k + weight (powers a); omega)]
  exact congrArg (inc S 1) (congrArg (E.pull 2 (X := obj Y) (Y := obj W) f)
    (term_cast T (powers a) 2 _ _ _ _ _ h))

end TestRing

section Extract
variable {n : Exp r} {Y : Stage n} {A B : Type} [CommRing A] [CommRing B]
  {b : Test (pointCW M) (pointCW M) (pointCW M)}
  (C : Coefs R A b) (S : StageRing (M := M) R Y B)
  {x : Orient M E R} {T : Term M E Y} (hp : Polynomial R x T)
  (hb : Diag (pointCW M) b)

def shiftCoeff (M : ProjectiveModel) (E : Theory.{0}) {p q : ℤ} (e : p = q) :
    E.H p (pointCW M) →+ E.H q (pointCW M) := by
  subst q
  exact AddMonoidHom.id _

lemma shift_heq (M : ProjectiveModel) (E : Theory.{0}) {p q : ℤ} (e : p = q) (v : E.H p (pointCW M)) :
    HEq v (shiftCoeff M E e v) := by subst q; rfl

lemma shiftCoeff_inv {p q : ℤ} (e : p = q) (c : E.H p (pointCW M)) :
    shiftCoeff M E e.symm (shiftCoeff M E e c) = c := by subst q; rfl

def unpackCoeff (hp : Polynomial R x T) (j : ℤ) :
    EV Y E j ≃+ Coeff M E n (2*j) :=
  (AddEquiv.ofBijective (FinitePowers.evalHom T _) (hp.2.2.2.2 _)).symm

def offset (j : ℤ) (a : Box n) := j - ∑ i, (powers a i : ℤ)

lemma offset_eq (j : ℤ) (a : Box n) : 2*j - weight (powers a) = 2 * offset j a := by
  unfold weight offset
  omega

def extractAt (hp : Polynomial R x T) (a : Box n) (j : ℤ) : EV Y E j →+ A :=
  (base C (offset j a)).comp ((shiftCoeff M E (offset_eq j a)).comp
    ((Pi.evalAddMonoidHom (fun u : Box n => ↥(E.H (2*j-weight (powers u)) (pointCW M))) a).comp
      (unpackCoeff hp j).toAddMonoidHom))

def extract (hp : Polynomial R x T) (a : Box n) : B →+ A :=
  (DirectSum.toAddMonoid (extractAt C hp a)).comp S.iso.symm.toAddMonoidHom

lemma unpack_term (a : Box n) (j : ℤ) (v : E.H (2*j - weight (powers a)) (pointCW M)) :
    unpackCoeff hp j (T (powers a) (2*j) _ (sub_add_cancel _ _).symm v) = Pi.single a v := by
  apply (unpackCoeff hp j).symm.injective
  rw [AddEquiv.symm_apply_apply]
  change _ = evaluate T _ _
  unfold evaluate
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same]
  · intro l _ hl
    rw [Pi.single_eq_of_ne hl,map_zero]
  · simp

lemma extract_term (a c : Box n) (j : ℤ) (v : E.H (2*j - weight (powers c)) (pointCW M)) :
    extract C S hp a (inc S j (T (powers c) (2*j) _ (sub_add_cancel _ _).symm v)) =
      if a = c then base C (offset j c) (shiftCoeff M E (offset_eq j c) v) else 0 := by
  simp only [extract,inc,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply,DirectSum.toAddMonoid_of]
  change base C _ (shiftCoeff M E _ ((unpackCoeff hp j _) a)) = _
  rw [unpack_term]
  split
  · subst c
    rw [Pi.single_eq_same]
    rfl
  next h => rw [Pi.single_eq_of_ne h,map_zero,map_zero]

lemma extract_monomial (a c : Box n) (z : A) :
    extract C S hp a (scalarHom C S hb z *
      (index c).prod (fun l k => values S (.id _) T l ^ k)) =
      if a = c then z else 0 := by
  induction z using base_induction C with
  | hz => simp
  | ha u v hu hv => rw [map_add,add_mul,map_add,hu,hv]; split <;> simp
  | hb i v =>
    let j := i + ∑ l, (powers c l : ℤ)
    have eq : i = offset j c := by simp [offset,j]
    generalize j = j' at eq
    subst i
    have hh : 2*j' = 2 * offset j' c + weight (fun l => index c l) := by
      change 2*j' = 2 * offset j' c + weight (powers c)
      have := offset_eq j' c
      omega
    rw [← monomialValue C S hp (.id _) rfl hb (index c) _ j' v hh,E.identity,
      AddMonoidHom.id_apply]
    have h := offset_eq j' c
    have ht : T _ _ _ hh v = T (powers c) (2*j') _ (sub_add_cancel _ _).symm
        (shiftCoeff M E h.symm v) := by
      refine eq_of_heq (termHEq T rfl h.symm ?_)
      exact shift_heq M E h.symm v
    rw [ht,extract_term,shiftCoeff_inv]

/-- An arbitrary power series can be evaluated at the nilpotent generators.
Each coefficient inside the box can be read back in the full even ring. -/
lemma extract_plug (a : Box n) (F : PS r A) :
    extract C S hp a (plug (scalarHom C S hb) (values S (.id _) T) F) =
      F.coeff (index a) := by
  rw [plug_sum C S hp (.id _) rfl hb,map_sum]
  simp only [extract_monomial]
  simp
end Extract

section Substitution
open Coordinate (embed stageCompact coverCompact embed_inj)
open FinitePowers (terminal)
variable {s : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {b : Test (pointCW M) (pointCW M) (pointCW M)}
  (C : Coefs R A b) (hb : Diag (pointCW M) b)
  {Z : ProductSpace r} {Y : ProductSpace s} {x y : Orient M E R}
  (D : Chart R x Z) (G : Chart R y Y) {k t : ℕ}
  (S : StageRing (M := M) R (D.Y (bound r k)) B)

/-- A map on a compact stage lands in a single finite box of the target. -/
lemma factor [CWStructure Y.X] (g : C(Z.X,Y.X)) (k : ℕ) :
    ∃ (t : ℕ) (f : BasedMap (stageObj D.Y k).val (stageObj G.Y t).val),
      (terminal (G.Y (bound s t))).comp f = terminal (D.Y (bound r k)) ∧
      ∀ u : C(Y.X,P), ((basedClass M Y u).comp (G.j t)).comp f =
        (basedClass M Z (u.comp g)).comp (D.j k) := by
  let := stageCompact D.Y k
  let p := g.comp (embed Z D.Y k)
  obtain ⟨t,h⟩ := coverCompact Y G.Y _ (isCompact_range p.continuous)
  choose a ha using fun w => h (Set.mem_range_self (f := p) w)
  let := stageCompact G.Y t
  have he := (embed Y G.Y t).continuous.isClosedEmbedding (embed_inj Y G.Y t)
  have ac : Continuous a := he.isEmbedding.isInducing.continuous_iff.mpr
    (p.continuous.congr fun w => (ha w).symm)
  let f := TheoriesSpec.plusMap (A := TopCat.of (D.Y (bound r k)).X.X)
    (X := TopCat.of (G.Y (bound s t)).X.X) ⟨a,ac⟩
  refine ⟨t,f,?_,?_⟩
  · ext w
    cases w <;> rfl
  intro u
  ext w
  cases w with
  | inl w =>
    change basedClass M Y u (G.j t (.inl (a w))) =
      basedClass M Z (u.comp g) (D.j k (.inl w))
    erw [G.atStage,D.atStage]
    exact congrArg u (ha w)
  | inr w =>
    cases w
    exact (((basedClass M Y u).comp (G.j t)).comp f).point_eq.trans
      ((basedClass M Z (u.comp g)).comp (D.j k)).point_eq.symm

lemma plug_class (f : BasedMap (stageObj D.Y k).val (stageObj G.Y t).val)
    (hf : (terminal (G.Y (bound s t))).comp f = terminal (D.Y (bound r k)))
    (u : C(Y.X,P)) (z : Orient M E R) :
    plug (scalarHom C S hb) (values S f (G.T (bound s t))) (expansion C G u z) =
      inc S 1 (E.pull 2 (X := stageObj D.Y k) (Y := infiniteCW M)
        (((basedClass M Y u).comp (G.j t)).comp f) z.val) := by
  unfold expansion
  rw [plug_encode C S (G.poly _) f hf hb,← G.restrict,G.eval.apply_symm_apply,
    E.composition,E.composition]
  rfl

lemma plug_id (u : C(Z.X,P)) (z : Orient M E R) :
    plug (scalarHom C S hb) (values S (.id _) (D.T (bound r k))) (expansion C D u z) =
      inc S 1 (E.pull 2 (X := stageObj D.Y k) (Y := infiniteCW M)
        ((basedClass M Z u).comp (D.j k)) z.val) :=
  plug_class C hb D D S (.id _) rfl u z

variable {L : JointTopology.VBundle ℂ P} (O : Operations L)
include O hb in
lemma substitution (hc : CommutativeProducts (M := M) R)
    [CWStructure Z.X] [CWStructure Y.X] (u : C(Y.X,P)) (z : Orient M E R)
    (g : Fin s → C(Z.X,P)) :
    (expansion C G u z).subst (fun i => expansion C D (g i) y) =
      expansion C D (u.comp (tuple Z Y g)) z := by
  ext d
  let k := Finset.univ.sup (fun i => d i)
  let a : Box (bound r k) := fun i => ⟨d i,Nat.lt_succ_of_le
    (Finset.le_sup (f := fun j => d j) (Finset.mem_univ i))⟩
  have ed : d = index a := Finsupp.ext fun _ => rfl
  obtain ⟨B,inst,⟨S⟩⟩ := stage_ring hc (D.Y (bound r k))
  let := inst
  rw [ed,← extract_plug C S (D.poly _) hb a,← extract_plug C S (D.poly _) hb a]
  obtain ⟨t,f,hf,he⟩ := factor D G (tuple Z Y g) k
  have hval : (fun i => plug (scalarHom C S hb) (values S (.id _) (D.T (bound r k)))
      (expansion C D (g i) y)) = values S f (G.T (bound s t)) := by
    funext i
    rw [plug_id C hb D S]
    have h := he (projection Y i)
    rw [project_tuple] at h
    rw [← h,E.composition]
    exact congrArg (inc S 1) (congrArg
      (E.pull 2 (X := stageObj D.Y k) (Y := stageObj G.Y t) f) (projection_map G t i))
  rw [plug_subst _ _ (nil C S (D.poly _) (.id _) rfl hb) _ (fun i => constant C O D (g i) y),
    hval,plug_class C hb D G S f hf,he,plug_id C hb D S]
end Substitution

/-- The tensor product law for every normalized orientation of the theory. -/
theorem tensorLaw : TensorSpec.tensorLaw := by
  intro M E rep R hc
  let b := smashDiagonal (pointCW M)
  have hb : Diag (pointCW M) b := fun _ => rfl
  obtain ⟨A,inst,⟨C⟩⟩ := coefficients hc b hb
  let := inst
  obtain ⟨T,ht,h,⟨O⟩⟩ := operations
  obtain ⟨U,⟨cu⟩⟩ := Coordinate.products 1
  obtain ⟨V,⟨cv⟩⟩ := Coordinate.products 2
  obtain ⟨W,⟨cw⟩⟩ := Coordinate.products 3
  let := cu
  let := cv
  let := cw
  obtain ⟨m,hm⟩ := (O.tensor V).1
  refine ⟨b,hb,A,inst,C,T,ht,h,U,V,⟨cu⟩,⟨cv⟩,⟨m,hm⟩,(O.dual U).1,?_⟩
  let D := fun x => (charts rep hc x U (by decide) (by decide)).some
  let B := fun x => (charts rep hc x V (by decide) (by decide)).some
  let J := fun x => (charts rep hc x W (by decide) (by decide)).some
  have H : Nonempty (Atlas R C O U V W) := by
    refine ⟨⟨D,B,J,?_,?_,?_,?_,?_,?_⟩⟩
    · intro s Z _ x G
      exact constant C O G
    · intro s Z _ x G
      exact equal C O G
    · intro s Z _ x G
      let : Nonempty Z.X := ⟨Z.chart.symm fun _ => (infiniteCW M).val.point⟩
      exact zero C O G
    · intro s Z _ x G
      exact proj C G
    · intro x y
      exact strict C (D x) y
    · intro r s Y Z _ _ x y F G
      exact substitution C hb F G O hc
  exact H.some.laws hm

end IndexGeometry.TOP05.TensorLaw
