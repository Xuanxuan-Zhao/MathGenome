import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BInduced
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameMatrixModels
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFormRules
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Bundles.Induced
open SmoothManifolds ModelData FormData FormRules
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open private W FormRules.deriv FormRules.assoc from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFormRules
set_option maxHeartbeats 800000
universe u v
variable {n d k l r : ℕ} {M G : Type u} [TopologicalSpace M]
  [TopologicalSpace G] [Group G] {S : Manifold n .euclidean M}
  {L : Manifold d .euclidean G} {H : LieStructure L}
  {I J : Type} [Fintype I] [Fintype J]

private theorem shift_twice {a b c : ℕ} (h : a = b) (g : b = c)
    (x : smoothFormValue S a) : shift g (shift h x) = shift (h.trans g) x := by
  subst b c
  rfl

private theorem d_shift {a b : ℕ} (h : a = b) (x : smoothFormValue S a) :
    exteriorDerivativeValue S b (shift h x) =
      shift (congrArg (· + 1) h) (exteriorDerivativeValue S a x) := by
  subst b
  rfl

private theorem w_shift {a b : ℕ} (h : a = b) (x : smoothFormValue S l)
    (y : smoothFormValue S a) : W S l b x (shift h y) =
      shift (congrArg (l + ·) h) (W S l a x y) := by
  subst b
  rfl

private theorem w_assoc (x : smoothFormValue S l) (y : smoothFormValue S r)
    (z : smoothFormValue S k) :
    W S l _ x (W S r k y z) =
      shift (Nat.add_assoc l r k) (W S _ k (W S l r x y) z) :=
  FormRules.assoc x y z

private theorem asW (x : smoothFormValue S l) (y : smoothFormValue S k) :
    wedgeValue x y = W S l k x y := rfl

/- Act on column forms, keeping the matrix on the left through all degree shifts. -/
private theorem composeAct (A : Mat S I l) (B : Mat S I r) (s : I → smoothFormValue S k)
    (i : I) (h : k+r+l = k+(l+r)) :
    shift h (act A (act B s) i) = act (matrixWedgeValue A B) s i := by
  simp only [act, matrixWedgeValue, Matrix.of_apply, asW, map_sum, LinearMap.sum_apply,
    w_shift, w_assoc, shift_twice]
  rw [Finset.sum_comm]

private theorem act_add (A B : Mat S I l) (s : I → smoothFormValue S k) (i : I) :
    act (A+B) s i = act A s i + act B s i := by
  simp only [act, Matrix.add_apply, asW, map_add, LinearMap.add_apply, Finset.sum_add_distrib]

private theorem act_D (A : Mat S I l) (B : Mat S I 1) (s : I → smoothFormValue S k) (i : I) :
    act A (D B s) i = act A (fun j => exteriorDerivativeValue S k (s j)) i +
      act A (act B s) i := by
  simp only [act, D, asW, map_add, Finset.sum_add_distrib]

private theorem d_act (A : Mat S I l) (s : I → smoothFormValue S k) (i : I) :
    exteriorDerivativeValue S _ (act A s i) = act (md A) s i +
      (-1 : ℝ)^l • shift (by omega : k+1+l = k+l+1)
        (act A (fun j => exteriorDerivativeValue S k (s j)) i) := by
  simp only [act, md, Matrix.of_apply, map_sum, d_shift, FormRules.deriv, map_add, map_smul,
    shift_twice, Finset.sum_add_distrib, Finset.smul_sum]

private theorem cancelTerms {V : Type u} [AddCommGroup V] (a b c : V) :
    a + -b + (b + c) = a + c := by abel

private theorem permuteTerms {V : Type u} [AddCommGroup V] (a b c : V) :
    a + b + c = b + (a + c) := by abel

theorem square : squareType.{u} := by
  intro n k M _ S I _ A s
  funext i
  have h : act A (act A s) i = act (matrixWedgeValue A A) s i :=
    composeAct A A s i rfl
  have dd : exteriorDerivativeValue S (k+1) (exteriorDerivativeValue S k (s i)) = 0 :=
    Specs.Geo06.DeRhamComplex.square (canonicalCalculusValue S).val k (s i)
  rw [D, act_D, D, map_add, dd,
    zero_add, d_act, h, F, act_add, pow_one, show ∀ z : smoothFormValue S (k+2), (-1:ℝ) • z = -z from fun z => neg_one_smul ℝ z]
  exact cancelTerms (V := smoothFormValue S (k+2)) _ _ _

theorem gauge : gaugeType.{u} := by
  intro n k M _ S I _ A B Q h s
  funext i
  have e : act A (act Q s) i = act (matrixWedgeValue A Q) s i := composeAct A Q s i rfl
  have f : act Q (act B s) i = act (matrixWedgeValue Q B) s i := composeAct Q B s i rfl
  unfold Gauge at h
  rw [D, d_act, act_D, e, f, ← h, act_add, pow_zero, one_smul]
  exact permuteTerms (V := smoothFormValue S (k+1)) _ _ _

private theorem leftZero (x : smoothFormValue S k) :
    wedgeValue (0 : smoothFormValue S l) x = 0 := by
  rw [asW, map_zero]
  rfl

private theorem rightZero (x : smoothFormValue S k) :
    wedgeValue x (0 : smoothFormValue S l) = 0 := by
  rw [asW, map_zero]

private theorem block_mul (A : Mat S I k) (B : Mat S J k) (C : Mat S I l) (E : Mat S J l) :
    matrixWedgeValue (block A B) (block C E) =
      block (matrixWedgeValue A C) (matrixWedgeValue B E) := by
  ext i j : 1
  cases i <;> cases j <;>
    simp [block, matrixWedgeValue, Fintype.sum_sum_type, leftZero, rightZero]

private theorem block_md (A : Mat S I k) (B : Mat S J k) :
    md (block A B) = block (md A) (md B) := by
  ext i j : 1
  cases i <;> cases j <;> simp [block, md]

private theorem block_add (A C : Mat S I k) (B E : Mat S J k) :
    block A B + block C E = block (A+C) (B+E) := by
  ext i j : 1
  cases i <;> cases j <;> simp [block]

theorem sum : sumType.{u} := by
  intro n k M _ S I J _ _ A B s t
  refine ⟨?_, ?_, ?_⟩
  · funext i
    cases i <;> simp [D, act, block, Fintype.sum_sum_type, leftZero]
  · rw [F, block_md, block_mul, block_add]
    rfl
  · intro C E Q R h g
    unfold Gauge at *
    rw [block_md, block_mul, block_mul, block_add, h, g]

theorem complex : complexType.{u} := by
  intro n k M _ S I _ A s t
  refine ⟨(sum A A s t).1, (sum A A s t).2.1, ?_⟩
  rw [(sum A A (-t) s).1]
  have h : D A (-t) = -(D A t) := by
    funext i
    have neg (x : smoothFormValue S k) : -x = (-1:ℝ) • x := (neg_one_smul ℝ x).symm
    have neg' (x : smoothFormValue S (k+1)) : -x = (-1:ℝ) • x := (neg_one_smul ℝ x).symm
    simp only [D, act, Pi.neg_apply, asW, neg, neg', map_smul, smul_add, Finset.smul_sum]
  rw [h]

private theorem dr_coord (R : Rep L r) (v : PrincipalLieAlgebra L) (i j : Fin r) :
    dr R v i j = ∑ t, principalLieCoordinates L v t * dr R (lieBasisVector L t) i j := by
  let E := principalLieCoordinates L
  have he : (∑ p, E v p • lieBasisVector L p) = v := by
    apply E.injective
    simp only [map_sum, map_smul, lieBasisVector, E, LinearEquiv.apply_symm_apply]
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  let f := (AlternatingMap.ofSubsingleton ℝ (TangentData.TangentSpace L 1) ℝ (0 : Fin 1)).symm
    (ExteriorData.evaluate (TangentData.TangentSpace L 1) 1 ((md R.entries i j).val 1))
  change f v = ∑ t, E v t * f (lieBasisVector L t)
  conv => lhs; rw [← he, map_sum]
  simp only [map_smul, smul_eq_mul]

/- The graded commutator of a matrix one-form with itself is twice its square. -/
theorem curvature_of_bracket (H : LieStructure L) (R : Rep L r)
    (hb : ∀ x y, dr R (principalLieBracket H x y) = dr R x * dr R y - dr R y * dr R x)
    (A : LieForm S L 1) : F (induced R A) = induced R (localCurvature H A) := by
  let X := fun t => dr R (lieBasisVector L t)
  ext i j : 1
  have h := (FormRules.matrix S X X A A i j).2
  have hh : gradedCommutatorValue (induced R A) (induced R A) i j =
      ∑ p, ∑ q, dr R (principalLieBracket H (lieBasisVector L p) (lieBasisVector L q)) i j •
        wedgeValue (A p) (A q) := by
    simp only [hb]
    exact h
  have he : gradedCommutatorValue (induced R A) (induced R A) i j =
      matrixWedgeValue (induced R A) (induced R A) i j +
      matrixWedgeValue (induced R A) (induced R A) i j := by
    unfold gradedCommutatorValue
    simp
    rw [show ∀ z : smoothFormValue S 2, (-1:ℝ) • z = -z from fun z => neg_one_smul ℝ z]
    exact sub_neg_eq_add (matrixWedgeValue (induced R A) (induced R A) i j) _
  rw [he] at hh
  have hhalf := congrArg (fun a : smoothFormValue S 2 => (1/2 : ℝ) • a) hh
  rw [← two_smul ℝ, smul_smul, show (1/2:ℝ)*2 = 1 by norm_num, one_smul] at hhalf
  rw [F, Matrix.add_apply, hhalf]
  simp only [md, induced, matrixExpand, Matrix.of_apply, localCurvature, map_sum, map_smul,
    smul_add, Finset.sum_add_distrib]
  congr 1
  simp only [formBracket, dr_coord R (principalLieBracket H _ _), Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type']
  conv => rhs; arg 2; ext; rw [← Fintype.sum_prod_type']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro pq _
  congr 1
  ring

open TangentData LieBrackets LieBracketData VectorFieldData

private def entry (R : Rep L r) (i j : Fin r) : TangentData.GlobalSmooth L :=
  ⟨fun x => val₀ R.entries x i j, Algebra.subset_adjoin
    ((Geo06.DifferentialForms.scalar_smooth (cotangentValue L) (formBundleValue L 0)
      (R.entries i j).val).mp
      (((canonicalCalculusValue L).val.mem_forms _ _).mp (R.entries i j).property))⟩

private theorem de_entry (R : Rep L r) (g : G) (v : TangentData.TangentSpace L g) (i j : Fin r) :
    val₁ (md R.entries) g v i j = v.val (globalToGerm L g (entry R i j)) := by
  let f := entry R i j
  have hf := (mem_globalSmoothAlgebra_iff L _).mp f.property
  have hx : (R.entries i j).val = FormPullbackData.scalarField L f.val := by
    funext p
    exact ((exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TangentData.TangentSpace L p))).symm_apply_apply
      ((R.entries i j).val p)).symm
  have he := (canonicalCalculusValue L).val.axioms.function_rule f.val hf g
  rw [← hx] at he
  change ExteriorData.evaluate (TangentData.TangentSpace L g) 1 ((exteriorDerivativeValue L 0 (R.entries i j)).val g)
    (fun _ => v) = _
  rw [CartanResults.evaluate_degree_one]
  rw [show (exteriorDerivativeValue L 0 (R.entries i j)).val g =
    (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TangentData.TangentSpace L g))).symm
      (CovectorData.dFunction L f.val hf g) from he, LinearEquiv.apply_symm_apply]
  rfl

private theorem dr_entry (R : Rep L r) (v : PrincipalLieAlgebra L) (i j : Fin r) :
    dr R v i j = v.val (globalToGerm L 1 (entry R i j)) := de_entry R 1 v i j

/- A left-invariant field acts on the matrix of the representation by right
   multiplication by its value differentiated at the identity. -/
private theorem dr_bracket (H : LieStructure L) (R : Rep L r) (x y : PrincipalLieAlgebra L) :
    dr R (principalLieBracket H x y) = dr R x * dr R y - dr R y * dr R x := by
  let T := (cotangentValue L).tangent
  let e := (leftInvariant_correspondence L T H).choose
  have he : LeftInvariantEquivalence e := (leftInvariant_correspondence L T H).choose_spec
  let b := (bracket_exists L T).exists.choose
  have hb : BracketOperation b := (bracket_exists L T).exists.choose_spec
  have atOne (z : PrincipalLieAlgebra L) : (e z).val.val 1 = z :=
    (he.1 (e z)).symm.trans (e.symm_apply_apply z)
  have diff (z : PrincipalLieAlgebra L) (D : RealDerivation L) (hD : Represents (e z).val D)
      (i j : Fin r) : D (entry R i j) = ∑ t, dr R z t j • entry R i t := by
    apply Subtype.ext
    funext p
    rw [← represents_eval hD]
    let k : TangentData.GlobalSmooth L := ∑ t, val₀ R.entries p i t • entry R t j
    have h : ((e z).val.val (p*1)).val (globalToGerm L (p*1) (entry R i j)) =
        z.val (globalToGerm L 1 k) := by
      obtain ⟨D',hD',_⟩ := differential_exists L L (fun g => p*g) (left_translation_smooth H p) 1
      rw [← (e z).property p 1 D' hD', atOne]
      apply hD' z _ _ (entry R i j).val rfl
      apply congrArg Filter.Germ.ofFun
      funext g
      change val₀ R.entries (p*g) i j = k.val g
      rw [R.mul, Matrix.mul_apply]
      simp [k, entry, Finset.sum_apply]
    rw [mul_one] at h
    rw [h]
    simp only [k, map_sum, map_smul, smul_eq_mul, ← dr_entry]
    simp [entry, Finset.sum_apply, mul_comm]
  obtain ⟨D,hD⟩ := field_has_representative VectorFields.correspondence (e x).val
  obtain ⟨E,hE⟩ := field_has_representative VectorFields.correspondence (e y).val
  ext i j : 1
  rw [dr_entry]
  refine (represents_eval (hb _ _ D E hD hE) 1 (entry R i j)).trans ?_
  change (D (E (entry R i j))).val 1 - (E (D (entry R i j))).val 1 = _
  rw [diff y E hE, diff x D hD, map_sum, map_sum]
  have atId (z : PrincipalLieAlgebra L) (D : RealDerivation L) (hD : Represents (e z).val D)
      (i j : Fin r) : (D (entry R i j)).val 1 = dr R z i j := by
    rw [← represents_eval hD, atOne, dr_entry]
  simp [map_smul, Finset.sum_apply, atId x D hD, atId y E hE, Matrix.mul_apply, mul_comm]

theorem curvature : curvatureType.{u} := by
  intro n d r M G _ _ _ S L H R A
  exact curvature_of_bracket H R (dr_bracket H R) A

open ConnectionCharts
local notation "TS" => TangentData.TangentSpace
variable {m : ℕ} {N : Type u} [TopologicalSpace N] {T : Manifold m .euclidean N}

private def atVec (x : M) (v : TS S x) : smoothFormValue S 1 →ₗ[ℝ] ℝ where
  toFun a := ExteriorData.evaluate (TS S x) 1 (a.val x) (fun _ => v)
  map_add' a b := by
    change ExteriorData.evaluate (TS S x) 1 (a.val x + b.val x) _ = _
    rw [map_add]
    rfl
  map_smul' c a := by
    change ExteriorData.evaluate (TS S x) 1 (c • a.val x) _ = _
    rw [map_smul]
    rfl

private theorem induced_ev (R : Rep L r) (A : LieForm S L 1) (x : M) (v : TS S x) :
    val₁ (induced R A) x v = dr R (ev A x v) := by
  ext i j : 1
  change atVec x v (∑ t, dr R (lieBasisVector L t) i j • A t) = _
  rw [dr_coord R (ev A x v), map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul, smul_eq_mul, mul_comm, ev, LinearMap.comp_apply]
  change _ = principalLieCoordinates L ((principalLieCoordinates L).symm _) t * _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem pull_one {f : M → N} (hf : IsSmooth S T f) (A : Mat T I 1)
    (x : M) (v : TS S x) :
    val₁ (pull f hf A) x v = val₁ A (f x) (differential S T f hf x v) := by
  ext i j : 1
  exact FormPullbackResults.pullback_apply S T f (differential S T f hf) 1
    (A i j).val x (fun _ => v)

private theorem pull_zero {f : M → N} (hf : IsSmooth S T f) (A : Mat T I 0) (x : M) :
    val₀ (pull f hf A) x = val₀ A (f x) := by
  ext i j : 1
  let a := fun y => val₀ A y i j
  have h : (A i j).val = FormPullbackData.scalarField T a := by
    funext y
    exact ((exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TS T y))).symm_apply_apply
      ((A i j).val y)).symm
  have e := FormPullbackResults.pullback_zero S T f (differential S T f hf) a
  rw [← h] at e
  change exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TS S x))
    (FormPullbackData.pullbackField S T f (differential S T f hf) (A i j).val x) = _
  rw [e]
  exact (exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TS S x))).apply_symm_apply _

private theorem md_pull {f : M → N} (hf : IsSmooth S T f) (A : Mat T I 0) :
    md (pull f hf A) = pull f hf (md A) := by
  ext i j : 1
  exact ((Geo06.DeRhamComplex.pullback (canonicalCalculusValue S)
      (canonicalCalculusValue T) f hf).comm 0 (A i j)).symm

private theorem scalar_act (x : M) (v : TS S x) (f : smoothFormValue S 0)
    (a : smoothFormValue S 1) :
    atVec x v (wedgeValue f a) =
      exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TS S x)) (f.val x) * atVec x v a := by
  let e := exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TS S x))
  have hw : (wedgeValue f a).val x = e (f.val x) • a.val x := by
    apply Subtype.ext
    change (f.val x).val * (a.val x).val = (e (f.val x)) • (a.val x).val
    conv_lhs => rw [← e.symm_apply_apply (f.val x)]
    simp only [e, exteriorPower.zeroEquiv_symm_apply, Submodule.coe_smul]
    change (_ • ExteriorAlgebra.ιMulti ℝ 0 _) * _ = _
    rw [ExteriorAlgebra.ιMulti_zero_apply, smul_mul_assoc, one_mul]
  change ExteriorData.evaluate (TS S x) 1 ((wedgeValue f a).val x) (fun _ => v) = _
  rw [hw, map_smul]
  rfl

open private FormRules.swap from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFormRules
private theorem gauge_of_val (A B : Mat S I 1) (Q : Mat S I 0)
    (h : ∀ x v, val₁ (md Q) x v + val₁ A x v * val₀ Q x = val₀ Q x * val₁ B x v) :
    Gauge A B Q := by
  unfold Gauge
  ext i j : 1
  apply Subtype.ext
  funext x
  apply (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TS S x))).injective
  apply LinearMap.ext
  intro v
  suffices atVec x v ((md Q + matrixWedgeValue A Q) i j) =
      atVec x v (matrixWedgeValue Q B i j) by
    simpa only [atVec, LinearMap.coe_mk, AddHom.coe_mk, CartanResults.evaluate_degree_one] using this
  have flip (a : smoothFormValue S 1) (f : smoothFormValue S 0) :
      atVec x v (wedgeValue a f) =
        atVec x v a * exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TS S x)) (f.val x) := by
    have e : wedgeValue a f = wedgeValue f a := by
      rw [FormRules.swap, Nat.mul_zero, pow_zero, one_smul]
      rfl
    rw [e, scalar_act, mul_comm]
  simp only [Matrix.add_apply, matrixWedgeValue, Matrix.of_apply, map_add, map_sum, flip, scalar_act]
  exact congrArg (fun C : Matrix I I ℝ => C i j) (h x v)
open ConnectionCharts
open private castTangent smooth_conjugation from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal

private theorem cast_eval (f : TangentData.GlobalSmooth L) {a b : G} (h : a = b)
    (v : TangentData.TangentSpace L a) :
    (castTangent (T := L) h v).val (globalToGerm L b f) = v.val (globalToGerm L a f) := by
  subst b
  rfl

private theorem dr_ad (H : LieStructure L) (R : Rep L r) (g : G) (v : PrincipalLieAlgebra L) :
    dr R (principalAdjoint H g v) =
      val₀ R.entries g * dr R v * val₀ R.entries g⁻¹ := by
  ext i j : 1
  rw [dr_entry, principalAdjoint, LinearMap.comp_apply, cast_eval]
  let k : TangentData.GlobalSmooth L := ∑ t, ∑ s, (val₀ R.entries g i s * val₀ R.entries g⁻¹ t j) • entry R s t
  have hk : (entry R i j).val ∘ (fun x => g*x*g⁻¹) = k.val := by
    funext x
    change val₀ R.entries (g*x*g⁻¹) i j = k.val x
    rw [R.mul, R.mul]
    simp [k, entry, Matrix.mul_apply, Finset.mul_sum, Finset.sum_apply, mul_assoc, mul_comm,
      mul_left_comm]
  rw [differential_spec L L _ (smooth_conjugation H g) 1 v _ (globalToGerm L 1 k)
    (entry R i j).val rfl (congrArg Filter.Germ.ofFun hk)]
  simp only [k, map_sum, map_smul, smul_eq_mul, ← dr_entry, Matrix.mul_apply, Finset.sum_mul]
  simp only [mul_assoc, mul_comm, mul_left_comm]

private theorem dr_theta (H : LieStructure L) (R : Rep L r) (g : G)
    (v : TangentData.TangentSpace L g) :
    dr R (theta H g v) = val₀ R.entries g⁻¹ * val₁ (md R.entries) g v := by
  have aux {x y : G} (h : x = y) :
      Eq.rec (motive := fun z _ => TangentData.TangentSpace L x →ₗ[ℝ]
        TangentData.TangentSpace L z) LinearMap.id h = castTangent (T := L) h := by
    cases h
    rfl
  ext i j : 1
  rw [dr_entry, theta, aux, LinearMap.comp_apply, cast_eval]
  let k : TangentData.GlobalSmooth L := ∑ t, val₀ R.entries g⁻¹ i t • entry R t j
  have hk : (entry R i j).val ∘ (fun x => g⁻¹*x) = k.val := by
    funext x
    change val₀ R.entries (g⁻¹*x) i j = k.val x
    rw [R.mul]
    simp [k, entry, Matrix.mul_apply, Finset.sum_apply]
  rw [differential_spec L L _ (left_translation_smooth H g⁻¹) g v _ (globalToGerm L g k)
    (entry R i j).val rfl (congrArg Filter.Germ.ofFun hk)]
  simp only [k, map_sum, map_smul, smul_eq_mul, ← de_entry, Matrix.mul_apply]

private theorem dr_add (R : Rep L r) (x y : PrincipalLieAlgebra L) :
    dr R (x+y) = dr R x + dr R y := by
  ext i j : 1
  rw [Matrix.add_apply, dr_entry, dr_entry, dr_entry]
  rfl

theorem glue : glueType.{u,v} := by
  intro n d r M G P _ _ _ _ S L H B ι C R ω i j k X _ U a b g ha hb hg hs
  apply gauge_of_val
  intro x v
  rw [md_pull, pull_one hg, pull_one ha, pull_one hb, pull_zero hg, induced_ev, induced_ev]
  have h := (ConnectionCharts.connection B C).1 ω i j U a b g ha hb hg hs x v
  rw [one_smul] at h
  have inv : val₀ R.entries (g x) * val₀ R.entries (g x)⁻¹ = 1 := by
    rw [← R.mul, mul_inv_cancel, R.one]
  rw [h, dr_add, dr_ad H, dr_theta H, inv_inv, mul_add, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, inv, Matrix.one_mul, ← Matrix.mul_assoc, inv, Matrix.one_mul, add_comm]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def differentialRep (R : Rep L r) : PrincipalLieAlgebra L →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ where
  toFun := dr R
  map_add' := dr_add R
  map_smul' c x := by
    ext i j : 1
    rw [Matrix.smul_apply, dr_entry, dr_entry]
    rfl

private theorem val_ext {A B : Mat S I 1} (h : ∀ x v, val₁ A x v = val₁ B x v) : A = B := by
  ext i j : 1
  apply Subtype.ext
  funext x
  apply (exteriorPower.oneEquiv ℝ (Module.Dual ℝ (TS S x))).injective
  apply LinearMap.ext
  intro v
  have hh := congrArg (fun C : Matrix I I ℝ => C i j) (h x v)
  simpa only [val₁, Matrix.of_apply, CartanResults.evaluate_degree_one] using hh

private theorem val_of_gauge (A B : Mat S I 1) (Q : Mat S I 0)
    (h : Gauge A B Q) (x : M) (v : TS S x) :
    val₁ (md Q) x v + val₁ A x v * val₀ Q x = val₀ Q x * val₁ B x v := by
  ext i j : 1
  have hh := congrArg (fun C : Mat S I 1 => atVec x v (C i j)) h
  have flip (a : smoothFormValue S 1) (f : smoothFormValue S 0) :
      atVec x v (wedgeValue a f) =
        atVec x v a * exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TS S x)) (f.val x) := by
    have e : wedgeValue a f = wedgeValue f a := by
      rw [FormRules.swap, Nat.mul_zero, pow_zero, one_smul]
      rfl
    rw [e, scalar_act, mul_comm]
  simp only [Matrix.add_apply, matrixWedgeValue, Matrix.of_apply, map_add, map_sum, flip, scalar_act] at hh
  exact hh

private theorem split_mono {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] (f : V →ₗ[ℝ] W) (h : Function.Injective f) :
    ∃ g : W →ₗ[ℝ] V, ∀ x, g (f x) = x := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  exact ⟨g, fun x => LinearMap.congr_fun hg x⟩

private theorem lift_form (R : Rep L r) (hinj : Function.Injective (dr R))
    (A : Mat S (Fin r) 1) (ha : ∀ x v, val₁ A x v ∈ Set.range (dr R)) :
    ∃ a : LieForm S L 1, induced R a = A := by
  obtain ⟨D,hD⟩ := split_mono (V := PrincipalLieAlgebra L) (W := Matrix (Fin r) (Fin r) ℝ)
    (differentialRep R) hinj
  let E := (principalLieCoordinates L).toLinearMap.comp D
  let a : LieForm S L 1 := fun t => ∑ i, ∑ j, E (Matrix.single i j 1) t • A i j
  refine ⟨a, val_ext fun x v => ?_⟩
  rw [induced_ev]
  have he : ev (L := L) a x v = D (val₁ A x v) := by
    apply (principalLieCoordinates L).symm_apply_eq.mpr
    funext t
    change atVec x v (a t) = E (val₁ A x v) t
    have e : val₁ A x v = ∑ i, ∑ j, atVec x v (A i j) •
        (Matrix.single i j 1 : Matrix (Fin r) (Fin r) ℝ) := by
      simp only [Matrix.smul_single, smul_eq_mul, mul_one]
      exact Matrix.matrix_eq_sum_single _
    rw [e]
    simp only [a, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [he]
  obtain ⟨w, hw⟩ := ha x v
  rw [← hw]
  exact congrArg (dr R) (hD w)

variable {P : Type u} [TopologicalSpace P] {B : SmoothPrincipalBundle S L H P} {ι : Type v}

private theorem compatible_of_glues (C : Cover B ι) (R : Rep L r) (hinj : Function.Injective (dr R))
    (a : Family C) (h : Glues C R (fun i => induced R (a i))) : Compatible C 1 a := by
  intro i j k X _ U f b g hf hb hg hs x v
  have p := val_of_gauge _ _ _ (h i j U f b g hf hb hg hs) x v
  rw [md_pull, pull_one hg, pull_one hf, pull_one hb, pull_zero hg, induced_ev, induced_ev] at p
  have inv : val₀ R.entries (g x)⁻¹ * val₀ R.entries (g x) = 1 := by
    rw [← R.mul, inv_mul_cancel, R.one]
  apply hinj
  rw [one_smul, dr_add, dr_ad H, dr_theta H, inv_inv, Matrix.mul_assoc, add_comm,
    ← mul_add, p, ← Matrix.mul_assoc, inv, Matrix.one_mul]

/-- For injective differentials, recover the principal connection from local
matrices in the image of the differential, by a fixed linear left inverse. -/
theorem rangeCorrespondence (B : SmoothPrincipalBundle S L H P) (C : Cover B ι)
    (R : Rep L r) (hinj : Function.Injective (dr R)) (pred : MatFamily C r → Prop)
    (hp : ∀ A, pred A ↔ ∀ i x v, val₁ (A i) x v ∈ Set.range (dr R)) :
    ∃ E : PrincipalConnection B ≃ {A : MatFamily C r // Glues C R A ∧ pred A},
      ∀ ω i, (E ω).val i = induced R (localForm B ω (C.s i)) := by
  let F : PrincipalConnection B → {A : MatFamily C r // Glues C R A ∧ pred A} :=
    fun ω => ⟨_, glue B C R ω, (hp _).mpr fun i x v => ⟨_, (induced_ev R _ x v).symm⟩⟩
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro ω η h
    have e (i) : localForm B ω (C.s i) = localForm B η (C.s i) := by
      apply ConnectionCharts.ev_ext
      intro x v
      apply hinj
      rw [← induced_ev, ← induced_ev]
      have hh : induced R (localForm B ω (C.s i)) = induced R (localForm B η (C.s i)) := congrFun (congrArg Subtype.val h) i
      rw [hh]
    exact ((ConnectionCharts.connection B C).2 _ ((ConnectionCharts.connection B C).1 η)).unique e (fun _ => rfl)
  · rintro ⟨A,hA,ha⟩
    choose a h using fun i => lift_form R hinj (A i) ((hp A).mp ha i)
    have he : (fun i => induced R (a i)) = A := funext h
    obtain ⟨ω,hω,_⟩ := (ConnectionCharts.connection B C).2 a
      (compatible_of_glues C R hinj a (he.symm ▸ hA))
    refine ⟨ω, Subtype.ext ?_⟩
    funext i
    change induced R (localForm B ω (C.s i)) = A i
    rw [hω, h]
end JointTopology.Bundles.Induced
end

noncomputable section
namespace JointTopology.Bundles.Induced
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames SmoothFrames
open GeoEleven.GenomeAtlas Specs.GeoEleven.MatrixModels Specs.GeoEleven.IsometryMatrices
open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL Topology
open private baseTest columns from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameMatrixModels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
local notation "Sq[" n "," K "]" => Matrix (Fin n) (Fin n) K

variable {q r : ℕ} {K : Type} [RCLike K]

private theorem smooth_columns {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
    [ChartedSpace E U] [IsManifold 𝓘(ℝ,E) ∞ U]
    (Z : MatrixModel (isometryGroup K q).subtype)
    [ChartedSpace (Euclidean Z.dim) (isometryGroup K q)]
    [IsManifold 𝓘(ℝ, Euclidean Z.dim) ∞ (isometryGroup K q)]
    (hz : Matches (ContinuousLinearEquiv.refl ℝ (Euclidean Z.dim)) Z.L)
    (f : U → isometryGroup K q) (i : U → Sq[q,K])
    (ha : ∀ x v, (f x).val v = (i x).mulVec v)
    (hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Sq[q,K]) ∞ i) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Euclidean Z.dim) ∞ f := by
  obtain ⟨a⟩ := coordinates E
  obtain ⟨T,hT⟩ := toGenome (M := U) a
  apply (smoothMaps hT hz f).1.mpr
  apply (Z.test T f).mpr
  intro v
  obtain ⟨c,hc,ht⟩ := fromGenome (ContinuousLinearEquiv.refl ℝ (Euclidean _) ) T
  letI := c
  letI := hc
  apply (baseTest ht _).mpr
  have eid : ContMDiff 𝓘(ℝ,Euclidean _) 𝓘(ℝ,E) ∞ (@id U) :=
    (smoothMaps ht hT id).1.mpr (SmoothManifolds.manifoldContDiff_id _ _ T.smoothStructure.property.1)
  change ContMDiff _ _ _ (fun z => (f z).val v)
  simp only [ha]
  exact ((columns i).mp hi v).comp eid

/- Transfer the embedded unitary matrix model by the smooth column test. -/
private theorem model_geometry (Z : MatrixModel (isometryGroup K q).subtype)
    [ChartedSpace (Euclidean Z.dim) (isometryGroup K q)]
    [IsManifold 𝓘(ℝ, Euclidean Z.dim) ∞ (isometryGroup K q)]
    (hz : Matches (ContinuousLinearEquiv.refl ℝ (Euclidean Z.dim)) Z.L) :
    ∃ j : (isometryGroup K q) → Sq[q,K],
      (∀ g w, g.val w = (j g).mulVec w) ∧
      ContMDiff 𝓘(ℝ,Euclidean Z.dim) 𝓘(ℝ,Sq[q,K]) ∞ j ∧
      Function.Injective (mfderiv 𝓘(ℝ,Euclidean Z.dim) 𝓘(ℝ,Sq[q,K]) j 1) ∧
      Set.range (mfderiv 𝓘(ℝ,Euclidean Z.dim) 𝓘(ℝ,Sq[q,K]) j 1) =
        {x : Sq[q,K] | star x = -x} := by
  letI := Z.L.topologicalManifold.hausdorff
  letI := Z.L.topologicalManifold.secondCountable
  obtain ⟨m,hm,ha,hs⟩ := BClassical.frames q K
  let e := IsHomeomorph.homeomorph m hm
  letI : StarModule ℝ Sq[q,K] := realStarModule K _
  letI : T2Space Sq[q,K]ˣ := (Units.isOpenEmbedding_val (R := Sq[q,K])).isEmbedding.t2Space
  letI : SecondCountableTopology Sq[q,K]ˣ := (Units.isOpenEmbedding_val (R := Sq[q,K])).isEmbedding.secondCountableTopology
  let U := unitarySubgroup Sq[q,K]ˣ
  let b : U ≃ₜ isometryGroup K q :=
    e.subtype (p := fun x => x ∈ U) (q := fun y => y ∈ isometryGroup K q) hs
  obtain ⟨c,hslice,hman,hemb,hl,hr,_⟩ := GeoEleven.IsometryMatrices.isometryMatricesGeometry q K
  letI := c
  letI := hman
  letI := hl
  letI : T2Space U := hemb.2.t2Space
  letI : SecondCountableTopology U := hemb.2.secondCountableTopology
  let i : U → Sq[q,K] := fun x => x.val.val
  let j := i ∘ b.symm
  let A := IsometryModel Sq[q,K]
  have hev (x : U) (w) : (b x).val w = (i x).mulVec w := ha x.val w
  have hj (g : isometryGroup K q) (w) : g.val w = (j g).mulVec w := by
    rw [show j g = i (b.symm g) from rfl, ← hev, b.apply_symm_apply]
  have hjS : ContMDiff 𝓘(ℝ,Euclidean Z.dim) 𝓘(ℝ,Sq[q,K]) ∞ j := by
    apply (columns j).mpr
    intro v
    simp only [← hj]
    exact (baseTest hz _).mp ((Z.test Z.L id).mp
      (SmoothManifolds.manifoldContDiff_id _ _ Z.L.smoothStructure.property.1) v)
  have hb : ContMDiff 𝓘(ℝ,Euclidean Z.dim) 𝓘(ℝ,A) ∞ b.symm := by
    intro z
    apply GeoEleven.embeddedSliceFactor hslice b.symm z
    have h : ContMDiff 𝓘(ℝ,Euclidean Z.dim) 𝓘(ℝ,Sq[q,K]) ∞ (i ∘ b.symm) := hjS
    exact (ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val h) z
  let D : Diffeomorph 𝓘(ℝ,Euclidean Z.dim) 𝓘(ℝ,A) (isometryGroup K q) U ∞ :=
    ⟨b.symm.toEquiv, hb, smooth_columns Z hz b i hev hemb.1.1⟩
  have hd : Function.Bijective (mfderiv 𝓘(ℝ,Euclidean Z.dim) 𝓘(ℝ,A) b.symm 1) :=
    (D.mfderivToContinuousLinearEquiv (by simp) 1).bijective
  refine ⟨j,hj,hjS,?_⟩
  have he : b.symm 1 = 1 := by
    apply b.injective
    rw [b.apply_symm_apply]
    exact Subtype.ext (map_one m).symm
  have hri : Set.range (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,Sq[q,K]) i (b.symm 1)) =
      {x : Sq[q,K] | star x = -x} := by rw [he]; exact hr
  have di : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,Sq[q,K]) ∞ i := hemb.1.1
  unfold j
  rw [mfderiv_comp _ (di.mdifferentiable (by simp) _) (hb.mdifferentiable (by simp) _)]
  refine ⟨(hemb.1.2 _).comp hd.1, ?_⟩
  rw [← hri]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := hd.2 y
    exact ⟨z,rfl⟩

open scoped Matrix
variable (e : Std K q ≃ₗ[ℝ] Std ℝ r)

private def realMatrix : Sq[q,K] →ₗ[ℝ] Sq[r,ℝ] where
  toFun X := LinearMap.toMatrix' (e.toLinearMap.comp
    (((Matrix.toLin' X).restrictScalars ℝ).comp e.symm.toLinearMap))
  map_add' X Y := by
    rw [← map_add]
    apply congrArg LinearMap.toMatrix'
    apply LinearMap.ext; intro v
    change e ((X+Y).mulVec (e.symm v)) = e (X.mulVec (e.symm v)) + e (Y.mulVec (e.symm v))
    rw [Matrix.add_mulVec, map_add]
  map_smul' c X := by
    rw [RingHom.id_apply, ← map_smul]
    apply congrArg LinearMap.toMatrix'
    apply LinearMap.ext; intro v
    change e ((c • X).mulVec (e.symm v)) = c • e (X.mulVec (e.symm v))
    rw [Matrix.smul_mulVec, map_smul]

private theorem real_eval (X : Sq[q,K]) (v : Std K q) :
    (realMatrix e X).mulVec (e v) = e (X.mulVec v) := by
  unfold realMatrix
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.toMatrix'_mulVec,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

private theorem real_inj : Function.Injective (realMatrix e) := by
  intro X Y h
  apply Matrix.toLin'.injective
  apply LinearMap.ext; intro v
  apply e.injective
  change e (X.mulVec v) = e (Y.mulVec v)
  rw [← real_eval, ← real_eval, h]

private theorem pairing_skew (X : Sq[q,K]) :
    star X = -X ↔ ∀ v w, pairing (X.mulVec v) w + pairing v (X.mulVec w) = 0 := by
  change Xᴴ = -X ↔ ∀ v w, star (X *ᵥ v) ⬝ᵥ w + star v ⬝ᵥ (X *ᵥ w) = 0
  simp only [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
  constructor
  · intro h v w
    rw [h, Matrix.neg_mulVec, dotProduct_neg, neg_add_cancel]
  · intro h
    ext a b
    have t := h (Pi.single a 1) (Pi.single b 1)
    rw [Matrix.neg_apply, eq_neg_iff_add_eq_zero]
    simpa [Pi.single_apply] using t

private theorem real_range (Y : Sq[r,ℝ]) :
    (∃ X : Sq[q,K], star X = -X ∧ realMatrix e X = Y) ↔
      ∃ T : Std K q →ₗ[K] Std K q, (∀ w, e (T w) = Y.mulVec (e w)) ∧
        ∀ w z, pairing (T w) z + pairing w (T z) = 0 := by
  constructor
  · rintro ⟨X,h,rfl⟩
    exact ⟨Matrix.toLin' X, fun v => (real_eval e X v).symm, (pairing_skew X).mp h⟩
  · rintro ⟨T,h,g⟩
    refine ⟨LinearMap.toMatrix' T, (pairing_skew _).mpr ?_, ?_⟩
    · simp only [LinearMap.toMatrix'_mulVec]; exact g
    · apply Matrix.toLin'.injective
      apply LinearMap.ext; intro v
      obtain ⟨v,rfl⟩ := e.surjective v
      change (realMatrix e (LinearMap.toMatrix' T)).mulVec (e v) = _
      rw [real_eval, LinearMap.toMatrix'_mulVec]
      exact h v

open Specs.Geo0702.Euler.ExteriorCalculus
open SmoothManifolds.FormPullbackData

private theorem zero_form_of_smooth {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : Manifold n .euclidean X} [ChartedSpace (Euclidean n) X]
    [IsManifold 𝓘(ℝ,Euclidean n) ∞ X]
    (h : Matches (ContinuousLinearEquiv.refl ℝ (Euclidean n)) S)
    (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,Euclidean n) 𝓘(ℝ,ℝ) ∞ f) :
    ∃ a : smoothFormValue S 0, ∀ x,
      exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (SmoothManifolds.TangentData.TangentSpace S x))
        (a.val x) = f x := by
  have hc : ContMDiff 𝓘(ℝ,Euclidean n) 𝓘(ℝ, Euclidean 1) ∞ (fun x _ => f x) :=
    contMDiff_pi_module_iff.mpr fun _ => hf
  have hs : SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val f :=
    fun x => (baseTest h _).mpr hc x trivial
  refine ⟨⟨scalarField S f, ((canonicalCalculusValue S).val.mem_forms _ _).mpr ?_⟩, ?_⟩
  · apply (Geo06.DifferentialForms.scalar_smooth (cotangentValue S) (formBundleValue S 0) _).mpr
    have he : Specs.Geo06.DifferentialForms.scalarEquivValue S (scalarField S f) = f := by
      funext x
      exact (exteriorPower.zeroEquiv ℝ (Module.Dual ℝ
        (SmoothManifolds.TangentData.TangentSpace S x))).apply_symm_apply (f x)
    rw [he]
    exact hs
  · intro x
    exact (exteriorPower.zeroEquiv ℝ (Module.Dual ℝ
      (SmoothManifolds.TangentData.TangentSpace S x))).apply_symm_apply (f x)

private theorem get_rep (Z : MatrixModel (isometryGroup K q).subtype)
    [ChartedSpace (Euclidean Z.dim) (isometryGroup K q)]
    [IsManifold 𝓘(ℝ, Euclidean Z.dim) ∞ (isometryGroup K q)]
    (hz : Matches (ContinuousLinearEquiv.refl ℝ (Euclidean Z.dim)) Z.L)
    (j : (isometryGroup K q) → Sq[q,K]) (ha : ∀ g w, g.val w = (j g).mulVec w)
    (hj : ContMDiff 𝓘(ℝ,Euclidean Z.dim) 𝓘(ℝ,Sq[q,K]) ∞ j) :
    ∃ R : Rep Z.L r, ∀ g, val₀ R.entries g = realMatrix e (j g) := by
  have h (a b : Fin r) : ContMDiff 𝓘(ℝ,Euclidean Z.dim) 𝓘(ℝ,ℝ) ∞
      (fun g => realMatrix e (j g) a b) := by
    let D : Sq[r,ℝ] →ₗ[ℝ] ℝ := { toFun := fun X => X a b, map_add' := by intros; rfl,
                                  map_smul' := by intros; rfl }
    exact (D.comp (realMatrix e)).toContinuousLinearMap.contMDiff.comp hj
  choose Q hQ using fun a b => zero_form_of_smooth hz _ (h a b)
  let A := Matrix.of Q
  have hv (g) : val₀ A g = realMatrix e (j g) := by
    ext a b : 1
    exact hQ a b g
  have hw (g) (w) : (val₀ A g).mulVec (e w) = e (g.val w) := by
    rw [hv, real_eval, ha]
  refine ⟨⟨A, ?_, ?_⟩, hv⟩
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := e.surjective v
    change (val₀ A 1).mulVec (e w) = (1 : Sq[r,ℝ]).mulVec (e w)
    rw [hw, Matrix.one_mulVec]
    rfl
  · intro g k
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := e.surjective v
    change (val₀ A (g*k)).mulVec (e w) = (val₀ A g * val₀ A k).mulVec (e w)
    rw [← Matrix.mulVec_mulVec, hw, hw, hw]
    rfl

/- Use the germ evaluation property of the tangent comparison on each entry. -/
private theorem real_derivative (Z : MatrixModel (isometryGroup K q).subtype)
    [ChartedSpace (Euclidean Z.dim) (isometryGroup K q)]
    [IsManifold 𝓘(ℝ, Euclidean Z.dim) ∞ (isometryGroup K q)]
    (j : (isometryGroup K q) → Sq[q,K])
    (hj : ContMDiff 𝓘(ℝ,Euclidean Z.dim) 𝓘(ℝ,Sq[q,K]) ∞ j)
    (R : Rep Z.L r) (hR : ∀ g, val₀ R.entries g = realMatrix e (j g))
    (D : _root_.TangentSpace 𝓘(ℝ,Euclidean Z.dim) (1 : isometryGroup K q) ≃ₗ[ℝ]
      SmoothManifolds.TangentData.TangentSpace Z.L 1)
    (hD : GeoEleven.GenomeTangent.Evaluates 1 D) (v) :
    dr R (D v) = realMatrix e (mfderiv 𝓘(ℝ,Euclidean Z.dim) 𝓘(ℝ,Sq[q,K]) j 1 v) := by
  ext a b : 1
  let P : Sq[r,ℝ] →ₗ[ℝ] ℝ := { toFun := fun X => X a b, map_add' := by intros; rfl,
                                map_smul' := by intros; rfl }
  let f := (P.comp (realMatrix e)).toContinuousLinearMap
  have he : f ∘ j = (entry R a b).val := by
    funext g
    change realMatrix e (j g) a b = val₀ R.entries g a b
    rw [hR]
  rw [dr_entry, hD v _ (f ∘ j) (congrArg Filter.Germ.ofFun he)]
  have hf : ContMDiff 𝓘(ℝ,Sq[q,K]) 𝓘(ℝ,ℝ) ∞ f := f.contMDiff
  rw [mfderiv_comp _ (hf.mdifferentiable (by simp) _) (hj.mdifferentiable (by simp) _),
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

theorem metric : metricType := by
  intro K _ q r e Z
  obtain ⟨c,hc,hz⟩ := fromGenome (ContinuousLinearEquiv.refl ℝ (Euclidean Z.dim)) Z.L
  letI := c
  letI := hc
  obtain ⟨j,ha,hj,hinj,hr⟩ := model_geometry Z hz
  obtain ⟨R,hR⟩ := get_rep e Z hz j ha hj
  obtain ⟨D,hD,_⟩ := GeoEleven.GenomeTangent.fiberComparison _ Z.L hz
  have h := real_derivative e Z j hj R hR (D 1) (hD 1)
  have hi : Function.Injective (dr R) := by
    intro u w
    obtain ⟨v,rfl⟩ := (D 1).surjective u
    obtain ⟨z,rfl⟩ := (D 1).surjective w
    rw [h,h]
    exact fun he => congrArg (D 1) (hinj (real_inj e he))
  refine ⟨R, ?_, ?_⟩
  · intro g w
    rw [hR, real_eval, ha]
  intro n M P _ _ S B ι C
  apply rangeCorrespondence B C R hi
  intro A
  unfold Skew
  refine forall_congr' fun i => forall_congr' fun x => forall_congr' fun v => ?_
  rw [← real_range]
  constructor
  · rintro ⟨X,hX,hv⟩
    rw [← hv]
    obtain ⟨w,rfl⟩ := (show X ∈ Set.range (mfderiv 𝓘(ℝ,Euclidean Z.dim) 𝓘(ℝ,Sq[q,K]) j 1)
      from hr.symm ▸ (show X ∈ {x : Sq[q,K] | star x = -x} from hX))
    exact ⟨_,h w⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (D 1).surjective y
    refine ⟨_,?_,(h z).symm.trans hy⟩
    exact (show _ ∈ {x : Sq[q,K] | star x = -x} from hr ▸ Set.mem_range_self z)
end JointTopology.Bundles.Induced
