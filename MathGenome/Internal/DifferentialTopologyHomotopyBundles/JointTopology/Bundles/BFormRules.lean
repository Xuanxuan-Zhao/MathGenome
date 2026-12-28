import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFormRules
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.Cartan
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.InvariantExteriorFormula

namespace JointTopology.Bundles.FormRules
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open SmoothManifolds ModelData TangentData VectorFieldData LieBracketData
  ExteriorData CartanData MaximalFlowData PartitionData CovectorData FormData
noncomputable section
universe u
set_option maxHeartbeats 800000

variable {n m d r k l q : ℕ} {M N G : Type u}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace G] [Group G]
  {a b : ModelKind} {S : Manifold n a M} {T : Manifold m b N}
  {L : Manifold d .euclidean G}
attribute [local irreducible] TangentData.smoothGermAlgebra TangentData.pointDerivations
set_option synthInstance.maxHeartbeats 200000

open LieBrackets
private theorem rearrange {V : Type u} [AddCommGroup V] (x y z : V) (h : x + -z + -y = 0) : x = y+z := by
  rw [← sub_eq_zero, sub_eq_add_neg, neg_add_rev, ← add_assoc]
  exact h
private theorem lieLaws (H : LieStructure L) :
    (∃ b : PrincipalLieAlgebra L →ₗ[ℝ] PrincipalLieAlgebra L →ₗ[ℝ] PrincipalLieAlgebra L,
      ∀ x y, b x y = principalLieBracket H x y) ∧
    (∀ x y, principalLieBracket H x y = - principalLieBracket H y x) ∧
    ∀ x y z, principalLieBracket H x (principalLieBracket H y z) =
      principalLieBracket H (principalLieBracket H x y) z +
      principalLieBracket H y (principalLieBracket H x z) := by
  let T := (cotangentValue L).tangent
  let e := (leftInvariant_correspondence L T H).choose
  have he : LeftInvariantEquivalence e := (leftInvariant_correspondence L T H).choose_spec
  let b := (bracket_exists L T).exists.choose
  have hb : BracketOperation b := (bracket_exists L T).exists.choose_spec
  have atOne (x : PrincipalLieAlgebra L) : (e x).val.val 1 = x :=
    (he.1 (e x)).symm.trans (e.symm_apply_apply x)
  have ha (x y : PrincipalLieAlgebra L) (p : G) :
      (e (x+y)).val.val p = (e x).val.val p + (e y).val.val p := by
    obtain ⟨D,hD,_⟩ := differential_exists L L (fun g => p*g) (left_translation_smooth H p) 1
    suffices (e (x+y)).val.val (p*1) = (e x).val.val (p*1) + (e y).val.val (p*1) by
      rw [mul_one] at this
      exact this
    rw [← (e (x+y)).property p 1 D hD, ← (e x).property p 1 D hD,
      ← (e y).property p 1 D hD, atOne, atOne, atOne, map_add]
  have hs (r : ℝ) (x : PrincipalLieAlgebra L) (p : G) :
      (e (r • x)).val.val p = r • (e x).val.val p := by
    obtain ⟨D,hD,_⟩ := differential_exists L L (fun g => p*g) (left_translation_smooth H p) 1
    suffices (e (r • x)).val.val (p*1) = r • (e x).val.val (p*1) by
      rw [mul_one] at this
      exact this
    rw [← (e (r • x)).property p 1 D hD, ← (e x).property p 1 D hD, atOne, atOne, map_smul]
  obtain ⟨sk,jac,al,ar,sl,sr,_⟩ := (bracket_algebra L T).2.2 b hb
  refine ⟨⟨LinearMap.mk₂ ℝ (principalLieBracket H)
    (fun x y z => al _ _ (e z).val _ (ha x y) 1)
    (fun r x y => sl r _ (e y).val _ (hs r x) 1)
    (fun x y z => ar (e x).val _ _ _ (ha y z) 1)
    (fun r x y => sr r (e x).val _ _ (hs r y) 1), fun _ _ => rfl⟩,
    fun x y => sk (e x).val (e y).val 1, ?_⟩
  obtain ⟨β,hβ⟩ := (leftInvariant_bracket L T H b hb).2 e he
  have h (x y) : (e (principalLieBracket H x y)).val = b (e x).val (e y).val := by
    rw [show principalLieBracket H x y = β x y from (hβ x y).1.symm]
    exact (hβ x y).2
  intro x y z
  change (b (e x).val (e (principalLieBracket H y z)).val).val 1 =
    (b (e (principalLieBracket H x y)).val (e z).val).val 1 +
    (b (e y).val (e (principalLieBracket H x z)).val).val 1
  rw [h,h,h]
  have hj := jac (e x).val (e y).val (e z).val 1
  have hn := sr (-1) (e y).val (b (e x).val (e z).val) (b (e z).val (e x).val)
    (fun p => (sk _ _ p).trans (neg_one_smul ℝ ((b (e x).val (e z).val).val p)).symm) 1
  have hn := hn.trans (neg_one_smul ℝ ((b (e y).val (b (e x).val (e z).val)).val 1))
  rw [hn, sk (e z).val (b (e x).val (e y).val)] at hj
  exact rearrange _ _ _ hj

private def W (S : Manifold n a M) (k l : ℕ) :
    smoothFormValue S k →ₗ[ℝ] smoothFormValue S l →ₗ[ℝ] smoothFormValue S (k+l) :=
  LinearMap.mk₂ ℝ wedgeValue
    (by
      intro x y z
      apply Subtype.ext
      funext p
      exact congrArg (fun f : Fiber (TangentData.TangentSpace S p) l →ₗ[ℝ] _ => f (z.val p))
        (map_add (wedge (V := TangentData.TangentSpace S p) (l := l)) (x.val p) (y.val p)))
    (by
      intro c x y
      apply Subtype.ext
      funext p
      exact congrArg (fun f : Fiber (TangentData.TangentSpace S p) l →ₗ[ℝ] _ => f (y.val p))
        (map_smul (wedge (V := TangentData.TangentSpace S p) (l := l)) c (x.val p)))
    (by
      intro x y z
      apply Subtype.ext
      funext p
      exact map_add (wedge (V := TangentData.TangentSpace S p) (x.val p)) (y.val p) (z.val p))
    (by
      intro c x y
      apply Subtype.ext
      funext p
      exact map_smul (wedge (V := TangentData.TangentSpace S p) (x.val p)) c (y.val p))

variable {I J : Type} [Fintype I] [Fintype J]

private theorem dist (A : I → smoothFormValue S k) (B : J → smoothFormValue S l)
    (x : I → ℝ) (y : J → ℝ) :
    wedgeValue (∑ i, x i • A i) (∑ j, y j • B j) =
    ∑ i, ∑ j, (x i * y j) • wedgeValue (A i) (B j) := by
  change W S k l (∑ i, x i • A i) (∑ j, y j • B j) =
    ∑ i, ∑ j, (x i * y j) • W S k l (A i) (B j)
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private theorem coord (H : LieStructure L) (x y : PrincipalLieAlgebra L) (t : Fin d) :
    principalLieCoordinates L (principalLieBracket H x y) t =
    ∑ p, ∑ s, (principalLieCoordinates L (principalLieBracket H
      (lieBasisVector L p) (lieBasisVector L s)) t *
        (principalLieCoordinates L x p * principalLieCoordinates L y s)) := by
  let E := principalLieCoordinates L
  have he (v : PrincipalLieAlgebra L) : (∑ p, E v p • lieBasisVector L p) = v := by
    apply E.injective
    simp only [map_sum, map_smul, lieBasisVector, E, LinearEquiv.apply_symm_apply]
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  obtain ⟨b,hb⟩ := (lieLaws H).1
  simp only [← hb]
  conv => lhs; rw [← he x, ← he y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro s _
  dsimp [E]
  ring

theorem expansion : expansionType.{u} := by
  intro n d k l M _ a G _ _ L S H I J _ _ x y A B t
  simp only [formBracket, expand, dist, Finset.smul_sum, smul_smul]
  conv =>
    rhs
    arg 2
    ext i
    arg 2
    ext j
    rw [coord H, Finset.sum_smul]
    simp only [Finset.sum_smul]
  rw [← Fintype.sum_prod_type']
  conv => rhs; rw [← Fintype.sum_prod_type']
  conv => lhs; arg 2; ext p; rw [← Fintype.sum_prod_type']
  conv => rhs; arg 2; ext p; rw [← Fintype.sum_prod_type']
  rw [Finset.sum_comm]

private def ev (p : M) (A : smoothFormValue S k) :
    ExteriorAlgebra ℝ (Module.Dual ℝ (TangentData.TangentSpace S p)) :=
  (A.val p).val

private theorem ev_shift (p : M) (h : k = l) (A : smoothFormValue S k) :
    ev p (shift h A) = ev p A := by subst l; rfl

private theorem swap (A : smoothFormValue S k) (B : smoothFormValue S l) :
    wedgeValue A B = (-1 : ℝ)^(k*l) • shift (Nat.add_comm l k) (wedgeValue B A) := by
  apply Subtype.ext
  funext p
  apply Subtype.ext
  change ev p (wedgeValue A B) = (-1 : ℝ)^(k*l) • ev p (shift (Nat.add_comm l k) (wedgeValue B A))
  rw [ev_shift]
  exact ExteriorAlgebraResults.wedge_comm (TangentData.TangentSpace S p) k l (A.val p) (B.val p)

private theorem assoc (A : smoothFormValue S k) (B : smoothFormValue S l)
    (C : smoothFormValue S q) :
    wedgeValue A (wedgeValue B C) =
      shift (Nat.add_assoc k l q) (wedgeValue (wedgeValue A B) C) := by
  apply Subtype.ext
  funext p
  apply Subtype.ext
  change ev p (wedgeValue A (wedgeValue B C)) = ev p (shift (Nat.add_assoc k l q) (wedgeValue (wedgeValue A B) C))
  rw [ev_shift]
  exact (ExteriorAlgebraResults.wedge_assoc (TangentData.TangentSpace S p) k l q (A.val p) (B.val p) (C.val p)).symm

private theorem deriv (A : smoothFormValue S k) (B : smoothFormValue S l) :
    exteriorDerivativeValue S _ (wedgeValue A B) =
    shift (by omega) (wedgeValue (exteriorDerivativeValue S k A) B) +
    (-1 : ℝ)^k • wedgeValue A (exteriorDerivativeValue S l B) := by
  let D := (canonicalCalculusValue S).val
  apply Subtype.ext
  funext p
  apply Subtype.ext
  change ev p (exteriorDerivativeValue S _ (wedgeValue A B)) =
    ev p (shift (show k+1+l = k+l+1 by omega) (wedgeValue (exteriorDerivativeValue S k A) B)) +
    (-1 : ℝ)^k • ev p (wedgeValue A (exteriorDerivativeValue S l B))
  rw [ev_shift]
  exact D.axioms.leibniz k l _ _ ((D.mem_forms _ _).mp A.property)
    ((D.mem_forms _ _).mp B.property) p

theorem scalar : scalarType.{u} := by
  intro n m k l M _ a N _ b S T f hf A B
  refine ⟨Subtype.ext ?_, deriv A B⟩
  exact Geo06.FormPullback.pullback_wedge S T f
    (Specs.Geo06.TangentDifferential.differentialValue S T f hf) k l A.val B.val

theorem natural : naturalType.{u} := by
  intro n m d r k l M _ a N _ b G _ _ L S T H f hf A B C
  refine ⟨funext fun i => Specs.Geo06.DeRhamComplex.square (canonicalCalculusValue T).val k (A i),
    funext fun i => (Geo06.DeRhamComplex.pullback (canonicalCalculusValue S)
      (canonicalCalculusValue T) f hf).comm k (A i), ?_⟩
  funext t
  simp only [vectorPullback, formBracket, map_sum, map_smul, (scalar S T f hf _ _).1]

private theorem negSum {I : Type} [Fintype I] (x : I → smoothFormValue S k) :
    -(∑ i, x i) = ∑ i, -(x i) := (Finset.sum_neg_distrib x).symm

private theorem negMul (r : ℝ) (x : smoothFormValue S k) :
    (-r) • x = -(r • x) := neg_smul r x

private theorem coordNeg (L : Manifold d .euclidean G) (v : PrincipalLieAlgebra L) :
    principalLieCoordinates L (-v) = -principalLieCoordinates L v :=
  map_neg (principalLieCoordinates L) v

private theorem coordAdd (L : Manifold d .euclidean G) (v w : PrincipalLieAlgebra L) :
    principalLieCoordinates L (v+w) = principalLieCoordinates L v + principalLieCoordinates L w :=
  map_add (principalLieCoordinates L) v w

private theorem smAdd (a b : ℝ) (x : smoothFormValue S k) :
    (a+b) • x = a • x + b • x := add_smul a b x

private theorem smComm (a b : ℝ) (x : smoothFormValue S k) :
    a • b • x = b • a • x := smul_comm a b x

theorem graded : gradedType.{u} := by
  intro n d k l M _ a G _ _ L S H A B t
  constructor
  · simp only [formBracket, map_sum, map_smul, Finset.smul_sum, negSum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [(lieLaws H).2.1 (lieBasisVector L i) (lieBasisVector L j), coordNeg,
      Pi.neg_apply, negMul, swap (A i) (B j), smComm]
  · simp only [formBracket, vectorDerivative, map_sum, map_smul, deriv,
      smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [smComm]

private theorem basisExpand (L : Manifold d .euclidean G) (A : LieForm S L k) :
    expand L (lieBasisVector L) A = A := by
  funext t
  simp [expand, lieBasisVector, Pi.single_apply]

private theorem nested (H : LieStructure L) (A : LieForm S L k) (B : LieForm S L l) :
    formBracket H A B = expand L
      (fun p : Fin d × Fin d => principalLieBracket H (lieBasisVector L p.1) (lieBasisVector L p.2))
      (fun p => wedgeValue (A p.1) (B p.2)) := by
  funext t
  simp only [expand, Fintype.sum_prod_type, formBracket]

private theorem rightNest (H : LieStructure L) (A : LieForm S L k) (B : LieForm S L l)
    (C : LieForm S L q) (t : Fin d) :
    formBracket H A (formBracket H B C) t =
      ∑ i, ∑ j, ∑ s, principalLieCoordinates L (principalLieBracket H (lieBasisVector L i)
        (principalLieBracket H (lieBasisVector L j) (lieBasisVector L s))) t •
        wedgeValue (A i) (wedgeValue (B j) (C s)) := by
  rw [nested H B C]
  conv => lhs; rw [← basisExpand L A, expansion S H]
  simp only [Fintype.sum_prod_type]

private theorem leftNest (H : LieStructure L) (A : LieForm S L k) (B : LieForm S L l)
    (C : LieForm S L q) (t : Fin d) :
    formBracket H (formBracket H A B) C t =
      ∑ i, ∑ j, ∑ s, principalLieCoordinates L (principalLieBracket H
        (principalLieBracket H (lieBasisVector L i) (lieBasisVector L j)) (lieBasisVector L s)) t •
        wedgeValue (wedgeValue (A i) (B j)) (C s) := by
  rw [nested H A B]
  conv => lhs; rw [← basisExpand L C, expansion S H]
  simp only [Fintype.sum_prod_type]

private theorem matrixProduct {I J : Type} [Fintype I] [Fintype J]
    (x : I → Matrix (Fin r) (Fin r) ℝ) (y : J → Matrix (Fin r) (Fin r) ℝ)
    (A : I → smoothFormValue S k) (B : J → smoothFormValue S l) (t s : Fin r) :
    matrixWedgeValue (matrixExpand x A) (matrixExpand y B) t s =
    ∑ i, ∑ j, (x i * y j) t s • wedgeValue (A i) (B j) := by
  simp only [matrixWedgeValue, matrixExpand, Matrix.of_apply, dist, Matrix.mul_apply,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

private theorem matrixShift (h : k = l) (A : formMatrixValue S k (Fin r) (Fin r))
    (t s : Fin r) : (h ▸ A : formMatrixValue S l (Fin r) (Fin r)) t s = shift h (A t s) := by
  subst l
  rfl

private theorem smSub (a b : ℝ) (x : smoothFormValue S k) :
    (a-b) • x = a • x - b • x := sub_smul a b x

private theorem sumSub {I : Type} [Fintype I] (x y : I → smoothFormValue S k) :
    (∑ i, (x i - y i)) = (∑ i, x i) - ∑ i, y i := Finset.sum_sub_distrib x y

theorem matrix : matrixType.{u} := by
  intro n r k l M _ a S I J _ _ x y A B t s
  refine ⟨matrixProduct x y A B t s, ?_⟩
  unfold gradedCommutatorValue
  rw [Matrix.sub_apply, Matrix.smul_apply, matrixShift, matrixProduct, matrixProduct]
  simp only [Matrix.sub_apply, smSub, sumSub, map_sum, map_smul,
    Finset.smul_sum]
  apply congrArg (fun z => (∑ i, ∑ j, (x i * y j) t s • wedgeValue (A i) (B j)) - z)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [swap (A i) (B j), smComm]

private theorem move (A : smoothFormValue S k) (B : smoothFormValue S l)
    (C : smoothFormValue S q) :
    wedgeValue A (wedgeValue B C) = (-1 : ℝ)^(k*l) •
      shift (show l+(k+q) = k+(l+q) by omega) (wedgeValue B (wedgeValue A C)) := by
  apply Subtype.ext
  funext p
  apply Subtype.ext
  change ev p (wedgeValue A (wedgeValue B C)) = (-1 : ℝ)^(k*l) •
    ev p (shift (show l+(k+q) = k+(l+q) by omega) (wedgeValue B (wedgeValue A C)))
  rw [ev_shift, assoc A B C, assoc B A C, ev_shift, ev_shift]
  change ev p (wedgeValue A B) * ev p C = (-1 : ℝ)^(k*l) • (ev p (wedgeValue B A) * ev p C)
  rw [← smul_mul_assoc]
  have hw := ExteriorAlgebraResults.wedge_comm (TangentData.TangentSpace S p) k l (A.val p) (B.val p)
  exact congrArg (fun x => x * ev p C) hw

set_option maxHeartbeats 2000000 in
theorem jacobi : jacobiType.{u} := by
  intro n d k l q M _ a G _ _ L S H A B C t
  rw [rightNest, leftNest, rightNest]
  conv => rhs; arg 2; arg 2; arg 2; rw [Finset.sum_comm]
  simp only [map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro s _
  rw [(lieLaws H).2.2, coordAdd, Pi.add_apply, smAdd]
  apply congrArg₂ (· + ·)
  · rw [assoc (A i) (B j) (C s)]
  · rw [move (A i) (B j) (C s), smComm]

theorem cartan : cartanType.{u} := by
  intro n r M _ a S A X F O i hF
  let D := (canonicalCalculusValue S).val
  let K := cotangentValue S
  have ha := (D.mem_forms _ _).mp (A i).property
  have hg := (CartanResults.operators_smooth K (formBundleValue S) X 1 _ ha).2.2.1
  let g : smoothFormValue S 0 := ⟨_, (D.mem_forms 0 _).mpr hg⟩
  refine ⟨g, rfl, ?_⟩
  have h := CartanResults.local_flow K (formBundleValue S) X F O hF 1 _ ha
  rw [lieDerivative, CartanResults.exteriorDerivative_eq K 1 _ _ (D.coordinates 1 _ ha),
    CartanResults.exteriorDerivative_eq K 0 _ _ (D.coordinates 0 g.val hg)] at h
  exact h

set_option maxHeartbeats 900000 in
theorem fields : fieldsType.{u} := by
  intro n r M _ a S A X Y br i hb
  let D := (canonicalCalculusValue S).val
  let K := cotangentValue S
  let Z : Fin 2 → SmoothField K.tangent := ![X,Y]
  have ha := (D.mem_forms _ _).mp (A i).property
  obtain ⟨f,hf,hv,hd⟩ := InvariantExteriorFormulaResults.invariant_positive K 0
    (formBundleValue S 1) (A i).val (D.D 1 (A i).val) ha (D.coordinates 1 _ ha) br hb Z
  refine ⟨f 1, f 0, hf 1, hf 0, ?_, ?_, ?_⟩
  · intro p
    rw [hv]
    apply congrArg (evaluate (TangentData.TangentSpace S p) 1 ((A i).val p))
    funext j
    fin_cases j
    rfl
  · intro p
    rw [hv]
    apply congrArg (evaluate (TangentData.TangentSpace S p) 1 ((A i).val p))
    funext j
    fin_cases j
    rfl
  intro p
  have hz : (fun j : Fin 2 => (Z j).val p) = ![X.val p,Y.val p] := by
    funext j
    fin_cases j <;> rfl
  have hi : Finset.Ici (0 : Fin 1) = Finset.univ := by ext j; simp
  change evaluate (TangentData.TangentSpace S p) 2 (D.D 1 (A i).val p) _ = _
  rw [← hz, hd, Fin.sum_univ_two, Fin.sum_univ_one, hi, Fin.sum_univ_one]
  have he : Matrix.vecCons ((br X Y).val p)
      ((0 : Fin 1).removeNth ((0 : Fin 1).castSucc.removeNth fun j => (Z j).val p)) =
      (fun _ : Fin 1 => (br X Y).val p) := by
    funext j
    fin_cases j
    rfl
  rw [show (br (Z ((0 : Fin 1).castSucc)) (Z ((0 : Fin 1).succ))).val p = (br X Y).val p from rfl, he]
  simp only [Fin.val_zero, Fin.val_one, zero_add, pow_zero, pow_one, one_mul, neg_one_mul,
    sub_eq_add_neg]
  rfl

/-- Constant coefficient changes commute with the exterior derivative. -/
theorem derivative_expand (L : Manifold d .euclidean G)
    (x : I → PrincipalLieAlgebra L) (A : I → smoothFormValue S k) :
    vectorDerivative (expand L x A) = expand L x (fun i => exteriorDerivativeValue S k (A i)) := by
  funext t
  simp only [vectorDerivative, expand, map_sum, map_smul]

theorem pullback_expand (L : Manifold d .euclidean G)
    (f : M → N) (hf : IsSmooth S T f) (x : I → PrincipalLieAlgebra L)
    (A : I → smoothFormValue T k) :
    vectorPullback f hf (expand L x A) = expand L x (fun i => pullbackValue f hf k (A i)) := by
  funext t
  simp only [vectorPullback, expand, map_sum, map_smul]

end
end JointTopology.Bundles.FormRules
