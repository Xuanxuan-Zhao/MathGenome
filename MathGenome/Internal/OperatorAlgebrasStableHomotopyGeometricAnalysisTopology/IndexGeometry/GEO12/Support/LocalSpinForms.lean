import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalSpinForms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Roots
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpinAction
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.LocalSpinForms
open Geometry Roots Matrix Polynomial Characteristic
open scoped Matrix
variable {n : ℕ} {M : Manifold}
set_option maxHeartbeats 800000

private lemma series (U A B : PMat n) (h : SemiconjBy U A B)
    (s : Finset ℕ) (c : ℕ → Polynomial ℂ) (p : ℕ → ℕ) :
    SemiconjBy U (∑ j ∈ s, c j • A^(p j)) (∑ j ∈ s, c j • B^(p j)) := by
  unfold SemiconjBy
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mul_smul_comm, smul_mul_assoc, (h.pow_right _).eq]

private lemma lSimilar (k : ℕ) {A B U : Characteristic.Mat n}
    (hu : IsUnit U.det) (h : U*A = B*U) : lPoly k A = lPoly k B := by
  let f : Characteristic.Mat n →+* PMat n := C.mapMatrix
  have H : SemiconjBy (f U) (formalMatrix A) (formalMatrix B) := by
    have e (T : Characteristic.Mat n) : formalMatrix T = (C normFactor * X) • f T := by
      apply Matrix.ext; intro i j
      change C (normFactor * T i j) * X = (C normFactor * X) * C (T i j)
      rw [map_mul, mul_right_comm]
    rw [e,e]
    unfold SemiconjBy
    rw [mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, h]
  have hs : SemiconjBy (f U) (sinhRatio k (formalMatrix A)) (sinhRatio k (formalMatrix B)) :=
    series _ _ _ H _ (fun j => C ((Nat.factorial (2*j+1) : ℂ)⁻¹)) (fun j => 2*j)
  have hr : SemiconjBy (f U) (reciprocal k (sinhRatio k (formalMatrix A)))
      (reciprocal k (sinhRatio k (formalMatrix B))) := by
    have t : SemiconjBy (f U) (1-sinhRatio k (formalMatrix A))
        (1-sinhRatio k (formalMatrix B)) := by
      unfold SemiconjBy
      rw [mul_sub,sub_mul,mul_one,one_mul,hs.eq]
    unfold reciprocal SemiconjBy
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (t.pow_right j).eq
  have hc := series _ _ _ H (Finset.range (k+1))
    (fun j => C ((Nat.factorial (2*j) : ℂ)⁻¹)) (fun j => 2*j)
  have E := congrArg Matrix.det (hc.mul_right hr).eq
  rw [det_mul (f U),det_mul _ (f U),mul_comm _ (f U).det] at E
  have u : IsUnit (f U).det := by
    change IsUnit (C.mapMatrix U).det
    rw [← RingHom.map_det]
    exact hu.map C
  unfold lPoly
  dsimp only
  rw [u.mul_left_cancel E]

lemma productEuler (a : Fin n → ℝ) : product true n a = ∏ i, root (a i) := by
  have h := (spinProducts n n (fun i => root (a i))).1
  unfold product
  simp only [↓reduceIte] at *
  rw [h]
  simp [z, Finset.prod_mul_distrib, ← map_prod, coeff_C_mul]

lemma productSignature (a : Fin (n/2) → ℝ) :
    product false _ a = lPoly (n/2) (rotation n a) :=
  ((spinProducts _ _ (fun i => root (a i))).2.2 rfl).trans (realRoots n _ a).2.1.symm

def canonical (g : RiemannianMetric M) (o : Orientation M) (graded : Bool)
    (x : M) (A : Characteristic.Mat M.dim) :=
  if graded then (o.sign x (basis x) : ℂ) * pfaffian (metricMatrix g x * A) /
    volumeDensity g x (basis x) else lPoly (M.dim/2) A

lemma normalValue (g : RiemannianMetric M) (o : Orientation M) (he : Even M.dim)
    (graded : Bool) (x : M) (A B : Characteristic.Mat M.dim) (a : Fin (M.dim/2) → ℝ)
    (h : adapted (metricMatrix g x) A B a) :
    canonical g o graded x A = localValue g o graded x B a := by
  rcases h with ⟨hg,hu,hr⟩
  cases graded
  · exact (lSimilar _ hu hr).trans (productSignature a).symm
  · have eq : metricMatrix g x * A = Bᵀ * rotation M.dim a * Bᵀᵀ := by
      rw [← hg, transpose_transpose, Matrix.mul_assoc,hr,Matrix.mul_assoc]
    simp only [canonical,localValue,ite_true,eq,eulerRoots _ a Bᵀ, Nat.even_iff.mp he,
      det_transpose,productEuler]
    rw [mul_assoc]

private lemma adaptAux {G A : Characteristic.Mat n} (h : realSkew (G*A))
    (B D : Characteristic.Mat n) (hd : D * B = 1) (hb : B * D = 1)
    (hg : Bᵀ * B = G) (hr : ∀ i j, (D i j).im = 0) :
    ∃ T a, adapted G A T a := by
  let R := Dᵀ * (G*A) * D
  have rs : realSkew R := by
    constructor
    · unfold R
      rw [transpose_mul,transpose_mul,h.1,transpose_transpose,neg_mul,mul_neg]
      simp only [Matrix.mul_assoc]
    · have realMul (V W : Characteristic.Mat n) (hv : ∀ i j, (V i j).im = 0)
          (hw : ∀ i j, (W i j).im = 0) (i j) : ((V*W) i j).im = 0 := by
        simp [Matrix.mul_apply,Complex.im_sum,Complex.mul_im,hv,hw]
      exact realMul _ D (realMul Dᵀ (G*A) (fun i j => hr j i) h.2) hr
  obtain ⟨U,a,hu,e⟩ := orientedNormalForm R rs
  refine ⟨Uᵀ * B,a,?_,?_,?_⟩
  · have hh := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hu.1
    rw [transpose_mul,transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      hh,one_mul,hg]
  · rw [det_mul,det_transpose,hu.2.1,one_mul]
    exact Matrix.isUnit_det_of_left_inverse hd
  · have t : R * B = B * A := by
      unfold R
      rw [Matrix.mul_assoc,hd,mul_one,← hg,← Matrix.mul_assoc,← Matrix.mul_assoc,
        ← transpose_mul,hb,transpose_one,one_mul]
    rw [Matrix.mul_assoc,← t,e,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,hu.1,one_mul,Matrix.mul_assoc]

lemma restrictValue (g : RiemannianMetric M) (o : Orientation M) (he : Even M.dim)
    (graded : Bool) (x : M) (P : Characteristic.Mat M.dim → ℂ)
    (hp : ∀ A B a, adapted (metricMatrix g x) A B a → P A = localValue g o graded x B a)
    (hex : ∀ A, realSkew (metricMatrix g x * A) → ∃ B a, adapted (metricMatrix g x) A B a) :
    restricted (fun A => realSkew (metricMatrix g x * A)) P (canonical g o graded x) := by
  have h (A) (ha : realSkew (metricMatrix g x * A)) : P A = canonical g o graded x A := by
    obtain ⟨B,a,had⟩ := hex A ha
    exact (hp A B a had).trans (normalValue g o he graded x A B a had).symm
  refine ⟨h,?_⟩
  intro k A ha
  have hs (s : Finset (Fin k)) : P (∑ i ∈ s, A i) = canonical g o graded x (∑ i ∈ s, A i) := by
    apply h
    rw [Finset.mul_sum]
    constructor
    · rw [transpose_sum]
      simp only [fun i => (ha i).1, Finset.sum_neg_distrib]
    · intro i j
      rw [Matrix.sum_apply,Complex.im_sum]
      exact Finset.sum_eq_zero fun t _ => (ha t).2 i j
  unfold polarize
  simp_rw [hs]

lemma obtainAdapted (g : RiemannianMetric M) (x : M) (b : Frame M x)
    (orth : ∀ i v, b.repr v i = g.g x (b i) v) (A : Characteristic.Mat M.dim)
    (h : realSkew (metricMatrix g x * A)) : ∃ B a, adapted (metricMatrix g x) A B a := by
  let f : Spin.Rotation M.dim →+* Characteristic.Mat M.dim := Complex.ofRealHom.mapMatrix
  let c := basis x
  apply adaptAux h (f (b.toMatrix c)) (f (c.toMatrix b))
  · rw [← map_mul,Module.Basis.toMatrix_mul_toMatrix,Module.Basis.toMatrix_self,map_one]
  · rw [← map_mul,Module.Basis.toMatrix_mul_toMatrix,Module.Basis.toMatrix_self,map_one]
  · apply Matrix.ext; intro i j
    change ((f (b.toMatrix c))ᵀ * f (b.toMatrix c)) i j = (g.g x (c i) (c j) : ℂ)
    rw [Matrix.mul_apply]
    change (∑ k, (b.repr (c i) k : ℂ) * (b.repr (c j) k : ℂ)) = _
    conv_rhs => rw [← b.sum_repr (c i)]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,orth]
  · exact fun _ _ => rfl

lemma curvatureLower (g : RiemannianMetric M) (x : M) (u v : Tangent M x) (i j) :
    (metricMatrix g x * tangentMatrix g x u v) i j =
      (rm g x u v (basis x j) (basis x i) : ℂ) := by
  let w := curvature g (extend x u) (extend x v) (coordField x j) x
  rw [Matrix.mul_apply]
  change (∑ k, (g.g x (basis x i) (basis x k) : ℂ) * ((basis x).repr w k : ℂ)) =
    (g.g x w (basis x i) : ℂ)
  conv_rhs => rw [g.symm, ← (basis x).sum_repr w]
  simp only [map_sum,map_smul,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,mul_comm]

lemma patch (g : RiemannianMetric M) (o : Orientation M) (he : Even M.dim)
    (graded : Bool)
    (hs : ∀ x u v, realSkew (metricMatrix g x * tangentMatrix g x u v))
    (hex : ∀ x A, realSkew (metricMatrix g x * A) → ∃ B a, adapted (metricMatrix g x) A B a)
    (P : M → Characteristic.Mat M.dim → ℂ)
    (hp : ∀ x A B a, adapted (metricMatrix g x) A B a → P x A = localValue g o graded x B a) :
    evaluate (tangentMatrix g) (M.dim/2) P =
      if graded then euler g o (M.dim/2) else lForm g (M.dim/2) := by
  rw [evaluation (tangentMatrix g) _ P (canonical g o graded)
    (fun x A => realSkew (metricMatrix g x * A))
    (fun x => restrictValue g o he graded x _ (hp x) (hex x)) hs]
  cases graded
  · rfl
  · simp only [ite_true,euler,show 2*(M.dim/2) = M.dim by have := Nat.even_iff.mp he; omega]
    rfl

open Spin
private lemma front {i : Fin n} {J : Finset (Fin n)} (h : ∀ j ∈ J, i < j) :
    word (insert i J) = generator n i * word J := by
  simp [word,Finset.sort_insert (· ≤ ·) (fun j hj => (h j hj).le)
    (show i ∉ J from fun hi => lt_irrefl i (h i hi))]

section
variable (sq : ∀ i : Fin n, generator n i * generator n i = -1)
  (anti : ∀ i j : Fin n, i ≠ j → generator n i * generator n j = -(generator n j * generator n i))
  (va : ∀ i : Fin n, volumeMatrix n * generator n i = -(generator n i * volumeMatrix n))
  (vs : volumeMatrix n * volumeMatrix n = 1)

include sq anti in
lemma leftAction (i : Fin n) (J : Finset (Fin n)) :
    generator n i * word J =
    ((if i ∈ J then -1 else 1 : ℂ) * sign i J) • word (toggle i J) := by
  have aux : ∀ K : Finset (Fin n), i ∉ K →
      generator n i * word K = sign i K • word (insert i K) := by
    intro K hk
    induction K using Finset.induction_on_min with
    | empty => simp [sign,word]
    | insert j K hj ih =>
      simp only [Finset.mem_insert,not_or] at hk
      rcases lt_or_gt_of_ne hk.1 with e|e
      · rw [front (i:=i) (J:=insert j K) (by
          intro k h; rcases Finset.mem_insert.mp h with rfl|h
          · exact e
          · exact e.trans (hj k h))]
        have ht : (insert j K).filter (· < i) = ∅ := by
          ext k; simp only [Finset.mem_filter,Finset.mem_insert,Finset.notMem_empty,iff_false]
          rintro ⟨rfl|hm,hl⟩
          · exact e.not_gt hl
          · exact (e.trans (hj _ hm)).not_gt hl
        simp [sign,ht]
      · have hji : ∀ k ∈ insert i K, j < k := by
          intro k h; rcases Finset.mem_insert.mp h with rfl|h
          · exact e
          · exact hj _ h
        have hjK : j ∉ K := fun a => lt_irrefl _ (hj _ a)
        rw [front hj,← Matrix.mul_assoc,anti i j hk.1,neg_mul,Matrix.mul_assoc,ih hk.2,
          Finset.insert_comm,front hji,mul_smul_comm]
        simp [sign,Finset.filter_insert,e,Finset.card_insert_of_notMem
          (show j ∉ K.filter (· < i) by simp [hjK]),pow_succ]
  by_cases hi : i ∈ J
  · have e := aux (J.erase i) (Finset.notMem_erase _ _)
    have t : sign i (J.erase i) = sign i J := by
      unfold sign
      congr 2
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun a => ⟨a.1.2,a.2⟩, fun a => ⟨⟨a.2.ne,a.1⟩,a.2⟩⟩
    rw [Finset.insert_erase hi,t] at e
    have u := congrArg (fun A => generator n i * A) e
    simp only [← Matrix.mul_assoc,sq,neg_one_mul,mul_smul_comm] at u
    rw [toggle,ite_eq_left hi,ite_eq_left hi,neg_one_mul,neg_smul,← smul_neg,u,smul_smul]
    simp [sign,← mul_pow]
  · simpa [toggle,hi] using aux J hi

include va vs in
lemma gradeWord (J : Finset (Fin n)) :
    volumeMatrix n * word J * volumeMatrix n = ((-1:ℂ)^J.card) • word J := by
  induction J using Finset.induction_on_min with
  | empty => simp [word,vs]
  | insert i J h ih =>
    rw [front h,← Matrix.mul_assoc,va,neg_mul,Matrix.mul_assoc,neg_mul,Matrix.mul_assoc,ih,
      Finset.card_insert_of_notMem (show i ∉ J from fun a => lt_irrefl _ (h _ a)),pow_succ,
      mul_smul_comm,mul_neg_one,neg_smul]

private def test (i : Fin n) := volumeMatrix n * generator n i

include va vs sq in
private lemma testSquare (i : Fin n) : test i * test i = 1 := by
  unfold test
  rw [← Matrix.mul_assoc,va,neg_mul,Matrix.mul_assoc,vs,mul_one,neg_mul,sq,neg_neg]

include va anti in
private lemma testWord (i : Fin n) (J : Finset (Fin n)) :
    test i * word J = if i ∈ J then -(word J * test i) else word J * test i := by
  induction J using Finset.induction_on_min with
  | empty => simp [word]
  | insert j J h ih =>
    rw [front h,← Matrix.mul_assoc, Matrix.mul_assoc (generator n j)]
    by_cases e : i = j
    · subst j
      have a : i ∉ J := fun b => lt_irrefl _ (h i b)
      have t : test i * generator n i = -(generator n i * test i) := by
        unfold test
        rw [va,neg_mul,Matrix.mul_assoc,va]
      rw [t,neg_mul,Matrix.mul_assoc,ih]
      simp [a]
    · have t : test i * generator n j = generator n j * test i := by
        unfold test
        rw [Matrix.mul_assoc,anti i j e,mul_neg,← Matrix.mul_assoc,va,neg_mul,neg_neg,Matrix.mul_assoc]
      rw [t,Matrix.mul_assoc,ih]
      simp [e,mul_ite]

include sq in
private lemma word_ne (J : Finset (Fin n)) : word J ≠ 0 := by
  induction J using Finset.induction_on_min with
  | empty => simp [word]
  | insert i J h ih =>
    rw [front h]
    intro z
    have t := congrArg (fun A => generator n i * A) z
    simp [← Matrix.mul_assoc,sq,ih] at t

include sq anti va vs in
theorem wordIndependent : LinearIndependent ℂ (word (n:=n)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc J
  have filt (s : Finset (Fin n)) :
      ∑ K : Finset (Fin n), (if (∀ i ∈ s, i ∈ K ↔ i ∈ J) then c K else 0) • word K = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using hc
    | @insert i s _ ih =>
      have e := congrArg (fun A => test i * A * test i) ih
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        testWord anti va,ite_mul, neg_mul,Matrix.mul_assoc,testSquare sq va vs,mul_one,
        mul_zero,zero_mul] at e
      apply smul_right_injective (Spin.Mat n) (show (2:ℂ) ≠ 0 by norm_num)
      dsimp only
      rw [smul_zero]
      by_cases a : i ∈ J
      · rw [← sub_self (0 : Spin.Mat n)]
        conv_rhs => lhs; rw [← ih]
        conv_rhs => rhs; rw [← e]
        rw [Finset.smul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro K _
        by_cases b : i ∈ K <;> simp [a,b,two_smul]; split <;> simp
      · rw [← add_zero (0 : Spin.Mat n)]
        conv_rhs => lhs; rw [← ih]
        conv_rhs => rhs; rw [← e]
        rw [Finset.smul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro K _
        by_cases b : i ∈ K <;> simp [a,b,two_smul]; split <;> simp
  have t := filt Finset.univ
  have eq (K : Finset (Fin n)) : (∀ i ∈ Finset.univ, i ∈ K ↔ i ∈ J) ↔ K = J := by
    simp [Finset.ext_iff]
  simp only [eq,ite_smul,zero_smul,Finset.sum_ite_eq'] at t
  simp only [Finset.mem_univ,ite_true] at t
  exact (smul_eq_zero.mp t).resolve_right (word_ne sq J)
end

private def lo (i : Fin (n/2)) : Fin n := ⟨2*i.val,by omega⟩
private def hi (i : Fin (n/2)) : Fin n := ⟨2*i.val+1,by omega⟩

private lemma planeEntry (i : Fin (n/2)) (j k : Fin n) :
    plane (n:=n) i j k =
      (if j = lo i ∧ k = hi i then 1 else 0) - (if j = hi i ∧ k = lo i then 1 else 0) := by
  simp only [plane,rotation,Matrix.of_apply,Pi.single_apply,lo,hi,Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

private lemma planeLift (anti : ∀ i j : Fin n, i ≠ j →
    generator n i * generator n j = -(generator n j * generator n i)) (i : Fin (n/2)) :
    lift (plane (n:=n) i) = (-(1/2):ℂ) • (paired n (2*i.val) * paired n (2*i.val+1)) := by
  have he : hi (n:=n) i ≠ lo i := by simp [hi,lo,Fin.ext_iff]
  unfold lift
  simp only [planeEntry,sub_smul,ite_smul,one_smul,zero_smul,Finset.sum_sub_distrib,
    ite_and,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rw [anti _ _ he, sub_eq_add_neg,← neg_add,← two_smul ℂ,smul_neg,smul_smul,← neg_smul]
  rw [generator,generator,ite_eq_left (show (lo (n:=n) i).val < 2*(n/2) by unfold lo; simp),
    ite_eq_left (show (hi (n:=n) i).val < 2*(n/2) by unfold hi; simp; omega)]
  norm_num [lo,hi]

private lemma liftComm (hc : ∀ i j k : Fin n,
    generator n i * generator n j * generator n k -
      generator n k * (generator n i * generator n j) =
    (2 : ℂ) • ((if i = k then generator n j else 0) -
      (if j = k then generator n i else 0)))
    (A : Characteristic.Mat n) (h : ∀ i j, A i j = -A j i) (k : Fin n) :
    lift A * generator n k - generator n k * lift A = ∑ j, A j k • generator n j := by
  unfold lift
  simp only [smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum,
    ← smul_sub,← Finset.sum_sub_distrib]
  simp only [hc,smul_sub,Finset.sum_sub_distrib,smul_ite,smul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h k i,neg_smul,smul_neg,sub_neg_eq_add,← two_smul ℂ]
  simp only [smul_smul]
  congr 1
  ring

private lemma liftEven (va : ∀ i : Fin n, volumeMatrix n * generator n i =
    -(generator n i * volumeMatrix n)) (A : Characteristic.Mat n) :
    lift A * volumeMatrix n - volumeMatrix n * lift A = 0 := by
  apply sub_eq_zero.mpr
  unfold lift
  simp only [smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← Matrix.mul_assoc (volumeMatrix n),va,neg_mul,Matrix.mul_assoc (generator n i) (volumeMatrix n),
    va,mul_neg,neg_neg,Matrix.mul_assoc]

lemma modelAux (he : Even n)
    (sq : ∀ i : Fin n, generator n i * generator n i = -1)
    (anti : ∀ i j : Fin n, i ≠ j → generator n i * generator n j = -(generator n j * generator n i))
    (va : ∀ i : Fin n, volumeMatrix n * generator n i = -(generator n i * volumeMatrix n))
    (vs : volumeMatrix n * volumeMatrix n = 1) :
    ∃ B : Module.Basis (Finset (Fin n)) ℂ (Spin.Mat n), ∀ J, B J = word J := by
  have h : Fintype.card (Finset (Fin n)) = Module.finrank ℂ (Spin.Mat n) := by
    simp [Spin.Mat,Word,Module.finrank_matrix,← pow_add]
    have := Nat.even_iff.mp he
    omega
  exact ⟨basisOfLinearIndependentOfCardEqFinrank (wordIndependent sq anti va vs) h,
    fun J => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) J⟩

/-- Sum over the occupied planes in the Fock basis. The weight of each
unoccupied plane has the opposite sign from that of an occupied one. -/
lemma characterExpansion (k : ℕ) (a : Fin n → ℂ) (s : ℂ) :
    (∏ i, spin k s (z (a i))) =
    ∑ J : Finset (Fin n), C (s^J.card) *
      ((∏ i ∈ J, expSeries k (z (-(a i/2)))) *
       ∏ i ∈ Finset.univ \ J, expSeries k (z (a i/2))) := by
  have e (i : Fin n) : spin k s (z (a i)) =
      C s * expSeries k (z (-(a i/2))) + expSeries k (z (a i/2)) := by
    have hh : C ((2:ℂ)⁻¹) * z (a i) = z (a i/2) := by
      rw [z,z,← mul_assoc,← map_mul,div_eq_inv_mul]
    rw [spin,hh,add_comm,show -z (a i/2) = z (-(a i/2)) by simp [z]]
  simp_rw [e]
  rw [Finset.prod_add, Finset.powerset_univ]
  simp [Finset.prod_mul_distrib,mul_assoc]

lemma rotationSum (a : Fin (n/2) → ℝ) :
    rotation n a = ∑ i, (a i : ℂ) • plane (n:=n) i := by
  apply Matrix.ext
  intro j k
  rw [Matrix.sum_apply]
  simp only [plane,rotation,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Pi.single_apply]
  split_ifs <;> simp [apply_ite Complex.ofReal,mul_ite,Finset.sum_ite_eq]

lemma liftSum (a : Fin (n/2) → ℝ) :
    lift (rotation n a) = ∑ i, (a i : ℂ) • lift (plane (n:=n) i) := by
  rw [rotationSum]
  unfold lift
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_smul,
    mul_smul,Finset.smul_sum]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [smul_comm (1/4:ℂ) (a i : ℂ)]

/-- Each monomial is unitary, so this realizes the normalized
Hilbert–Schmidt metric without any choice of global spin lift. -/
lemma wordUnitary (sk : ∀ i : Fin n, (generator n i)ᴴ = -generator n i)
    (sq : ∀ i : Fin n, generator n i * generator n i = -1) (J : Finset (Fin n)) :
    (word J)ᴴ * word J = 1 := by
  induction J using Finset.induction_on_min with
  | empty => simp [word]
  | insert i J h ih =>
    rw [front h,conjTranspose_mul,sk, Matrix.mul_assoc,← Matrix.mul_assoc (-generator n i),
      neg_mul,sq,neg_neg,one_mul,ih]

lemma orderedVolume (he : Even n) : volumeMatrix n =
    Complex.I^(n/2) • ((List.finRange n).map (generator n)).prod := by
  have e : 2*(n/2) = n := by have := Nat.even_iff.mp he; omega
  have h : (List.finRange n).map (generator n) = (List.range n).map (paired n) := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp [generator,e,show i < n by simpa using hi]
  rw [volumeMatrix,e,h]

lemma volumeDiagonal
    (blocks : ∀ i : Fin (n/2), Complex.I • (paired n (2*i.val) * paired n (2*i.val+1)) =
      diagonal (fun J : Word n => if i ∈ J then (-1:ℂ) else 1)) :
    volumeMatrix n = diagonal (fun J : Word n => (-1:ℂ)^J.card) := by
  let v (r : ℕ) := Complex.I^r • ((List.range (2*r)).map (paired n)).prod
  have H (r : ℕ) (hr : r ≤ n/2) :
      v r = diagonal (fun J : Word n => (-1:ℂ)^(J.filter (fun i => i.val < r)).card) := by
    induction r with
    | zero => simp [v,diagonal_one]
    | succ r ih =>
      let i : Fin (n/2) := ⟨r,hr⟩
      have t : v (r+1) = v r * (Complex.I • (paired n (2*i.val) * paired n (2*i.val+1))) := by
        simp [v,i,Nat.mul_succ,List.range_succ,pow_succ,smul_smul,mul_comm Complex.I]
      rw [t,blocks,ih (by omega),diagonal_mul_diagonal]
      congr 1
      funext J
      by_cases h : i ∈ J
      · have a : J.filter (fun j => j.val < r+1) = insert i (J.filter (fun j => j.val < r)) := by
          ext j
          simp only [Finset.mem_insert,Finset.mem_filter]
          by_cases e : j = i
          · subst j; simp [i] at *
            exact h
          · have : j.val ≠ r := fun t => e (Fin.ext t)
            simp [e,show j.val < r+1 ↔ j.val < r by omega]
        rw [a,Finset.card_insert_of_notMem (by simp [i]),ite_eq_left h,pow_succ]
      · have a : J.filter (fun j => j.val < r+1) = J.filter (fun j => j.val < r) := by
          ext j
          by_cases e : j = i
          · subst j; simp [h]
          · have : j.val ≠ r := fun t => e (Fin.ext t)
            simp only [Finset.mem_filter,show j.val < r+1 ↔ j.val < r by omega]
        rw [a,ite_eq_right h,mul_one]
  change v (n/2) = _
  rw [H _ le_rfl]
  simp [Finset.filter_true_of_mem]

def exterior (i : Fin n) (T : Spin.Mat n) :=
  (1/2:ℂ) • (generator n i * T + volumeMatrix n * T * volumeMatrix n * generator n i)

lemma exteriorWordAux
    (sq : ∀ i : Fin n, generator n i * generator n i = -1)
    (anti : ∀ i j : Fin n, i ≠ j → generator n i * generator n j = -(generator n j * generator n i))
    (va : ∀ i : Fin n, volumeMatrix n * generator n i = -(generator n i * volumeMatrix n))
    (vs : volumeMatrix n * volumeMatrix n = 1)
    (i : Fin n) (J : Finset (Fin n)) :
    exterior i (word J) = if i ∈ J then 0 else sign i J • word (insert i J) := by
  have h := congrArg (fun A => volumeMatrix n * A) (testWord anti va i J)
  simp only [test,← Matrix.mul_assoc,vs,one_mul,mul_ite,mul_neg] at h
  unfold exterior
  by_cases a : i ∈ J
  · rw [ite_eq_left a] at h
    rw [h,neg_add_cancel,smul_zero,ite_eq_left a]
  · rw [ite_eq_right a] at h
    rw [← h,← two_smul ℂ,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),
      one_smul,leftAction sq anti]
    simp [toggle,a]

lemma exteriorDerivation (A : Characteristic.Mat n)
    (hc : ∀ i, lift A * generator n i - generator n i * lift A =
      ∑ j, A j i • generator n j)
    (hv : lift A * volumeMatrix n - volumeMatrix n * lift A = 0)
    (i : Fin n) (T : Spin.Mat n) :
    lift A * exterior i T - exterior i T * lift A =
      (∑ j, A j i • exterior j T) + exterior i (lift A * T - T * lift A) := by
  let D := fun S => lift A * S - S * lift A
  have leib (S U : Spin.Mat n) : D (S*U) = D S * U + S * D U := by
    simp only [D,sub_mul,mul_sub,Matrix.mul_assoc,sub_add_sub_cancel]
  have add (S U : Spin.Mat n) : D (S+U) = D S + D U := by
    simp only [D,add_mul,mul_add,add_sub_add_comm]
  have c (j) : D (generator n j) = _ := hc j
  have v : D (volumeMatrix n) = 0 := hv
  change D (exterior i T) = _ + exterior i (D T)
  have ds (r : ℂ) (S : Spin.Mat n) : D (r • S) = r • D S := by
    simp only [D,smul_mul_assoc,mul_smul_comm,smul_sub]
  unfold exterior
  rw [ds,add,leib,leib,leib,leib,v,c,zero_mul,mul_zero,add_zero,zero_add,
    Finset.sum_mul,Finset.mul_sum]
  simp only [smul_mul_assoc,mul_smul_comm,smul_add,Finset.sum_add_distrib,Finset.smul_sum,
    smul_comm (1/2:ℂ) (A _ _)]
  abel

lemma dualDiagonal (anti : ∀ i j : Fin n, i ≠ j →
    generator n i * generator n j = -(generator n j * generator n i))
    (i : Fin (n/2))
    (e : Complex.I • (paired n (2*i.val) * paired n (2*i.val+1)) =
      diagonal (fun J : Word n => if i ∈ J then (-1:ℂ) else 1)) :
    normFactor • (-(lift (plane (n:=n) i))ᵀ) =
      diagonal (fun J : Word n => if i ∈ J then -(root 1 / 2) else root 1 / 2) := by
  rw [planeLift anti,transpose_smul,neg_smul,neg_neg,smul_smul]
  have t := congrArg Matrix.transpose e
  rw [transpose_smul,diagonal_transpose] at t
  rw [show normFactor * (1/2) = (root 1 / 2) * Complex.I by unfold normFactor root; push_cast; ring,
    mul_smul,t]
  apply Matrix.ext
  intro J K
  by_cases a : J = K
  · subst K
    by_cases h : i ∈ J <;> simp [h]
  · simp [a]

open private qeq q expSum qexpAdd from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Roots

def weight (a : Fin n → ℂ) (J : Finset (Fin n)) :=
  (∑ i ∈ J, -a i)/2 + (∑ i ∈ Finset.univ \ J, a i)/2

lemma spinTraceProduct (m : ℕ) (a : Fin m → ℝ) (graded : Bool) :
    product graded m a =
      ((∏ i, ah m (z (root (a i)))) *
       ∑ J : Finset (Fin m), C ((if graded then -1 else 1 : ℂ)^J.card) *
         expSeries m (z (weight (fun i => root (a i)) J))).coeff m := by
  unfold product
  rw [characterExpansion]
  apply (qeq (k:=m)).mp _ m le_rfl
  rw [map_mul,map_mul,map_sum,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro J _
  rw [map_mul,map_mul,map_mul,map_prod,map_prod,weight,← qexpAdd,
    expSum m (fun i => -root (a i)),expSum m (fun i => root (a i))]
  simp only [neg_div]

lemma normalizedWeights (a : Fin (n/2) → ℝ)
    (hp : ∀ i : Fin (n/2), normFactor • (-(lift (plane (n:=n) i))ᵀ) =
      diagonal (fun J : Word n => if i ∈ J then -(root 1 / 2) else root 1 / 2)) :
    normFactor • (-(lift (rotation n a))ᵀ) =
      diagonal (fun J : Word n => weight (fun i => root (a i)) J) := by
  rw [liftSum,transpose_sum,← Finset.sum_neg_distrib]
  simp only [Finset.smul_sum,transpose_smul,← smul_neg,smul_comm normFactor (a _ : ℂ),hp]
  apply Matrix.ext
  intro J K
  rw [Matrix.sum_apply]
  by_cases e : J = K
  · subst K
    simp only [Matrix.smul_apply,diagonal_apply_eq,smul_eq_mul,mul_ite]
    rw [Finset.sum_ite]
    have f : Finset.univ.filter (fun i => i ∈ J) = J := by ext; simp
    have g : Finset.univ.filter (fun i => i ∉ J) = Finset.univ \ J := by ext; simp
    rw [f,g,weight,Finset.sum_div,Finset.sum_div]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> unfold root <;> push_cast <;> ring
  · simp [e]

open SpinAction
private lemma anticomm (he : Even n) (i : Fin n) :
    volumeMatrix n * generator n i = -(generator n i * volumeMatrix n) := by
  have h : i.val < 2*(n/2) := by have := Nat.even_iff.mp he; omega
  rw [generator,ite_eq_left h]
  exact volumeAnti _ h


/-- Orthogonality for the normalized Hilbert–Schmidt pairing. -/
lemma wordPairing (he : Even n) (J K : Finset (Fin n)) :
    Matrix.trace ((word J)ᴴ * word K) =
      if J = K then (Fintype.card (Word n) : ℂ) else 0 := by
  by_cases h : J = K
  · subst K
    rw [wordUnitary generatorSkew generatorSquare,Matrix.trace_one,ite_eq_left rfl]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.ext h)
  have s : (test i)ᴴ = test i := by
    rw [test,conjTranspose_mul,generatorSkew,(volumeProps n).1,neg_mul,anticomm he]
  have eq : Matrix.trace ((word J)ᴴ * word K) = -Matrix.trace ((word J)ᴴ * word K) := by
    have t : Matrix.trace (((test i * word J)ᴴ) * (test i * word K)) =
        Matrix.trace ((word J)ᴴ * word K) := by
      rw [conjTranspose_mul,s,Matrix.mul_assoc,← Matrix.mul_assoc (test i),
        testSquare generatorSquare (anticomm he) (volumeProps n).2,one_mul]
    have u : Matrix.trace ((word J * test i)ᴴ * (word K * test i)) =
        Matrix.trace ((word J)ᴴ * word K) := by
      rw [conjTranspose_mul,s,Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc (word J)ᴴ,
        Matrix.mul_assoc, testSquare generatorSquare (anticomm he) (volumeProps n).2,mul_one]
    conv_lhs => rw [← t]
    rw [testWord generatorAnti (anticomm he),testWord generatorAnti (anticomm he)]
    by_cases a : i ∈ J <;> by_cases b : i ∈ K <;> simp [a,b] at hi
    · rw [ite_eq_left a,ite_eq_right b,conjTranspose_neg,neg_mul,Matrix.trace_neg,u]
    · rw [ite_eq_right a,ite_eq_left b,mul_neg,Matrix.trace_neg,u]
  exact neg_eq_self.mp eq.symm

theorem moduleModelProof : moduleModel := by
  intro n he
  exact ⟨modelAux he generatorSquare generatorAnti (anticomm he) (volumeProps n).2,
    leftAction generatorSquare generatorAnti,
    gradeWord (anticomm he) (volumeProps n).2,orderedVolume he⟩

open private productEntry twice coeff memFlip signAt signFlip signSquare flipAt
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpinAction

lemma blockDiagonalSign (i : Fin (n/2)) :
    Complex.I • (paired n (2*i.val) * paired n (2*i.val+1)) =
      diagonal (fun J : Word n => if i ∈ J then (-1:ℂ) else 1) := by
  apply Matrix.ext
  intro J K
  rw [Matrix.smul_apply, productEntry _ _ i i (by omega) (by omega),twice,Matrix.diagonal_apply]
  by_cases e : J = K
  · subst J
    have co (L : Word n) (r : ℕ) : coeff i L r =
        (if r % 2 = 0 then (if i ∈ L then (-1:ℂ) else 1) else Complex.I) * signAt i L := rfl
    simp only [ite_true,co,memFlip,signFlip,lt_self_iff_false,ite_false,
      show (2*i.val+1)%2 ≠ 0 by omega,show (2*i.val)%2 = 0 by omega]
    rw [mul_mul_mul_comm,signSquare,mul_one]
    by_cases h : i ∈ K <;> simp [h,Complex.I_mul_I]
  · simp [e]

theorem weightsProof : weights := by
  intro n _
  exact ⟨fun i => dualDiagonal generatorAnti i (blockDiagonalSign i),
    volumeDiagonal blockDiagonalSign⟩

open Transport.Native Filter Topology
open scoped _root_.Manifold

lemma omegaSkewLocal (g : RiemannianMetric M) {U : Set M} (ho : IsOpen U)
    {b : ∀ y : M, Frame M y} (hs : FrameOn M U b)
    (hb : ∀ y ∈ U, orthonormal g y (b y)) {x : M} (hx : x ∈ U)
    (v : Tangent M x) (i j : Fin M.dim) : omega g b x v i j = -omega g b x v j i := by
  have t := TensorCalculus.compatible M g _ (ho.inter (isOpen_extChartAt_source x))
    (extend x v) (fun y => b y j) (fun y => b y i)
    ((extend_smooth x v).mono Set.inter_subset_right)
    ((hs j).mono Set.inter_subset_left) ((hs i).mono Set.inter_subset_left)
    x ⟨hx,mem_extChartAt_source x⟩
  have e : (fun y => g.g y (b y j) (b y i)) =ᶠ[𝓝 x] fun _ => (1 : Rotation M.dim) j i :=
    eventuallyEq_of_mem (ho.mem_nhds hx) fun y hy =>
      congrArg (fun A : Rotation M.dim => A j i) (hb y hy)
  rw [TensorCalculus.d_congr e] at t
  simp only [nabla,extend_self,d,mfderiv_const,_root_.zero_apply] at t
  rw [g.symm x (b x j)] at t
  simp only [omega,Matrix.of_apply,eq_neg_of_add_eq_zero_left t.symm,Complex.ofReal_neg]

theorem connectionProof : connection := by
  intro M _ g _ he p
  obtain ⟨U,ho,hp,b,hs,hb⟩ := Support.HodgeAdjoint.localFrameON g p
  refine ⟨U,ho,hp,b,hs,hb,?_⟩
  intro x hx v
  refine ⟨liftComm SpinAction.commutator _ (omegaSkewLocal g ho hs hb hx v),?_,
    liftEven (anticomm he) _⟩
  intro T S
  simp only [sub_mul,mul_sub,Matrix.mul_assoc,sub_add_sub_cancel]

theorem densitiesProof : densities := by
  intro M _ g o he graded
  have hs (x : M) (u v : Tangent M x) :
      realSkew (metricMatrix g x * tangentMatrix g x u v) := by
    constructor
    · apply Matrix.ext
      intro i j
      rw [transpose_apply,neg_apply,curvatureLower,curvatureLower,
        TensorCalculus.lastSkew g u v (basis x i) (basis x j),Complex.ofReal_neg]
    · intro i j
      rw [curvatureLower]
      rfl
  have hex (x : M) (A : Characteristic.Mat M.dim) (h : realSkew (metricMatrix g x * A)) :
      ∃ B a, adapted (metricMatrix g x) A B a := by
    obtain ⟨b,hb⟩ := Support.HodgeSquare.existsON g x
    exact obtainAdapted g x b (fun i v => Support.HodgeSquare.coord hb v i) A h
  exact ⟨hs,hex,⟨canonical g o graded,normalValue g o he graded⟩,patch g o he graded hs hex⟩


/-- Evaluate the D01.07 integrand in the diagonal spin basis. This
uses the matrix of the dual infinitesimal action on the whole rotation,
with the coefficient grading suppressed for the signature calculation. -/
theorem characterOfDual (he : Even n) (a : Fin (n/2) → ℝ) (graded : Bool) :
    let m := n/2
    let D := normFactor • (-(lift (rotation n a))ᵀ)
    let G := if graded then volumeMatrix n else (1 : Spin.Mat n)
    product graded m a =
      ((∏ i, ah m (z (root (a i)))) *
        ∑ J : Word n, C (G J J) * expSeries m (z (D J J))).coeff m := by
  obtain ⟨hp,hg⟩ := weightsProof n he
  dsimp only
  rw [spinTraceProduct,normalizedWeights a hp,hg]
  cases graded <;> simp

/-- The endomorphism commutator differentiates exterior products
with exactly the vector connection coefficients in this frame. -/
theorem exteriorConnection (he : Even n) (A : Characteristic.Mat n)
    (ha : ∀ i j, A i j = -A j i) (i : Fin n) (T : Spin.Mat n) :
    lift A * exterior i T - exterior i T * lift A =
      (∑ j, A j i • exterior j T) + exterior i (lift A * T - T * lift A) :=
  exteriorDerivation A (liftComm SpinAction.commutator A ha) (liftEven (anticomm he) A) i T

theorem exteriorWord (he : Even n) (i : Fin n) (J : Finset (Fin n)) :
    exterior i (word J) = if i ∈ J then 0 else sign i J • word (insert i J) :=
  exteriorWordAux generatorSquare generatorAnti (anticomm he) (volumeProps n).2 i J

end IndexGeometry.GEO12.LocalSpinForms
