import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Mehler
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Roots
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.D0110Todd
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
namespace IndexGeometry.GEO12.D01_10
open SupertraceDensity Getzler Matrix
open scoped Matrix Matrix.Norms.Elementwise
variable {n r : ℕ}

def pull (U : Coef n) : Λ n →ₐ[ℂ] Λ n := ExteriorAlgebra.map (toLin' Uᵀ)

theorem top_pull (U : Coef n) (x : Λ n) :
    top n (pull U x) = U.det * top n x := by
  suffices (top n).comp (pull U).toLinearMap = U.det • top n from
    DFunLike.congr_fun this x
  apply ExteriorAlgebra.lhom_ext
  intro i
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,
    AlgHom.toLinearMap_apply,pull,ExteriorAlgebra.map_apply_ιMulti,top,
    ExteriorAlgebra.liftAlternating_apply_ιMulti,LinearMap.smul_apply]
  by_cases h : i = n
  · subst i
    simpa [Function.comp_def,LinearMap.det_toLin'] using
      (Pi.basisFun ℂ (Fin n)).det_comp (toLin' Uᵀ) v
  · simp [h]

theorem pull_wedge (U : Coef n) (i : Fin n) :
    pull U (wedge i) = ∑ j, U i j • wedge j := by
  simp only [pull,wedge,ExteriorAlgebra.map_apply_ι,toLin'_apply,mulVec_single_one,
    ← map_smul,← map_sum]
  congr 1
  ext j
  simp [Pi.single_apply]

theorem pull_twoForm (U : Coef n) (f : Fin n → Fin n → ℂ) :
    pull U (twoForm f) = twoForm (fun a b => ∑ i, ∑ j, U i a * U j b * f i j) := by
  simp only [twoForm,map_sum,map_smul,map_mul,pull_wedge,Finset.sum_mul,Finset.mul_sum,
    Finset.smul_sum,Finset.sum_div,Finset.sum_smul,smul_mul_assoc,mul_smul_comm,smul_smul]
  simp_rw [← Fintype.sum_prod_type']
  let e : Equiv.Perm (Fin n × Fin n × Fin n × Fin n) :=
    ⟨fun (i,j,b,a) => (a,b,i,j), fun (a,b,i,j) => (i,j,b,a), fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨i,j,b,a⟩
  dsimp [e]
  ring_nf

lemma reflection_det (v : Fin n → ℝ) (h : ∑ i, v i ^ 2 = 1) :
    (Spin.reflection v).det = -1 := by
  have e : Spin.reflection v =
      1 + replicateCol Unit ((-2 : ℝ) • v) * replicateRow Unit v := by
    ext i j
    simp [Spin.reflection,Matrix.mul_apply,sub_eq_add_neg]
  rw [e,det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,smul_eq_mul,
    show v ⬝ᵥ v = 1 by simpa [dotProduct,pow_two] using h]
  norm_num

lemma spin_det {R : Spin.Rotation n} {B : Spin.Mat n} (h : Spin.SpinPair n R B) :
    R.det = 1 := by
  induction h with
  | one | central => exact Matrix.det_one
  | step v w hv hw _ ih =>
    rw [det_mul,det_mul,reflection_det v hv,reflection_det w hw,ih]
    simp

def matrixForm (B : Fin n → Fin n → Coef r) : FM n r :=
  Matrix.of fun a b => twoForm (fun i j => B i j a b)

def constants (n : ℕ) : Coef r →+* FM n r :=
  (algebraMap ℂ (Λ n)).mapMatrix

lemma twoForm_sum {ι : Type} [Fintype ι] (f : ι → Fin n → Fin n → ℂ) :
    twoForm (fun i j => ∑ k, f k i j) = ∑ k, twoForm (f k) := by
  simp only [twoForm,Finset.sum_div,Finset.sum_smul]
  simp_rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    (show (Fin n × Fin n × ι) ≃ (ι × Fin n × Fin n) from
      ⟨fun (i,j,k) => (k,i,j), fun (k,i,j) => (i,j,k), fun _ => rfl, fun _ => rfl⟩)
    _ _ (fun _ => rfl)

lemma twoForm_smul (z : ℂ) (f : Fin n → Fin n → ℂ) :
    twoForm (fun i j => z * f i j) = z • twoForm f := by
  simp only [twoForm,Finset.smul_sum,smul_smul,mul_div_assoc]

lemma matrixForm_left (P : Coef r) (B : Fin n → Fin n → Coef r) :
    matrixForm (fun i j => P * B i j) = constants n P * matrixForm B := by
  ext a b
  simp only [matrixForm,Matrix.of_apply,Matrix.mul_apply,constants,RingHom.mapMatrix_apply,
    Matrix.map_apply,← Algebra.smul_def]
  rw [twoForm_sum (fun k i j => P a k * B i j k b)]
  exact Finset.sum_congr rfl fun k _ => twoForm_smul _ _

lemma matrixForm_right (T : Coef r) (B : Fin n → Fin n → Coef r) :
    matrixForm (fun i j => B i j * T) = matrixForm B * constants n T := by
  ext a b
  simp only [matrixForm,Matrix.of_apply,Matrix.mul_apply,constants,RingHom.mapMatrix_apply,
    Matrix.map_apply,← Algebra.commutes,← Algebra.smul_def]
  rw [twoForm_sum (fun k i j => B i j a k * T k b)]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [mul_comm (B _ _ a k)]
  exact twoForm_smul _ _

lemma trace_constants (P : Coef r) (B : FM n r) :
    (constants n P * B).trace = (B * constants n P).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,constants,RingHom.mapMatrix_apply,
    Matrix.map_apply,Algebra.commutes]
  rw [Finset.sum_comm]

lemma conjugate_pow {R : Type} [Monoid R] {P T : R} (h : P*T = 1) (h' : T*P = 1)
    (B : R) (k : ℕ) : (P*B*T)^k = P*B^k*T := by
  induction k with
  | zero => simp [h]
  | succ k ih => rw [pow_succ,ih,pow_succ,mul_assoc,← mul_assoc T,← mul_assoc T,h',one_mul]
                 simp only [mul_assoc]

lemma character_conjugate {P T : Coef r} (h : P*T = 1) (h' : T*P = 1)
    (B : FM n r) : character (constants n P * B * constants n T) = character B := by
  have e : constants n T * constants n P = 1 := by rw [← map_mul,h',map_one]
  have d : constants n P * constants n T = 1 := by rw [← map_mul,h,map_one]
  simp only [character,Matrix.trace_sum,Matrix.trace_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Matrix.smul_mul,← Matrix.mul_smul,conjugate_pow d e,Matrix.mul_assoc,
    trace_constants,Matrix.mul_assoc,e,mul_one]

lemma matrixForm_trace (B : Fin n → Fin n → Coef r) :
    twoForm (fun i j => (B i j).trace) = (matrixForm B).trace :=
  twoForm_sum (fun k i j => B i j k k)

lemma pull_matrixForm (U : Coef n) (B : Fin n → Fin n → Coef r) :
    (pull U).mapMatrix (matrixForm B) =
    matrixForm (fun a b => ∑ i, ∑ j, (U i a * U j b) • B i j) := by
  ext a b
  simp only [AlgHom.mapMatrix_apply,Matrix.map_apply,matrixForm,Matrix.of_apply,
    pull_twoForm,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

lemma map_character (f : Λ n →ₐ[ℂ] Λ n) (B : FM n r) :
    f (character B) = character (f.mapMatrix B) := by
  unfold character
  rw [AddMonoidHom.map_trace]
  change Matrix.trace (f.mapMatrix _) = _
  simp only [map_sum,map_smul,map_pow]

def tdSeries {R : Type} [Ring R] [Algebra ℂ R] (d : ℕ) (B : R) : R :=
  let X := Characteristic.normFactor • B
  let S := ∑ k ∈ Finset.range (d+1), ((Nat.factorial (k+1) : ℂ)⁻¹) • (-X)^k
  ∑ j ∈ Finset.range (d+1), (1-S)^j

lemma map_tdSeries {R S : Type} [Ring R] [Ring S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (d : ℕ) (B : R) :
    f (tdSeries d B) = tdSeries d (f B) := by
  simp only [tdSeries,map_sum,map_pow,map_sub,map_one,map_smul,map_neg]

lemma tdSeries_conjugate {R : Type} [Ring R] [Algebra ℂ R] {P T : R}
    (h : P*T = 1) (h' : T*P = 1) (d : ℕ) (B : R) :
    tdSeries d (P*B*T) = P * tdSeries d B * T := by
  have e (X : R) : 1 - P*X*T = P*(1-X)*T := by rw [mul_sub,mul_one,sub_mul,h]
  have a (z : ℂ) (X : R) : z • (P*X*T) = P*(z • X)*T := by
    rw [mul_smul_comm,smul_mul_assoc]
  have b (X : R) : -(P*X*T) = P*(-X)*T := by rw [mul_neg,neg_mul]
  simp only [tdSeries,a,b,conjugate_pow h h',← Finset.sum_mul,← Finset.mul_sum,e]

lemma map_todd (f : Λ n →ₐ[ℂ] Λ n) (B : FM n r) :
    f (todd B) = todd (f.mapMatrix B) := by
  change f (detEven (tdSeries (n/2) B)) = detEven (tdSeries (n/2) (f.mapMatrix B))
  rw [← map_tdSeries]
  simp only [detEven,map_sum,map_smul,map_list_prod,List.map_ofFn]
  rfl

variable {m : ℕ}
def lineFactor (L : Λ (2*m)) :=
  ∑ k ∈ Finset.range (m+1), ((Nat.factorial k : ℂ)⁻¹) •
    ((Characteristic.normFactor / 2) • L)^k

def realArray (h : Even n) (B : Fin n → Fin n → KahlerLift.CM n) :
    Fin n → Fin n → Coef n :=
  fun i j => (KahlerLift.realify h (B i j)).map Complex.ofReal

def spinFactor (B : Fin (2*m) → Fin (2*m) → KahlerLift.CM (2*m)) :=
  ahat (matrixForm (realArray (even_two_mul m) B)) * lineFactor (matrixForm B).trace

lemma density_arrays (Q : Ball (2*m) r) (B : Fin (2*m) → Fin (2*m) → KahlerLift.CM (2*m))
    (C : Fin (2*m) → Fin (2*m) → Coef r) {P T : Coef r}
    (h : P*T = 1) (h' : T*P = 1)
    (ha : ∀ i j, (B i j)ᴴ = -B i j ∧
      pd i (Q.LC j) 0 - pd j (Q.LC i) 0 = KahlerLift.realify (even_two_mul m) (B i j) ∧
      pd i (Q.L j) 0 - pd j (Q.L i) 0 = (B i j).trace ∧
      pd i (Q.W j) 0 - pd j (Q.W i) 0 = P * C i j * T) :
    density Q (fun _ => true) =
      top (2*m) (spinFactor B * character (matrixForm C)) := by
  have e (i j a b) := congrArg (fun X : Spin.Rotation (2*m) => X a b) (ha i j).2.1
  have w (i j a b) := congrArg (fun X : Coef r => X a b) (ha i j).2.2.2
  simp only [Matrix.sub_apply] at e w
  unfold density
  simp only [e,w,fun i j => (ha i j).2.2.1,ite_true]
  change top (2*m) (ahat (matrixForm (realArray (even_two_mul m) B)) *
    lineFactor (twoForm (fun i j => (B i j).trace)) *
    Matrix.trace (∑ k ∈ Finset.range (m+1), ((Nat.factorial k : ℂ)⁻¹) •
      (Characteristic.normFactor • matrixForm (fun i j => P * C i j * T))^k)) = _
  rw [matrixForm_trace,matrixForm_right,matrixForm_left]
  have hm : (2*m)/2 = m := by omega
  unfold spinFactor
  congr 2
  rw [← character_conjugate h h' (matrixForm C)]
  simp only [character,hm]

abbrev Z (n : ℕ) := Subalgebra.center ℂ (Λ n)

lemma blade_mem (i j : Fin n) : wedge i * wedge j ∈ Z n := by
  have gen : Algebra.adjoin ℂ (Set.range (ExteriorAlgebra.ι ℂ (M := Fin n → ℂ))) = ⊤ :=
    CliffordAlgebra.adjoin_range_ι
  have e : ⊤ ≤ Subalgebra.centralizer ℂ ({wedge i * wedge j} : Set (Λ n)) := by
    rw [← gen]
    apply Algebra.adjoin_le
    rintro _ ⟨v,rfl⟩
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    have h (k : Fin n) : wedge k * ExteriorAlgebra.ι ℂ v =
        -(ExteriorAlgebra.ι ℂ v * wedge k) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    rw [mul_assoc,h,mul_neg,← mul_assoc,h,neg_mul,neg_neg,mul_assoc]
  exact Subalgebra.mem_center_iff.mpr fun x => (e (show x ∈ (⊤ : Subalgebra ℂ (Λ n)) from trivial)
    _ (Set.mem_singleton _)).symm

def centralForm (B : Fin n → Fin n → Coef r) : Matrix (Fin r) (Fin r) (Z n) :=
  Matrix.of fun a b => ⟨twoForm (fun i j => B i j a b), by
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ =>
      Subalgebra.smul_mem _ (blade_mem i j) _⟩

lemma character_central (B : Fin n → Fin n → Coef r) (x : Λ n) :
    x * character (matrixForm B) = character (matrixForm B) * x := by
  apply (Subalgebra.mem_center_iff (R := ℂ)).mp
  let C := centralForm B
  let s := Matrix.trace (∑ k ∈ Finset.range (n/2+1),
    ((Nat.factorial k : ℂ)⁻¹) • (Characteristic.normFactor • C)^k)
  have e : (Z n).val s = character (matrixForm B) := by
    unfold s character
    rw [AddMonoidHom.map_trace]
    change Matrix.trace ((Z n).val.mapMatrix _) = _
    simp only [map_sum,map_smul,map_pow]
    rfl
  rw [← e]
  exact s.property

lemma todd_central_det (B : Matrix (Fin r) (Fin r) (Z n)) :
    todd ((Z n).val.mapMatrix B) = (Z n).val (tdSeries (n/2) B).det := by
  change detEven (tdSeries (n/2) ((Z n).val.mapMatrix B)) = _
  rw [← map_tdSeries,Matrix.det_apply,detEven,map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Fin.prod_ofFn]
  change _ = (Z n).val ((Equiv.Perm.sign σ : ℤ) • _)
  rw [map_zsmul,map_list_prod,List.map_ofFn,Int.cast_smul_eq_zsmul]
  rfl

lemma todd_conjugate {P T : Coef r} (h : P*T = 1) (h' : T*P = 1)
    (B : Fin n → Fin n → Coef r) :
    todd (constants n P * matrixForm B * constants n T) = todd (matrixForm B) := by
  let c : Coef r →+* Matrix (Fin r) (Fin r) (Z n) := (algebraMap ℂ (Z n)).mapMatrix
  have ep : c P * c T = 1 := by rw [← map_mul,h,map_one]
  have et : c T * c P = 1 := by rw [← map_mul,h',map_one]
  have ec (U : Coef r) : (Z n).val.mapMatrix (c U) = constants n U := rfl
  have eb : (Z n).val.mapMatrix (centralForm B) = matrixForm B := rfl
  rw [← ec,← ec,← eb,← map_mul,← map_mul,todd_central_det,todd_central_det,
    tdSeries_conjugate ep et,det_mul,det_mul,mul_right_comm,← det_mul,ep,det_one,one_mul]

def transformInputs (U : Coef n) (B : Fin n → Fin n → Coef r) (a b : Fin n) : Coef r :=
  ∑ i, ∑ j, (U i a * U j b) • B i j

theorem top_change {s : ℕ} (U : Coef n) (hu : U.det = 1)
    {P T : Coef s} (h : P*T = 1) (h' : T*P = 1)
    (B : Fin n → Fin n → Coef s) (C : Fin n → Fin n → Coef r) :
    top n (character (matrixForm C) * todd (matrixForm B)) =
    top n (character (matrixForm (transformInputs U C)) *
      todd (matrixForm (fun i j => P * transformInputs U B i j * T))) := by
  rw [matrixForm_right,matrixForm_left,todd_conjugate h h']
  have e := top_pull U (character (matrixForm C) * todd (matrixForm B))
  rw [hu,one_mul,map_mul,map_character,map_todd,pull_matrixForm,pull_matrixForm] at e
  exact e.symm

def RootFormula (m : ℕ) : Prop :=
  ∀ B : Fin (2*m) → Fin (2*m) → KahlerLift.CM (2*m),
    (∀ i j, (B i j)ᴴ = -B i j) → spinFactor B = todd (matrixForm B)

lemma density_reindex (hn : n = 2*m) (hr : RootFormula m) (Q : Ball (2*m) r)
    (B : Fin n → Fin n → KahlerLift.CM n) (C : Fin n → Fin n → Coef r)
    {P T : Coef r} (h : P*T = 1) (h' : T*P = 1)
    (ha : ∀ i j,
      let e := finCongr hn
      (B i j)ᴴ = -B i j ∧
      (pd (e i) (Q.LC (e j)) 0 - pd (e j) (Q.LC (e i)) 0).submatrix e e =
        KahlerLift.realify (hn.symm ▸ even_two_mul m) (B i j) ∧
      pd (e i) (Q.L (e j)) 0 - pd (e j) (Q.L (e i)) 0 = (B i j).trace ∧
      pd (e i) (Q.W (e j)) 0 - pd (e j) (Q.W (e i)) 0 = P * C i j * T) :
    density Q (fun _ => true) = top n (character (matrixForm C) * todd (matrixForm B)) := by
  subst n
  rw [density_arrays Q B C h h' ha,hr B (fun i j => (ha i j).1),character_central]

open Forms Geometry Kahler C0504.Direct.Local
variable {M : Manifold} {A : ComplexAtlas M} {g : RiemannianMetric M}
  {W : SmoothBundle M ℂ}

def coefficientArray (D : W.Connection) (E : Adapted A g) (x : M) (i j : Fin M.dim) :=
  Characteristic.bundleMatrix D x (E.b x i) (E.b x j)

lemma density_in_frame (hr : RootFormula A.n) {D : W.Connection} {x : M}
    {Q : Ball (2*A.n) W.rank} (hc : CanonicalCurvature A g D x Q) :
    ∃ E : Adapted A g, x ∈ E.U ∧ density Q (fun _ => true) = integrand D E x := by
  obtain ⟨E,he,P,T,h,h',ha⟩ := hc
  exact ⟨E,he,density_reindex A.dimension hr Q (tangentArray E x)
    (coefficientArray D E x) h h' ha⟩

lemma rootFormula_zero : RootFormula 0 := by
  intro B _
  simp [spinFactor,ahat,lineFactor,todd,detEven]

section NilSeries
open Polynomial Roots
open private qTodd from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Roots

variable {R : Type} [Ring R] [Algebra ℂ R]

def ahSeries (d : ℕ) (B : R) : R :=
  let X := (Characteristic.normFactor / 2) • B
  let S := ∑ k ∈ Finset.range (d+1), ((Nat.factorial (2*k+1) : ℂ)⁻¹) • X^(2*k)
  ∑ j ∈ Finset.range (d+1), (1-S)^j

def expSeriesC (d : ℕ) (B : R) : R :=
  ∑ k ∈ Finset.range (d+1), ((Nat.factorial k : ℂ)⁻¹) • B^k

lemma nil_todd (B : R) (hb : B^(m+1) = 0) :
    ahSeries m B * expSeriesC m ((Characteristic.normFactor / 2) • B) =
    tdSeries m B := by
  have he := qTodd m Characteristic.normFactor
  rw [← map_mul,Ideal.Quotient.eq, Ideal.mem_span_singleton] at he
  obtain ⟨p,hp⟩ := he
  have hh := congrArg (aeval B) hp
  rw [map_sub,map_mul,map_mul,map_pow,aeval_X,hb,zero_mul,sub_eq_zero] at hh
  simp only [Roots.ah,Roots.expSeries,Roots.td,Roots.sh,Roots.invSeries,Roots.z,
    map_sum,map_pow,map_sub,map_one,map_neg,map_mul,aeval_X,aeval_C,← Algebra.smul_def,
    smul_smul,show (2:ℂ)⁻¹ * Characteristic.normFactor = Characteristic.normFactor/2 by ring] at hh
  exact hh

end NilSeries

section Determinant
open Mehler
variable {R : Type} [Ring R] [Algebra ℝ R]

lemma seriesJet (X : R) (hx : X^(m+1) = 0) (t : ℝ) :
    Jet t (fun s => series m (s • X)) (X * series m (t • X)) := by
  have hr : Reg t (fun s => series m (s • X)) := by
    unfold series
    apply Reg.sum
    intro i
    have h : Reg t (fun s => s • X) := ⟨_, Jet.term X (hasDerivAt_id' t)⟩
    exact ⟨_, (h.pow i).choose_spec.scal _⟩
  obtain ⟨a,ha⟩ := hr
  rw [← ha.weak.unique (series_D X m hx t)]
  exact ha

lemma jetConstant {f : ℝ → R} (h : ∀ t, Jet t f 0) : f 1 = f 0 := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro l
  rw [map_sub,sub_eq_zero]
  have e (t : ℝ) : HasDerivAt (fun s => l (f s)) 0 t := by
    simpa using (h t).weak l
  exact is_const_of_deriv_eq_zero (fun t => (e t).differentiableAt) (fun t => (e t).deriv) 1 0

lemma jet_reverse {t : ℝ} {f : ℝ → R} {x : R} (h : Jet (1-t) f x) :
    Jet t (fun s => f (1-s)) (-x) := by
  induction h with
  | term y h =>
    have d := h.comp t ((hasDerivAt_id' t).const_sub 1)
    simpa [Function.comp_def] using Jet.term y d
  | add _ _ a b =>
    rw [neg_add]
    exact a.add b

lemma det_series {S : Type} [CommRing S] [Algebra ℝ S] (X : Matrix (Fin r) (Fin r) S)
    (hx : X^(m+1) = 0) (ht : X.trace^(m+1) = 0) :
    (series m X).det = series m X.trace := by
  let f := fun t : ℝ => (series m (t • X)).det * series m ((1-t) • X.trace)
  have hj (t : ℝ) : Jet t f 0 := by
    have hd := (seriesJet X hx t).det_trace
    have h : Jet t (fun s => series m ((1-s) • X.trace))
        (-(X.trace * series m ((1-t) • X.trace))) := by
      have hs := seriesJet X.trace ht (1-t)
      exact jet_reverse hs
    have e := hd.mul h
    rw [mul_assoc,mul_neg,← mul_assoc _ X.trace,mul_comm _ X.trace,mul_assoc,add_neg_cancel] at e
    exact e
  simpa [f,series_zero] using jetConstant hj
end Determinant

lemma expSeriesC_eq {R : Type} [Ring R] [Algebra ℂ R] [Algebra ℝ R]
    [IsScalarTower ℝ ℂ R] (d : ℕ) (X : R) :
    expSeriesC d X = Mehler.series d X := by
  unfold expSeriesC Mehler.series
  apply Finset.sum_congr rfl
  intro k _
  simpa using (IsScalarTower.algebraMap_smul ℂ ((k.factorial : ℝ)⁻¹) (X^k))

lemma centralForm_two (B : Fin (2*m) → Fin (2*m) → Coef r) (i j : Fin r) :
    Mehler.Two (m := m) (centralForm B i j) := by
  change twoForm _ ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ (M := Mehler.V m))) ^ 2
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (by
      rw [sq]
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _))

lemma scaled_nil (B : Fin (2*m) → Fin (2*m) → Coef r) (z : ℂ) :
    (z • centralForm B)^(m+1) = 0 ∧ (z • (centralForm B).trace)^(m+1) = 0 := by
  rw [smul_pow,smul_pow]
  have hx : (centralForm B)^(m+1) = 0 :=
    Mehler.matrix_nil (m := m) _ (Mehler.reduce_two _ (centralForm_two B))
  have ht : (centralForm B).trace ∈ Mehler.J m :=
    Submodule.sum_mem _ fun i _ => Ideal.subset_span (centralForm_two B i i)
  have he : (centralForm B).trace^(m+1) = 0 :=
    Mehler.J_nil (Ideal.pow_mem_pow ht _)
  rw [hx,he,smul_zero,smul_zero]
  exact ⟨rfl,rfl⟩

lemma det_todd_series (B : Fin (2*m) → Fin (2*m) → Coef r) :
    (tdSeries m (centralForm B)).det =
    (ahSeries m (centralForm B)).det *
      expSeriesC m ((Characteristic.normFactor / 2) • (centralForm B).trace) := by
  have hx := (scaled_nil B 1).1
  rw [one_smul] at hx
  obtain ⟨h,h'⟩ := scaled_nil B (Characteristic.normFactor / 2)
  rw [← nil_todd _ hx,det_mul,expSeriesC_eq,expSeriesC_eq]
  erw [det_series _ h
    (by rw [Matrix.trace_smul]; exact h'),Matrix.trace_smul]
  rfl

lemma todd_split (B : Fin (2*m) → Fin (2*m) → Coef r) :
    todd (matrixForm B) = (Z (2*m)).val (ahSeries m (centralForm B)).det *
      lineFactor (matrixForm B).trace := by
  have e : (Z (2*m)).val.mapMatrix (centralForm B) = matrixForm B := rfl
  rw [← e,todd_central_det,show 2*m/2 = m by omega,det_todd_series,map_mul]
  simp only [expSeriesC,lineFactor,map_sum,map_pow,map_smul,AddMonoidHom.map_trace]
  rfl

lemma root_exact {R : Type} [CommRing R] [Algebra ℂ R] (J : Ideal R)
    (hj : ∀ x ∈ J^(m+1), x = 0) (a : R) (ha : a-1 ∈ J) :
    1 + (fun y : R => (1/2 : ℂ) • (a^2 - 1 - y^2))^[m] 0 = a := by
  let f := fun y : R => (1/2 : ℂ) • (a^2 - 1 - y^2)
  have step (k : ℕ) : (f^[k] 0) - (a-1) ∈ J^(k+1) := by
    induction k with
    | zero => simpa using J.neg_mem ha
    | succ k ih =>
      let y := f^[k] 0
      have hy : y - (a-1) ∈ J := Ideal.pow_le_self (by omega : k+1 ≠ 0) ih
      have hy' : y ∈ J := by simpa using J.add_mem hy ha
      let c := algebraMap ℂ R (1/2)
      have hc : c*2 = 1 := by
        unfold c
        rw [← map_ofNat (algebraMap ℂ R) 2, ← map_mul]
        norm_num
      have e : f y - (a-1) = -c * ((y-(a-1)) * (y+(a-1))) := by
        unfold f
        rw [Algebra.smul_def]
        change c * _ - _ = _
        linear_combination (a-1) * hc
      rw [Function.iterate_succ_apply',e,pow_succ _ (k+1)]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ih (J.add_mem hy' ha))
  rw [sub_eq_zero.mp (hj _ (step m))]
  abel

open private det_mem from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Mehler
lemma ah_det_mem (B : Fin (2*m) → Fin (2*m) → Coef r) :
    (ahSeries m (centralForm B)).det - 1 ∈ Mehler.J m := by
  let J : Ideal (Z (2*m)) := Mehler.J m
  let q := Ideal.Quotient.mkₐ ℂ J
  have h : q.mapMatrix (centralForm B) = 0 := by
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (centralForm_two B i j))
  have e : q.mapMatrix (ahSeries m (centralForm B)) = 1 := by
    unfold ahSeries
    simp only [map_sum,map_sub,map_pow,map_smul,h,map_one,smul_zero]
    rw [Finset.sum_range_succ']
    simp [Finset.sum_range_succ',pow_succ]
  exact det_mem (Mehler.J m) _ e

lemma ahat_eq (B : Fin (2*m) → Fin (2*m) → Coef r)
    (C : Fin (2*m) → Fin (2*m) → Coef (2*m))
    (hd : (ahSeries m (centralForm C)).det = (ahSeries m (centralForm B)).det^2) :
    ahat (matrixForm C) = (Z (2*m)).val (ahSeries m (centralForm B)).det := by
  let v := (Z (2*m)).val
  have eq : v (ahSeries m (centralForm C)).det =
      detEven (ahSeries m (matrixForm C)) := by
    have he : ahSeries m (matrixForm C) = v.mapMatrix (ahSeries m (centralForm C)) := by
      simp only [ahSeries,map_sum,map_sub,map_smul,map_pow,map_one]
      rfl
    rw [he,Matrix.det_apply,detEven,map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Fin.prod_ofFn]
    change v ((Equiv.Perm.sign σ : ℤ) • _) = _
    rw [map_zsmul,map_list_prod,List.map_ofFn,Int.cast_smul_eq_zsmul]
    rfl
  let a := (ahSeries m (centralForm B)).det
  have hr := root_exact (R := Z (2*m)) (m := m) (Mehler.J m)
    (fun _ h => Mehler.J_nil h) a (ah_det_mem B)
  have hi (k : ℕ) :
      v ((fun y => (1/2 : ℂ) • (a^2 - 1 - y^2))^[k] 0) =
        (fun y => (1/2 : ℂ) • (v (a^2) - 1 - y^2))^[k] 0 := by
    induction k with
    | zero => exact map_zero _
    | succ k ih =>
      simp only [Function.iterate_succ_apply',map_smul,map_sub,map_one,ih,map_pow]
  rw [hd] at eq
  have h := congrArg v hr
  erw [map_add,map_one,hi,eq] at h
  exact h

section Blocks
variable {R : Type} [CommRing R] [Algebra ℂ R]
local notation "Mat" => Matrix (Fin r) (Fin r) R

lemma ah_semiconj {S : Type} [Ring S] [Algebra ℂ S] {L X Y : S}
    (h : SemiconjBy L X Y) (d : ℕ) :
    SemiconjBy L (ahSeries d X) (ahSeries d Y) := by
  have hs {f g : ℕ → S} (hf : ∀ k, SemiconjBy L (f k) (g k)) :
      SemiconjBy L (∑ k ∈ Finset.range (d+1), f k) (∑ k ∈ Finset.range (d+1), g k) := by
    rw [SemiconjBy,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => hf k
  unfold ahSeries
  apply hs
  intro j
  apply SemiconjBy.pow_right
  apply SemiconjBy.sub_right (by simp [SemiconjBy])
  apply hs
  intro k
  exact ((h.smul_right _).pow_right _).smul_right _

lemma ah_blocks (d : ℕ) (A D : Mat) :
    ahSeries d (fromBlocks A 0 0 D) =
    fromBlocks (ahSeries d A) 0 0 (ahSeries d D) := by
  have hs (f g : ℕ → Mat) :
      (∑ k ∈ Finset.range (d+1), fromBlocks (f k) 0 0 (g k)) =
      fromBlocks (∑ k ∈ Finset.range (d+1), f k) 0 0 (∑ k ∈ Finset.range (d+1), g k) := by
    ext (i|i) (j|j) <;> simp [Matrix.sum_apply]
  have he (a b : Mat) : 1 - fromBlocks a 0 0 b = fromBlocks (1-a) 0 0 (1-b) := by
    ext (i|i) (j|j) <;> simp [Matrix.one_apply]
  simp only [ahSeries,fromBlocks_smul,smul_zero,fromBlocks_diagonal_pow,hs,he]

lemma ah_neg_transpose (d : ℕ) (A : Mat) :
    ahSeries d (-Aᵀ) = (ahSeries d A)ᵀ := by
  simp only [ahSeries,transpose_sum,transpose_smul,transpose_pow,transpose_sub,
    transpose_one,smul_neg,Even.neg_pow (even_two_mul _)]

lemma det_real_block (d : ℕ) (A D : Mat) (h : Aᵀ = -A) (hd : Dᵀ = D) :
    (ahSeries d (fromBlocks A (-D) D A)).det = (ahSeries d (A + Complex.I • D)).det ^ 2 := by
  let L := fromBlocks (1 : Mat) (Complex.I • (1 : Mat)) (1 : Mat) (-Complex.I • (1 : Mat))
  let K := fromBlocks (1 : Mat) (1 : Mat) (-Complex.I • (1 : Mat)) (Complex.I • (1 : Mat))
  have hk : L * ((1/2 : ℂ) • K) = 1 := by
    rw [Matrix.mul_smul]
    simp only [L,K,fromBlocks_multiply,Matrix.mul_smul,mul_one,
      smul_smul,neg_mul,mul_neg,Complex.I_mul_I,neg_neg,neg_one_smul,add_neg_cancel,
      fromBlocks_smul,smul_zero,one_smul]
    rw [← two_smul ℂ,smul_smul,show (1/2 : ℂ)*2 = 1 by norm_num,one_smul,fromBlocks_one]
  have hu : IsUnit L.det := IsUnit.of_mul_eq_one ((1/2 : ℂ) • K).det (by rw [← det_mul,hk,det_one])
  let B := A + Complex.I • D
  have he : SemiconjBy L (fromBlocks A (-D) D A) (fromBlocks B 0 0 (-Bᵀ)) := by
    simp only [SemiconjBy,L,B,fromBlocks_multiply,transpose_add,transpose_smul,h,hd,
      Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,zero_mul,zero_add,add_zero,
      neg_mul,mul_neg,one_smul,neg_smul,smul_neg,smul_add,smul_smul,Complex.I_mul_I]
    congr 1 <;> abel
  have e := congrArg Matrix.det (ah_semiconj he d).eq
  rw [det_mul,det_mul,ah_blocks,ah_neg_transpose,det_fromBlocks_zero₂₁,det_transpose,
    ← sq,mul_comm _ L.det] at e
  exact hu.mul_left_cancel e
end Blocks

def pairEquiv (h : Even n) : Fin (n/2) ⊕ Fin (n/2) ≃ Fin n where
  toFun := Sum.elim first second
  invFun i :=
    let j : Fin (n/2) := ⟨i.val/2,by obtain ⟨k,hk⟩ := h; omega⟩
    if i.val % 2 = 0 then .inl j else .inr j
  left_inv := by
    rintro (j|j) <;> simp [first,second,Fin.ext_iff]; omega
  right_inv := by
    intro i
    dsimp
    split <;> apply Fin.ext <;> simp [first,second] <;> omega

lemma twoForm_neg (f : Fin n → Fin n → ℂ) :
    twoForm (fun i j => -f i j) = -twoForm f := by
  simp [twoForm,neg_div,Finset.sum_neg_distrib]

lemma twoForm_add (f g : Fin n → Fin n → ℂ) :
    twoForm (fun i j => f i j + g i j) = twoForm f + twoForm g := by
  simp [twoForm,add_div,add_smul,Finset.sum_add_distrib]

lemma det_paired (h : Even n) (B : Fin n → Fin n → KahlerLift.CM n)
    (hb : ∀ i j, (B i j)ᴴ = -B i j) (d : ℕ) :
    (ahSeries d (centralForm (realArray h B))).det =
      (ahSeries d (centralForm B)).det ^ 2 := by
  let A := centralForm (fun i j => (B i j).map fun z => (z.re : ℂ))
  let D := centralForm (fun i j => (B i j).map fun z => (z.im : ℂ))
  have hs (i j : Fin n) (a b : Fin (n/2)) :
      star (B i j b a) = -B i j a b := congrArg (fun M => M a b) (hb i j)
  have ea : Aᵀ = -A := by
    ext a b
    change twoForm (fun i j => ((B i j b a).re : ℂ)) =
      -twoForm (fun i j => ((B i j a b).re : ℂ))
    rw [← twoForm_neg]
    congr 1
    funext i j
    simpa using congrArg (fun z : ℂ => (z.re : ℂ)) (hs i j a b)
  have ed : Dᵀ = D := by
    ext a b
    change twoForm (fun i j => ((B i j b a).im : ℂ)) =
      twoForm (fun i j => ((B i j a b).im : ℂ))
    congr 1
    funext i j
    simpa using congrArg (fun z : ℂ => (z.im : ℂ)) (hs i j a b)
  have eb : centralForm B = A + Complex.I • D := by
    ext a b
    change twoForm (fun i j => B i j a b) =
      twoForm (fun i j => ((B i j a b).re : ℂ)) +
        Complex.I • twoForm (fun i j => ((B i j a b).im : ℂ))
    rw [← twoForm_smul,← twoForm_add]
    simp [mul_comm Complex.I]
  let φ := reindexAlgEquiv ℂ (Z n) (pairEquiv h).symm
  have ec : φ (centralForm (realArray h B)) = fromBlocks A (-D) D A := by
    ext (a|a) (b|b) <;> 
      simp [φ,coe_reindexAlgEquiv,reindex_apply,pairEquiv,first,second,
        centralForm,realArray,KahlerLift.realify,A,D,
        show (2*a.val+1)/2=a.val by omega,show (2*b.val+1)/2=b.val by omega,
        twoForm_neg]
  have e (X : Matrix (Fin n) (Fin n) (Z n)) : φ (ahSeries d X) = ahSeries d (φ X) := by
    simp only [ahSeries,map_sum,map_sub,map_one,map_smul,map_pow]
  rw [← det_reindex_self (pairEquiv h).symm,← coe_reindexAlgEquiv ℂ]
  change (φ (ahSeries d _)).det = _
  erw [e,ec,det_real_block d A D ea ed,eb]
  rfl

theorem rootFormula (m : ℕ) : RootFormula m := by
  intro B hb
  rw [spinFactor,todd_split,ahat_eq B _ (det_paired _ B hb m)]

end IndexGeometry.GEO12.D01_10
end

noncomputable section
namespace IndexGeometry.GEO12.D01_10
open SupertraceDensity Getzler Matrix
open Forms Geometry Kahler C0504.Direct.Local TensorCalculus Transport.Native
open scoped Matrix Matrix.Norms.Elementwise _root_.Manifold Topology
variable {M : Manifold} {A : ComplexAtlas M} {g : RiemannianMetric M}
  {W : SmoothBundle M ℂ} {x : M} {E F : Adapted A g}
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def transition (E F : Adapted A g) (x : M) : Coef M.dim :=
  Matrix.of fun i j => (g.g x (E.b x i) (F.b x j) : ℂ)

lemma transition_det (hk : IsKahler A g) (he : x ∈ E.U) (hf : x ∈ F.U) :
    (transition E F x).det = 1 := by
  obtain ⟨L,_,_,hL⟩ := KahlerLift.canonical M.dim (dimEven A)
  obtain ⟨B,z,hb,_⟩ := (hL _ (changeUnit hk he hf)).1
  have e : transition E F x =
      Complex.ofRealHom.mapMatrix (KahlerLift.realify (dimEven A) (change E F x)) := by
    ext i j
    exact congrArg Complex.ofReal (realMatrix hk he (dimEven A) (F.b x) (F.pair x hf) i j).symm
  rw [e,← RingHom.map_det,spin_det hb,map_one]

lemma expand_skew (he : x ∈ E.U) (F : Adapted A g) (f : Tangent M x → Tangent M x → ℂ)
    (ha : ∀ u v w, f (u + v) w = f u w + f v w)
    (hs : ∀ (c : ℝ) u v, f (c • u) v = (c : ℂ) * f u v)
    (hk : ∀ u v, f u v = - f v u) (a b : Fin M.dim) :
    f (F.b x a) (F.b x b) =
      ∑ i, ∑ j, transition E F x i a * transition E F x j b * f (E.b x i) (E.b x j) := by
  have l (w : Tangent M x) (p : Fin M.dim) :
      f (F.b x p) w = ∑ i, transition E F x i p * f (E.b x i) w := by
    let L : Tangent M x →ₗ[ℝ] ℂ :=
      { toFun := fun v => f v w
        map_add' := fun u v => ha u v w
        map_smul' := fun c u => by simp [hs,Complex.real_smul] }
    have e := congrArg L (C0504.expand _ (E.onb x he) (F.b x p))
    rw [map_sum] at e
    simp only [map_smul,Complex.real_smul] at e
    exact e.symm
  rw [l]
  apply Finset.sum_congr rfl
  intro i _
  rw [hk,l,← Finset.sum_neg_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hk (E.b x j)]
  ring

lemma curv_pair (hk : IsKahler A g) (he : x ∈ E.U)
    (u v : Tangent M x) (j : Idx M) :
    curvature g (extend x u) (extend x v) (fun y => E.b y (second j)) x =
    complexStructure A x (curvature g (extend x u) (extend x v) (axisE E j) x) := by
  have h (w z : Tangent M x) :
      nabla g (extend x w) (nabla g (extend x z) (fun y => E.b y (second j))) x =
      complexStructure A x (nabla g (extend x w) (nabla g (extend x z) (axisE E j)) x) := by
    have e : nabla g (extend x z) (fun y => E.b y (second j)) =ᶠ[𝓝 x]
        Kahler.J A (nabla g (extend x z) (axisE E j)) :=
      Filter.eventuallyEq_of_mem (E.opened.mem_nhds he) fun y hy => pairD hk hy _ j
    rw [nabla_congr g _ e]
    have ho := E.opened.inter (isOpen_extChartAt_source (I := M.model) x)
    exact parallelJ A g hk ho
      (nabla_smooth g ho ((extend_smooth x z).mono Set.inter_subset_right)
        ((E.smooth _).mono Set.inter_subset_left)) ⟨he,mem_extChartAt_source x⟩ _
  rw [curvature,curvature,h,h,map_sub,map_sub]
  exact congrArg (_ - ·) (pairD hk he _ j)

def rCoord (E : Adapted A g) (x : M) (k : Idx M) (u v w : Tangent M x) : ℂ :=
  (rm g x u v w (E.b x (first k)) : ℂ) + Complex.I * (rm g x u v w (E.b x (second k)) : ℂ)

lemma rCoord_field (E : Adapted A g) (k : Idx M) (u v : Tangent M x)
    {U : Set M} (ho : IsOpen U) (hx : x ∈ U) {Y : TangentField M} (hy : VectorFieldOn M U Y) :
    rCoord E x k u v (Y x) = coord E x k (curvature g (extend x u) (extend x v) Y x) := by
  have e (z : Tangent M x) := representsCurvature M g _
    (ho.inter (isOpen_extChartAt_source x)) _ _ _
    ((extend_smooth x u).mono Set.inter_subset_right)
    ((extend_smooth x v).mono Set.inter_subset_right) (hy.mono Set.inter_subset_left)
    x ⟨hx,mem_extChartAt_source x⟩ z
  simp only [extend_self] at e
  rw [rCoord,coord,← e,← e,g.symm x (E.b x (first k)),g.symm x (E.b x (second k))]

lemma rCoord_pair (hk : IsKahler A g) (he : x ∈ E.U) (k j : Idx M) (u v : Tangent M x) :
    rCoord E x k u v (E.b x (second j)) =
    Complex.I * rCoord E x k u v (E.b x (first j)) := by
  rw [rCoord_field E k u v E.opened he (E.smooth (second j)),
    rCoord_field E k u v E.opened he (E.smooth (first j)),curv_pair hk he]
  simp only [coord,E.pair x he,hk.1,swapJ hk (E.b x (first k)),Complex.ofReal_neg]
  ring_nf
  simp [Complex.I_sq]
  rw [add_comm]
  rfl

lemma rCoord_expand (hk : IsKahler A g) (he : x ∈ E.U) (F : Adapted A g)
    (k l : Idx M) (u v : Tangent M x) :
    rCoord E x k u v (axisE F l x) =
      ∑ j, rCoord E x k u v (axisE E j x) * change E F x j l := by
  have e (z w : Tangent M x) : rm g x u v w z =
      ∑ i, g.g x (E.b x i) w * rm g x u v (E.b x i) z := by
    have s := congrArg (g.g x (curvature g (extend x u) (extend x v) (extend x z) x))
      (C0504.expand _ (E.onb x he) w)
    rw [map_sum] at s
    simp only [map_smul,smul_eq_mul] at s
    rw [lastSkew]
    simp_rw [lastSkew g u v (E.b x _) z,mul_neg,Finset.sum_neg_distrib]
    exact congrArg Neg.neg s.symm
  have t (w : Tangent M x) : rCoord E x k u v w =
      ∑ i, (g.g x (E.b x i) w : ℂ) * rCoord E x k u v (E.b x i) := by
    rw [rCoord,e _ w,e _ w,Complex.ofReal_sum,Complex.ofReal_sum,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [rCoord,Complex.ofReal_mul,Complex.ofReal_mul]
    ring
  rw [t,sumPairs A]
  apply Finset.sum_congr rfl
  intro i _
  rw [rCoord_pair hk he,C0504.Direct.Local.change,Matrix.of_apply,coord]
  unfold axisE
  ring

lemma tangent_change (hk : IsKahler A g) (he : x ∈ E.U) (hf : x ∈ F.U)
    (a b : Fin M.dim) :
    tangentArray F x a b =
      (change E F x)ᴴ * transformInputs (transition E F x) (tangentArray E x) a b *
        change E F x := by
  let u := F.b x a
  let v := F.b x b
  have e (k j : Idx M) :
      transformInputs (transition E F x) (tangentArray E x) a b k j =
      rCoord E x k u v (axisE E j x) := by
    let f := fun p q => rCoord E x k p q (axisE E j x)
    have ha : ∀ p q w, f (p+q) w = f p w + f q w := by
      intros; simp only [f,rCoord,rm_add,Complex.ofReal_add]; ring
    have hs : ∀ (c : ℝ) p q, f (c • p) q = (c : ℂ) * f p q := by
      intros; simp only [f,rCoord,rm_smul,Complex.ofReal_mul]; ring
    have hw : ∀ p q, f p q = -f q p := by
      intro p q
      simp only [f,rCoord,firstSkew M g x p q,Complex.ofReal_neg]
      ring
    rw [show rCoord E x k u v (axisE E j x) = _ from expand_skew he F f ha hs hw a b]
    simp only [transformInputs,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      tangentArray,Matrix.of_apply,f,axisE,rCoord_field E k _ _ E.opened he (E.smooth _)]
    rfl
  ext k l
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  have e' (i : Idx M) :
      (transformInputs (transition E F x) (tangentArray E x) a b * change E F x) i l =
      coord E x i (curvature g (extend x u) (extend x v) (axisE F l) x) := by
    rw [Matrix.mul_apply]
    simp_rw [e]
    rw [← rCoord_expand hk he]
    exact rCoord_field E i u v F.opened hf (F.smooth _)
  simp only [e']
  simp only [Matrix.conjTranspose_apply,C0504.Direct.Local.change,Matrix.of_apply,completeness hk he,
    tangentArray,axisE,← F.pair x hf]
  rfl

lemma coefficient_bilinear (D : W.Connection) (x : M) (i j : Fin W.rank) :
    ∃ L : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℂ,
      ∀ p q, Characteristic.bundleMatrix D x p q i j = L q p - L p q := by
  let s : Sec W := fun y => (W.coord x y).symm (Pi.single j 1)
  let U := W.patch x ∩ (extChartAt M.model x).source
  have ho : IsOpen U := (W.opened x).inter (isOpen_extChartAt_source x)
  have hx : x ∈ U := ⟨W.covers x,mem_extChartAt_source x⟩
  have hs : W.SectionOn U s := fun a k =>
    (W.transition a x (Pi.single j 1) k).mono fun y hy => ⟨hy.2,hy.1.1⟩
  let N := fun v => bundleNabla D (extend x v) s
  have hn (v) : W.SectionOn U (N v) :=
    D.smooth U ho s _ hs ((extend_smooth x v).mono Set.inter_subset_right)
  let B : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] RestrictScalars ℝ ℂ (W.fiber x) :=
    { toFun := fun v => D.D (N v) x
      map_add' := by
        intro v w
        have e : N (v+w) = fun y => N v y + N w y := by
          funext y
          have h : extend x (v+w) y = extend x v y + extend x w y := by
            unfold extend Geometry.components; erw [map_add,map_add]
          unfold N bundleNabla covD
          rw [h,map_add]
        rw [e]
        exact D.add U ho _ _ (hn v) (hn w) x hx
      map_smul' := by
        intro c v
        have e : N (c • v) = fun y => (c : ℂ) • N v y := by
          funext y
          have h : extend x (c • v) y = c • extend x v y := by
            unfold extend Geometry.components; erw [map_smul,map_smul]
          unfold N bundleNabla covD
          rw [h,map_smul]
          rfl
        rw [e]
        apply LinearMap.ext
        intro p
        have h := D.leibniz U ho (fun _ => (c : ℂ)) _ contMDiffOn_const (hn v) x hx p
        simp only [mfderiv_const,_root_.zero_apply] at h
        change _ = (0 : ℂ) • N v x + _ at h
        rw [zero_smul,zero_add] at h
        exact h }
  let proj : RestrictScalars ℝ ℂ (W.fiber x) →ₗ[ℝ] ℂ :=
    { toFun := fun z => W.coord x x z i
      map_add' := by
        intro z w
        rw [map_add]; rfl
      map_smul' := by
        intro c z
        change W.coord x x ((c : ℂ) • (@id (W.fiber x) z)) i = c • W.coord x x z i
        rw [map_smul,Pi.smul_apply,Complex.real_smul]; rfl }
  refine ⟨(LinearMap.compRight ℝ proj) ∘ₗ B, fun p q => ?_⟩
  unfold Characteristic.bundleMatrix
  simp only [Matrix.of_apply,RCLike.re_to_complex,RCLike.im_to_complex,mul_comm Complex.I,
    Complex.re_add_im]
  have e : bundleCurvature D (extend x p) (extend x q) s x =
      (B q p : W.fiber x) - (B p q : W.fiber x) := by
    unfold bundleCurvature bundleNabla covD
    rw [extend_self,extend_self,bracket_extend x _ _ x hx.2,map_zero]
    exact sub_zero _
  change W.coord x x (bundleCurvature D (extend x p) (extend x q) s x) i = _
  rw [e,map_sub]
  rfl

lemma coefficient_change (D : W.Connection) (he : x ∈ E.U) (F : Adapted A g) :
    coefficientArray D F x = transformInputs (transition E F x) (coefficientArray D E x) := by
  funext a b
  ext i j
  obtain ⟨L,hL⟩ := coefficient_bilinear D x i j
  let f := fun p q => Characteristic.bundleMatrix D x p q i j
  have ha : ∀ p q w, f (p+q) w = f p w + f q w := by
    intros; simp only [f,hL,map_add,LinearMap.add_apply]; abel
  have hs : ∀ (c : ℝ) p q, f (c • p) q = (c : ℂ) * f p q := by
    intros; simp [f,hL,Complex.real_smul,mul_sub]
  have hw : ∀ p q, f p q = -f q p := by
    intros; simp [f,hL]
  simp only [transformInputs,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact expand_skew he F f ha hs hw a b

theorem integrand_independent (hk : IsKahler A g) (D : W.Connection)
    (he : x ∈ E.U) (hf : x ∈ F.U) : integrand D E x = integrand D F x := by
  have h := changeUnit hk he hf
  have e := top_change (transition E F x) (transition_det hk he hf)
    h (mul_eq_one_comm.mp h) (tangentArray E x) (coefficientArray D E x)
  simp_rw [← coefficient_change D he F,← tangent_change hk he hf] at e
  exact e

theorem canonicalDensity : Specs.IndexGeometry.GEO12.D01_10.canonicalDensity := by
  intro M _ A g hk W _ _ D _ _ x Q hc F hf
  obtain ⟨E,he,h⟩ := density_in_frame (rootFormula A.n) hc
  exact h.trans (integrand_independent hk D he hf)

end IndexGeometry.GEO12.D01_10
end
