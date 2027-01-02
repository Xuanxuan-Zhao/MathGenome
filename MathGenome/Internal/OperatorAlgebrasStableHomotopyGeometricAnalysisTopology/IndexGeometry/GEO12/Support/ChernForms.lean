import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.Cartan
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInvariantRules
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDeRham
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C3_4
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ChernForms
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DeRhamCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernPoly

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ChernPrincipalComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ChernComplexification
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ChernTransgression

noncomputable section
namespace IndexGeometry.GEO12.ChernForms
open Forms DeRhamCompare JointTopology.ProjectiveFormula
open Characteristic Polynomial
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem normalized : normalization := by
  intro r k A
  exact ChernTransgression.detCoeff A

theorem line_normalization : line := by
  intro A
  simp [chernPoly, Polynomial.coeff_one, formalMatrix, normFactor]

theorem above_rank {r k : ℕ} (A : Mat r) (h : r < k) : chernPoly k A = 0 := by
  rw [normalized r k]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt (JointTopology.Bundles.Chern.laws A A).1 (by simpa using h)

variable {M : Manifold} {q : ℕ}

theorem evaluate_vanishes {r k : ℕ} (F : Curv M r) (P : M → Mat r → ℂ)
    (hp : ∀ x A, P x A = 0) : evaluate F k P = 0 := by
  funext x
  simp [evaluate, polarize, hp, MultilinearMap.mkPiRing_zero]

theorem chern_above_rank {E : SmoothBundle M ℂ} (D : E.Connection) {k : ℕ}
    (hk : E.rank < k) : chern D k = 0 :=
  evaluate_vanishes _ _ (fun _ A => above_rank A hk)

theorem pontryagin_above_rank {E : SmoothBundle M ℝ} (D : E.Connection) {j : ℕ}
    (hj : E.rank < 2*j) : pontryagin D j = 0 := by
  unfold pontryagin
  apply evaluate_vanishes
  intro x A
  rw [above_rank A hj, mul_zero]

theorem first_coefficient {r : ℕ} (A : Mat r) :
    chernPoly 1 A = normFactor * Matrix.trace A := by
  rw [normalized r 1, JointTopology.Bundles.Chern.total,
    Matrix.coeff_det_one_add_X_smul_one, Matrix.trace_smul]
  rfl

theorem polarize_conjugate {r k : ℕ} (g : (Mat r)ˣ) (A : Fin k → Mat r) :
    polarize k (chernPoly k) (fun i => g.val * A i * g.inv) =
      polarize k (chernPoly k) A := by
  exact ChernTransgression.polarizeInvariant ChernTransgression.detInvariant g A

theorem evaluate_conjugate {r : ℕ} (k : ℕ) (F : Curv M r) (g : M → (Mat r)ˣ) :
    evaluate (fun x u v => (g x).val * F x u v * (g x).inv) k (fun _ => chernPoly k) =
      evaluate F k (fun _ => chernPoly k) := by
  funext x
  simp only [evaluate, polarize_conjugate]

private theorem rep_iff (x : Cl M ℂ q) (b : SC M ℂ q) :
    Rep x (fun s => b (Finsupp.single s 1)) ↔
      ∃ z : Z ℂ M q, classOf z = x ∧ representative M ℂ q z = b := by
  constructor
  · rintro ⟨z,hz,h⟩
    refine ⟨z,hz,co_ext fun s => ?_⟩
    change restrictIntegral ℂ (TopCat.of M) q
      (P202Specs.CupProduct.cocycleValue ℂ (TopCat.of M) q z) _ = _
    rw [restrict_single]
    exact h s
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,hz,fun s => (restrict_single
      (P202Specs.CupProduct.cocycleValue ℂ (TopCat.of M) q z) s).symm⟩

theorem evaluate_numbers : numbers := by
  intro F hf M h
  constructor
  · intro p q a b x y ha hb r
    obtain ⟨u,hu,eu⟩ := (rep_iff x _).mp ha.2
    obtain ⟨v,hv,ev⟩ := (rep_iff y _).mp hb.2
    obtain ⟨w,hw,ew⟩ := product_representative r u v
    obtain ⟨c,hc,dc,ec⟩ := hf.products M h p q a b ha.1 hb.1
    obtain ⟨t,et⟩ := representative_surjective _ (hf.cocycle M h _ c dc)
    refine ⟨c,hc,dc,(rep_iff _ _).mpr ⟨t,?_,et⟩⟩
    rw [hu,hv] at hw
    rw [← hw, classOf_eq, et, ew, eu, ev]
    exact ec
  · intro o P z hz a x ha c hc
    obtain ⟨u,hu,eu⟩ := (rep_iff x _).mp ha.2
    obtain ⟨v,hv,ev⟩ := (rep_iff x c).mp hc
    have eq := (classOf_eq u v).mp (hu.trans hv.symm)
    rw [eu,ev] at eq
    rw [← (hf.integral M h o P z hz a ha.1.1).2]
    exact sub_eq_zero.mp (coboundary_eval eq hz.1)

open P202Specs.CohomologyPairs
open P202Specs.CupProduct (cocycleValue)
open JointTopology.Bundles.BDeRham JointTopology.OrientedTorus

private theorem rep_single {K : Type} [RCLike K] (z : Z K M q)
    (s : P202Specs.SingularChains.Simplex (TopCat.of M) q) :
    representative M K q z (Finsupp.single s 1) =
      cocycleValue K (TopCat.of M) q z (Finsupp.single s 1) :=
  restrict_single (cocycleValue K (TopCat.of M) q z) s

theorem same_image_exact {F : Family ℂ} (hf : Comparison F) {h : Closed M}
    {a b : ScalarForm M ℂ q} {x : Cl M ℤ q}
    (ha : IntegralImage F h a x) (hb : IntegralImage F h b x) :
    Exact q (a - b) := by
  obtain ⟨y,⟨da,ra⟩,ey⟩ := ha
  obtain ⟨w,⟨db,rb⟩,ew⟩ := hb
  obtain ⟨f,hr⟩ := rep_exists x
  have eq : y = w := rep_unique (ey f hr) (ew f hr)
  obtain ⟨u,hu,eu⟩ := (rep_iff y _).mp ra
  obtain ⟨v,hv,ev⟩ := (rep_iff w _).mp rb
  apply (hf.reflects M h q a b da db).mp
  rw [← eu, ← ev, ← classOf_eq, hu, hv, eq]

open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue)
open Geo0702.Cohomology.Spec
open private realRep from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BDeRham
open private changeRep from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C3_4

/-- Keep the explicit representative map used for the comparisonValue bridge. -/
theorem real_comparison : Comparison realComparison where
  cocycle _ h _ := real_cocycle h
  reflects _ h _ _ _ := real_reflects h
  onto _ h _ := real_onto h
  linear _ h _ _ _ k := real_linear h k
  points _ h := real_points h
  natural _ _ h k f hf _ := real_natural h k f hf
  products _ h _ _ _ _ := real_products h
  integral N hn o P z hz a ha := by
    have d := top_closed hn a ha
    obtain ⟨s,hs⟩ := smooth_representative z hz.1
    refine ⟨d, ?_⟩
    rw [evaluate_real hn d z s hs]
    apply FundamentalIntegration.evaluation N hn o P z hz s hs a ha
    exact transport_eval a ha

theorem canonical_comparison : Comparison (complexify realComparison) :=
  complex_comparison real_comparison

/-- Pass from TOP-06's real comparison of an intrinsic closed form to
GEO-12's complex comparison, with the integral class unchanged. -/
theorem of_real_comparison (h : Closed M)
    (w : (canonicalCalculusValue M.presentation).val.closed q)
    (x : Cl M ℤ q) (G : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom)
    (hw : comparisonValue M.presentation q (deRhamClassValue M.presentation q w) =
      absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom G (TopCat.of M) (q : ℤ) x) :
    IntegralImage (complexify realComparison) h (combine (fromIntrinsic w.val) 0) x := by
  obtain ⟨y,hy⟩ := changeRep (K := ℂ) q x
  obtain ⟨f,hf⟩ := rep_exists x
  obtain ⟨v,hv,ev⟩ := hy f hf
  obtain ⟨z,hz,ez⟩ := hf
  obtain ⟨u,hu,eu⟩ := realRep (Int.castRingHom ℝ) G (TopCat.of M) q z
  have huv : projectCo Complex.reCLM (representative M ℂ q v) = representative M ℝ q u ∧
      projectCo Complex.imCLM (representative M ℂ q v) = 0 := by
    constructor <;> apply co_ext <;> intro s <;>
      simp [rep_single,ev,eu,ez]
  have da := native_closed h w
  have hz0 := real_comparison.linear M h q _ _ (-1) da da
  simp only [neg_smul,one_smul,neg_add_cancel,sub_zero] at hz0
  have dc : DeRham (combine (fromIntrinsic w.val) 0) 0 :=
    (closed_parts _).mpr (by simp [da,hz0.1])
  obtain ⟨t,et⟩ := representative_surjective _ (canonical_comparison.cocycle M h _ _ dc)
  refine ⟨y,⟨dc,(rep_iff _ _).mpr ⟨t,?_,et⟩⟩,hy⟩
  change classOf v = y at hv
  rw [← hv,classOf_eq,et,boundary_parts]
  simp only [complexify,part_re,part_im,projectCo_sub,projectCo_re,projectCo_im,
    huv.1,huv.2,sub_zero]
  refine ⟨?_,hz0.2⟩
  rw [native_apply h w, intrinsic, hw, ← hz, hu, realize, ← classOf_eq, class_liftClass]

open Finset
open private count_slots from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ChernTransgression

open JointTopology.Bundles InvariantData
open Specs.Geo0702.Core.Principal
open Specs.Geo0702.Euler.ExteriorCalculus

theorem polarize_diagonal {r k : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    (T : MultilinearMap ℝ (fun _ : Fin k => E) ℝ)
    (hs : ∀ (σ : Equiv.Perm (Fin k)) v, T (v ∘ σ) = T v)
    (ρ : E →ₗ[ℝ] Mat r) (P : Mat r → ℂ)
    (h : ∀ v, P (ρ v) = (T (fun _ => v) : ℂ)) (v : Fin k → E) :
    polarize k P (ρ ∘ v) = (T v : ℂ) := by
  have e := count_slots (k := k) (fun a => (T (v ∘ a) : ℂ))
  simp only [hs, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at e
  unfold polarize
  apply (div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero k : (Nat.factorial k : ℂ) ≠ 0)).mpr
  rw [mul_comm]
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro s _
  rw [show ∑ i ∈ s, (ρ ∘ v) i = ρ (∑ i ∈ s, v i) by rw [map_sum]; rfl, h]
  rw [T.map_sum_finset (fun _ => v) (fun _ => s), Complex.ofReal_sum]
  rfl

theorem polarize_chern {r k : ℕ} {d : ℕ} {G : Type} [TopologicalSpace G] [Group G]
    {L : SmoothManifolds.SmoothManifold d .euclidean G} {H : LieStructure L}
    (Q : homogeneous H k)
    (ρ : PrincipalLieAlgebra L →ₗ[ℝ] Mat r)
    (h : ∀ v, (Q.val v : ℂ) = (Chern.total (ρ v)).coeff k)
    (v : Fin k → PrincipalLieAlgebra L) :
    polarize k (chernPoly k) (ρ ∘ v) = (@polarization d k G _ _ L H Q v : ℂ) := by
  obtain ⟨hd,hs,_⟩ := InvariantRules.polarizationRule Q
  apply polarize_diagonal (E := PrincipalLieAlgebra L) (r := r) (k := k) (@polarization d k G _ _ L H Q) hs
  intro a
  rw [normalized r k, hd, h]

theorem basis_alternate {n m : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin n) ℝ V) (z : (Fin m → Fin n) → ℂ) (a : Fin m → Fin n) :
    MultilinearMap.alternatization
      (∑ j : Fin m → Fin n,
        (MultilinearMap.mkPiRing ℝ (Fin m) (z j)).compLinearMap
          (fun i => b.coord (j i))) (fun i => b (a i)) =
      ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • z (a ∘ σ) := by
  rw [MultilinearMap.alternatization_apply]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  simp only [MultilinearMap.domDomCongr_apply, _root_.sum_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply]
  rw [sum_eq_single (a ∘ σ)]
  · simp
  · intro j _ hj
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
    rw [prod_eq_zero (mem_univ i) (by
      simp [Module.Basis.coord_apply, Finsupp.single_apply]
      exact Ne.symm hi), zero_smul]
  · simp

/-- Chart components before alternation, including the exterior normalization. -/
def paired {r : ℕ} (F : Curv M r) (k : ℕ) (P : Mat r → ℂ) (x : M)
    (a : Fin (2*k) → Fin M.dim) : ℂ :=
  (polarize k P fun i =>
    F x (Geometry.basis x (a ⟨2*i.val, by omega⟩))
        (Geometry.basis x (a ⟨2*i.val+1, by omega⟩))) / 2^k

theorem evaluate_basis {r k : ℕ} (F : Curv M r) (P : M → Mat r → ℂ) (x : M)
    (a : Fin (2*k) → Fin M.dim) (hk : 2*k ≤ M.dim) :
    Characteristic.evaluate F k P x (fun i => Geometry.basis x (a i)) =
      ∑ σ : Equiv.Perm (Fin (2*k)), Equiv.Perm.sign σ • paired F k (P x) x (a ∘ σ) := by
  unfold Characteristic.evaluate
  rw [if_pos hk]
  exact basis_alternate (Geometry.basis x) (paired F k (P x) x) a

open Equiv
open private blockPerm block_left block_right from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DeRhamCompare

/-- A tail already written as an alternating sum contributes a factorial
which cancels the tail factorial in the binary wedge. -/
theorem collapse_tail {p n : ℕ} {V : Type} (a : (Fin p → V) → ℝ)
    (b : (Fin n → V) → ℝ) (v : Fin (p+n) → V) :
    ((p.factorial : ℝ) * (n.factorial : ℝ))⁻¹ *
      (∑ σ : Perm (Fin (p+n)), ((σ.sign : ℤ) : ℝ) *
        a (fun i => v (σ (Fin.castAdd n i))) *
        ∑ τ : Perm (Fin n), ((τ.sign : ℤ) : ℝ) *
          b (fun i => v (σ (Fin.natAdd p (τ i))))) =
    (p.factorial : ℝ)⁻¹ *
      ∑ σ : Perm (Fin (p+n)), ((σ.sign : ℤ) : ℝ) *
        a (fun i => v (σ (Fin.castAdd n i))) *
        b (fun i => v (σ (Fin.natAdd p i))) := by
  let f := fun σ : Perm (Fin (p+n)) => ((σ.sign : ℤ) : ℝ) *
    a (fun i => v (σ (Fin.castAdd n i))) * b (fun i => v (σ (Fin.natAdd p i)))
  let g := fun τ : Perm (Fin n) => blockPerm (1 : Perm (Fin p)) τ
  have hs (τ : Perm (Fin n)) : (g τ).sign = τ.sign := by
    simp [g, blockPerm, Perm.sign_permCongr, Perm.sign_sumCongr]
  trans ((p.factorial : ℝ) * (n.factorial : ℝ))⁻¹ *
      ∑ σ : Perm (Fin (p+n)), ∑ τ : Perm (Fin n), f (σ * g τ)
  · congr 1
    refine sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    unfold f
    rw [Perm.sign_mul, hs]
    simp only [g, Perm.mul_apply, block_left, block_right, Perm.one_apply,
      Units.val_mul, Int.cast_mul]
    ring
  · rw [Finset.sum_comm]
    have e (τ : Perm (Fin n)) : (∑ σ, f (σ * g τ)) = ∑ σ, f σ :=
      Equiv.sum_comp (Equiv.mulRight (g τ)) f
    simp_rw [e]
    simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ (by positivity)]

section Pairing
variable {V : Type} {k n : ℕ}

def slot (h : n = 2*k) (v : Fin n → V) (i : Fin k) (j : Fin 2) : V :=
  v ⟨2*i.val+j.val, by omega⟩

def products (h : n = 2*k) (a : Fin k → (Fin 2 → V) → ℝ) (v : Fin n → V) : ℝ :=
  (∏ i, a i (slot h v i)) / 2^k

def signedSum (b : (Fin n → V) → ℝ) (v : Fin n → V) : ℝ :=
  ∑ σ : Perm (Fin n), ((σ.sign : ℤ) : ℝ) * b (v ∘ σ)

theorem products_succ (h : n = 2*k) (a : Fin (k+1) → (Fin 2 → V) → ℝ)
    (v : Fin (2+n) → V) :
    products (by omega) a v = (2 : ℝ)⁻¹ * a 0 (fun i => v (Fin.castAdd n i)) *
      products h (fun i => a i.succ) (fun j => v (Fin.natAdd 2 j)) := by
  have head : slot (k := k+1) (by omega) v 0 = fun i => v (Fin.castAdd n i) := by
    funext i
    unfold slot
    congr 1
    apply Fin.ext
    simp
  have tail (i : Fin k) : slot (k := k+1) (by omega) v i.succ =
      slot h (fun j => v (Fin.natAdd 2 j)) i := by
    funext j
    unfold slot
    congr 1
    apply Fin.ext
    simp
    omega
  unfold products
  rw [Fin.prod_univ_succ,head,pow_succ]
  simp_rw [tail]
  ring

theorem signedSum_succ (h : n = 2*k) (a : Fin (k+1) → (Fin 2 → V) → ℝ)
    (v : Fin (2+n) → V) :
    signedSum (products (by omega) a) v =
      (((2 : ℕ).factorial : ℝ) * (n.factorial : ℝ))⁻¹ *
      (∑ σ : Perm (Fin (2+n)), ((σ.sign : ℤ) : ℝ) *
        a 0 (fun i => v (σ (Fin.castAdd n i))) *
        signedSum (products h (fun i => a i.succ)) (fun j => v (σ (Fin.natAdd 2 j)))) := by
  unfold signedSum
  simp only [Function.comp_def]
  rw [collapse_tail (a 0) (products h (fun i => a i.succ)) v, Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [products_succ h]
  norm_num [Nat.factorial, Function.comp_def]
  ring

end Pairing

theorem contract_products {V E : Type} [AddCommGroup E] [Module ℝ E] {n k d : ℕ}
    (h : n = 2*k) (T : MultilinearMap ℝ (fun _ : Fin k => E) ℝ)
    (e : Fin d → E) (A : Fin d → (Fin 2 → V) → ℝ) (v : Fin n → V) :
    (∑ j : Fin k → Fin d, T (e ∘ j) *
      signedSum (products h (fun i => A (j i))) v) =
    signedSum (fun w => T (fun i => ∑ l, A l (slot h w i) • e l) / 2^k) v := by
  unfold signedSum products
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [T.map_sum (fun i l => A l (slot h (v ∘ σ) i) • e l), div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [T.map_smul_univ (fun i => A (j i) (slot h (v ∘ σ) i)) (fun i => e (j i)), smul_eq_mul]
  simp only [Function.comp_def]
  ring

section IntrinsicPairing
open SmoothManifolds Specs.Geo0702.Euler.Pfaffian
open private wedge_eval from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DeRhamCompare
variable {d n m k : ℕ} {X : Type} [TopologicalSpace X] {c : ModelKind}
  {S : SmoothManifold d c X}

def readForm (S : SmoothManifold d c X) (x : X) {n : ℕ} (a : smoothFormValue S n)
    (v : Fin n → TangentData.TangentSpace S x) : ℝ :=
  ExteriorData.evaluate _ n (a.val x) v

private theorem read_cast (x : X) (e : m = n) (h : n = 2*k)
    (w : smoothFormValue S m)
    (a : Fin k → (Fin 2 → TangentData.TangentSpace S x) → ℝ)
    (hw : readForm S x w = signedSum (products (e.trans h) a)) :
    readForm S x (cast (congrArg (smoothFormValue S) e) w) = signedSum (products h a) := by
  subst n
  exact hw

private theorem read_wedge (x : X) (a : smoothFormValue S 2) (b : smoothFormValue S n)
    (v : Fin (2+n) → TangentData.TangentSpace S x) :
    readForm S x (wedgeValue (S := S) a b) v =
      (((2 : ℕ).factorial : ℝ) * (n.factorial : ℝ))⁻¹ *
        ∑ σ : Perm (Fin (2+n)), ((σ.sign : ℤ) : ℝ) *
          readForm S x a (fun i => v (σ (Fin.castAdd n i))) *
          readForm S x b (fun i => v (σ (Fin.natAdd 2 i))) := by
  simp only [readForm, wedgeValue, ExteriorData.fieldWedge]
  have eq := wedge_eval (V := TangentData.TangentSpace S x) (p := 2) (q := n)
    (a.val x) (b.val x) v
  exact eq

theorem read_wedgeProduct (x : X) (a : Fin k → smoothFormValue S 2) :
    readForm S x (wedgeProductValue (S := S) (fun _ : Fin k => 2) a) =
      signedSum (products (by simp [Nat.mul_comm]) (fun i => readForm S x (a i))) := by
  induction k with
  | zero =>
    rw [wedgeProductValue]
    apply read_cast x (by simp : 0 = ∑ _ : Fin 0, (2 : ℕ))
    funext v
    unfold readForm
    rw [CartanResults.evaluate_degree_zero]
    change (exteriorPower.zeroEquiv ℝ _)
      ((exteriorPower.zeroEquiv ℝ _).symm (1 : ℝ)) = _
    rw [LinearEquiv.apply_symm_apply]
    simp [signedSum, products]
  | succ k ih =>
    rw [wedgeProductValue]
    apply read_cast x (Fin.sum_univ_succ (fun _ : Fin (k+1) => (2 : ℕ))).symm
    funext v
    have h : (∑ _ : Fin k, (2 : ℕ)) = 2*k := by simp [Nat.mul_comm]
    refine Eq.trans ?_ (signedSum_succ h (fun i => readForm S x (a i)) v).symm
    let b := wedgeProductValue (S := S) (fun _ : Fin k => 2) (fun i => a i.succ)
    have hb : readForm S x b =
        signedSum (products h (fun i : Fin k => readForm S x (a i.succ))) :=
      ih (fun i => a i.succ)
    simp only [← hb]
    exact read_wedge (S := S) (n := ∑ _ : Fin k, (2 : ℕ)) x (a 0) b v

def readLinear (S : SmoothManifold d c X) (x : X) (v : Fin n → TangentData.TangentSpace S x) :
    smoothFormValue S n →ₗ[ℝ] ℝ where
  toFun a := readForm S x a v
  map_add' a b := by
    change ExteriorData.evaluate _ n (a.val x + b.val x) v = _
    rw [map_add]
    rfl
  map_smul' t a := by
    change ExteriorData.evaluate _ n (t • a.val x) v = _
    rw [map_smul]
    rfl

end IntrinsicPairing

section Evaluation
open SmoothManifolds FormData Specs.Geo0702.Euler.Pfaffian
variable {m n d k : ℕ} {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G]
  {S : SmoothManifold m .euclidean X} {L : SmoothManifold d .euclidean G} {H : LieStructure L}

def lieValue (S : SmoothManifold m .euclidean X) (L : SmoothManifold d .euclidean G)
    (F : LieForm S L 2) (x : X) (v : Fin 2 → TangentData.TangentSpace S x) :
    PrincipalLieAlgebra L :=
  ∑ l, readForm S x (F l) v • lieBasisVector L l

theorem read_multilinear (x : X) (T : Tensor L k) (F : LieForm S L 2)
    (h : (∑ _ : Fin k, (2 : ℕ)) = 2*k) :
    readForm S x (multilinearWedge (S := S) (L := L) T (fun _ => 2) (fun _ => F)) =
      signedSum (fun w => T (fun i => lieValue S L F x (slot h w i)) / 2^k) := by
  funext v
  refine Eq.trans ?_ (contract_products h T (lieBasisVector L)
    (fun l => readForm S x (F l)) v)
  change readLinear S x v (multilinearWedge (S := S) (L := L) T (fun _ => 2)
    (fun _ => F)) = _
  unfold multilinearWedge
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  exact congrArg (fun y => T (lieBasisVector L ∘ j) * y)
    (congrFun (read_wedgeProduct x (fun i => F (j i))) v)

private theorem castContract (x : X) (h : n = 2*k) (T : Tensor L k) (F : LieForm S L 2)
    (w : smoothFormValue S n)
    (hw : readForm S x w =
      signedSum (fun u => T (fun i => lieValue S L F x (slot h u i)) / 2^k)) :
    readForm S x (cast (congrArg (smoothFormValue S) h) w) =
      signedSum (fun u => T (fun i => lieValue S L F x (slot rfl u i)) / 2^k) := by
  subst n
  exact hw

theorem read_characteristic (x : X) (Q : homogeneous H k) (A : LieForm S L 1) :
    readForm S x (characteristicForm (S := S) Q A) =
      signedSum (fun u => polarization Q (fun i =>
        lieValue S L (localCurvature H A) x (slot rfl u i)) / 2^k) := by
  have h : (∑ _ : Fin k, (2 : ℕ)) = 2*k := by simp [Nat.mul_comm]
  exact castContract x h (polarization Q) (localCurvature H A) _
    (read_multilinear x (polarization Q) (localCurvature H A) h)

end Evaluation

section MatrixComparison
attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
open SmoothManifolds FormData
variable {m d r k : ℕ} {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G]
  {S : SmoothManifold m .euclidean X} {L : SmoothManifold d .euclidean G} {H : LieStructure L}

/-- The pointwise change from the column matrices in the chart to a
unitary frame. Only the values on basis vectors are needed. -/
theorem compare_at (x : M) (y : X) (F : Curv M r)
    (t : Tangent M x →ₗ[ℝ] TangentData.TangentSpace S y)
    (Q : homogeneous H k) (A : LieForm S L 1)
    (ρ : PrincipalLieAlgebra L →ₗ[ℝ] Mat r)
    (h : ∀ v, (Q.val v : ℂ) = (Chern.total (ρ v)).coeff k)
    (g : (Mat r)ˣ)
    (hf : ∀ i j, F x (Geometry.basis x i) (Geometry.basis x j) =
      g.val * ρ (lieValue S L (localCurvature H A) y
        ![t (Geometry.basis x i), t (Geometry.basis x j)]) * g.inv) :
    Characteristic.evaluate F k (fun _ => chernPoly k) x =
    Complex.ofRealCLM.toLinearMap.compAlternatingMap
      ((ExteriorData.evaluate (TangentData.TangentSpace S y) (2*k) ((characteristicForm (S := S) Q A).val y)).compLinearMap t) := by
  refine (Geometry.basis x).ext_alternating fun a ha => ?_
  have hk : 2*k ≤ M.dim := by simpa using Fintype.card_le_of_injective a ha
  rw [evaluate_basis F _ x a hk]
  change _ = (readForm S y (characteristicForm (S := S) Q A)
    (fun i => t (Geometry.basis x (a i))) : ℂ)
  rw [read_characteristic]
  unfold signedSum
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun σ _ => ?_
  let v := fun i => lieValue S L (localCurvature H A) y
    (slot (k := k) rfl (fun j => t (Geometry.basis x (a (σ j)))) i)
  have hv (i : Fin k) :
      F x (Geometry.basis x ((a ∘ σ) ⟨2*i.val, by omega⟩))
        (Geometry.basis x ((a ∘ σ) ⟨2*i.val+1, by omega⟩)) =
        g.val * (ρ ∘ v) i * g.inv := by
    rw [hf]
    unfold v
    simp only [Function.comp_apply]
    congr 4
  unfold paired
  simp only [hv, polarize_conjugate, polarize_chern Q ρ h, Units.smul_def, zsmul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  rfl


/-- Pulling the intrinsic form back to the frame bundle permits the
comparison on any lifts of the basis. The tangent lifts need not vary smoothly. -/
theorem compare_pullback (f : X → M) (hf : MapData.IsSmoothMap S M.presentation f)
    (y : X) (F : Curv M r)
    (t : Tangent M (f y) →ₗ[ℝ] TangentData.TangentSpace S y)
    (ht : ∀ v, differential S M.presentation f hf y (t v) = Atlas.tangentEquiv M (f y) v)
    (Q : homogeneous H k) (A : LieForm S L 1)
    (ρ : PrincipalLieAlgebra L →ₗ[ℝ] Mat r)
    (h : ∀ v, (Q.val v : ℂ) = (Chern.total (ρ v)).coeff k)
    (g : (Mat r)ˣ)
    (hF : ∀ i j, F (f y) (Geometry.basis (f y) i) (Geometry.basis (f y) j) =
      g.val * ρ (lieValue S L (localCurvature H A) y
        ![t (Geometry.basis (f y) i), t (Geometry.basis (f y) j)]) * g.inv)
    (w : SF M (2*k))
    (hw : pullbackValue (S := S) (T := M.presentation) f hf (2*k) w =
      characteristicForm (S := S) Q A) :
    Characteristic.evaluate F k (fun _ => chernPoly k) (f y) =
      combine (fromIntrinsic w) 0 (f y) := by
  rw [compare_at (f y) y F t Q A ρ h g hF, ← hw]
  apply AlternatingMap.ext
  intro v
  rw [combine_apply]
  simp only [Pi.zero_apply, AlternatingMap.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]
  change (readForm S y (pullbackValue (S := S) (T := M.presentation) f hf (2*k) w)
    (fun i => t (v i)) : ℂ) = (fromIntrinsic w (f y) v : ℂ)
  apply congrArg Complex.ofReal
  let P := Geo06.DeRhamComplex.pullback (canonicalCalculusValue S)
    (canonicalCalculusValue M.presentation) f hf
  change ExteriorData.evaluate _ _ ((P.forms (2*k) w).val y) (fun i => t (v i)) = _
  have e : (P.forms (2*k) w).val =
      Specs.Geo06.FormPullback.smoothPullbackValue S M.presentation f hf w.val :=
    P.forms_apply (2*k) w
  rw [e]
  refine (Support.Integration.restriction S M.presentation f
    (differential S M.presentation f hf) (2*k) w.val y (fun i => t (v i))).trans ?_
  simp only [ht]
  rfl
end MatrixComparison

theorem polarize_scalar {k r : ℕ} (P : Mat r → ℂ) (c : ℂ) (a : Fin k → Mat r) :
    polarize k (fun A => c * P A) a = c * polarize k P a := by
  unfold polarize
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem evaluate_scalar {k r : ℕ} (F : Curv M r) (P : M → Mat r → ℂ) (c : ℂ) :
    Characteristic.evaluate F k (fun x A => c * P x A) =
      c • Characteristic.evaluate F k P := by
  funext x
  refine (Geometry.basis x).ext_alternating fun a ha => ?_
  have hk : 2*k ≤ M.dim := by simpa using Fintype.card_le_of_injective a ha
  rw [Pi.smul_apply, AlternatingMap.smul_apply, evaluate_basis F _ x a hk,
    evaluate_basis F _ x a hk, smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [paired, polarize_scalar, Units.smul_def, zsmul_eq_mul]
  ring

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra SmoothManifolds.TangentData.pointDerivations
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000
theorem intrinsic_scaled
    {W : Submodule ℝ (SF M q)} (w : W) (n : ℤ) :
    combine (fromIntrinsic (n • w).val) 0 = (n : ℂ) • combine (fromIntrinsic w.val) 0 := by
  funext x
  apply AlternatingMap.ext
  intro v
  rw [Pi.smul_apply, AlternatingMap.smul_apply, combine_apply, combine_apply]
  simp only [Pi.zero_apply, AlternatingMap.zero_apply, Complex.ofReal_zero, mul_zero, add_zero,
    smul_eq_mul]
  let L := readLinear M.presentation x (fun i => Atlas.tangentEquiv M x (v i))
  let B := L.comp W.subtype
  change (B (n • w) : ℂ) = (n : ℂ) * (B w : ℂ)
  letI : AddCommGroup W := @Submodule.addCommGroup ℝ (SF M q) inferInstance
    (Submodule.addCommGroup ((canonicalCalculusValue M.presentation).val.forms q))
    (Submodule.module ((canonicalCalculusValue M.presentation).val.forms q)) W
  have e := congrArg Complex.ofReal (map_zsmul B n w)
  rw [zsmul_eq_mul (B w) n, Complex.ofReal_mul, Complex.ofReal_intCast] at e
  exact e

private theorem uncast_coefficient {p q : ℕ} (e : p = q)
    (G : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom)
    (x : Cl M ℤ q) (a : Cl M ℝ p)
    (ha : cast (congrArg (fun k : ℕ => (Absolute ℝ (TopCat.of M) (k : ℤ) : Type)) e) a =
      absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom G (TopCat.of M) (q : ℤ) x) :
    a = absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom G (TopCat.of M) (p : ℤ)
      (show Cl M ℤ p from e.symm ▸ x) := by
  subst q
  exact ha

theorem pontryagin_image {E : SmoothBundle M ℝ} (D : E.Connection)
    (h : Closed M) (j : ℕ)
    (w : (canonicalCalculusValue M.presentation).val.closed (2*(2*j)))
    (hw : Characteristic.evaluate (bundleMatrix D) (2*j) (fun _ => chernPoly (2*j)) =
      combine (fromIntrinsic w.val) 0)
    (x : Cl M ℤ (4*j)) (G : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom)
    (hx : cast (congrArg (fun k : ℕ => (Absolute ℝ (TopCat.of M) (k : ℤ) : Type))
      (show 2*(2*j) = 4*j by omega))
      (comparisonValue M.presentation _ (deRhamClassValue M.presentation _ ((-1 : ℤ)^j • w))) =
      absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom G (TopCat.of M) ((4*j : ℕ) : ℤ) x) :
    IntegralImage (complexify realComparison) h (pontryagin D j)
      ((show 4*j = 2*(2*j) by omega) ▸ x) := by
  have eq := of_real_comparison h ((-1 : ℤ)^j • w)
    ((show 4*j = 2*(2*j) by omega) ▸ x) G
    (uncast_coefficient (M := M) (by omega : 2*(2*j) = 4*j) G x _ hx)
  rw [intrinsic_scaled (M := M) (q := 2*(2*j)) (W := (canonicalCalculusValue M.presentation).val.closed (2*(2*j))), Int.cast_pow, Int.cast_neg, Int.cast_one] at eq
  unfold pontryagin
  rw [evaluate_scalar (bundleMatrix D) (fun _ => chernPoly (2*j)) ((-1 : ℂ)^j), hw]
  exact eq

/-- Every point admits lifts on which the curvature is conjugate to the
unitary curvature. The pulled-back characteristic form thus determines
the original form on all tangent vectors. -/
private theorem chern_of_points {W : SmoothBundle M ℂ} (D : W.Connection) (k : ℕ)
    (w : SF M (2*k)) (hw : ∀ x, ChernPrincipalComparison.AtPoint D k w x) :
    Characteristic.chern D k = combine (fromIntrinsic w) 0 := by
  funext x
  obtain ⟨m, X, topX, S, f, hf, y, hy, t, ht, d, G, topG, groupG,
    L, H, A, Q, ρ, g, hρ, hpb, hF⟩ := hw x
  subst x
  exact compare_pullback (M := M) (S := S) (L := L) (H := H) (k := k) (r := W.rank)
    f hf y (bundleMatrix D) t ht Q A ρ hρ g hF w hpb

open private changeDegree from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_6

/-- The same comparison works for every bundle, metric and compatible
connection, and for every choice of the topological complexification. -/
theorem compare_classes : ChernForms.comparison := by
  refine ⟨complexify realComparison, canonical_comparison, ?_⟩
  intro M hm μ
  constructor
  · intro W V u D h hc k
    obtain ⟨w, G, e, hw⟩ := ChernPrincipalComparison.realize M hm μ W V u D h hc k
    rw [chern_of_points D k w.val hw]
    exact of_real_comparison hm w _ G e
  · intro E V u T D h hc j
    obtain ⟨W, _, extD, extU⟩ := ChernComplexification.extension M E
    obtain ⟨C, g, hg, _, _, ec⟩ := extD D h hc
    obtain ⟨V', u', _, eu⟩ := extU V u T
    obtain ⟨w, G, e, hw⟩ := ChernPrincipalComparison.realize M hm μ W V' u' C g hg (2*j)
    have he := (ec (2*j)).symm.trans (chern_of_points C (2*j) w.val hw)
    rw [eu μ (2*j)] at e
    apply pontryagin_image D hm j w he (JointTopology.Characteristic.pontryaginValue μ T j) G
    rw [map_zsmul, map_zsmul, e]
    exact changeDegree (TopCat.of M) G (show 2*(2*j) = 4*j by omega)
      ((-1 : ℤ)^j) (JointTopology.Characteristic.chern μ T.W (2*j))

private theorem closed_scale {a : ScalarForm M ℂ q} (t : ℝ) (ha : DeRham a 0) :
    DeRham (t • a) 0 := by
  refine ⟨fun U ho X hX => (show ScalarOn M U (fun _ => t) from contMDiffOn_const).smul
    (ha.1 U ho X hX), ha.2.1, ?_⟩
  intro x v
  change (0 : ℂ) = ChernTransgression.derivSum (t • a) x v
  rw [ChernTransgression.derivSumScale ha.1,
    ← show (0 : ℂ) = ChernTransgression.derivSum a x v from ha.2.2 x v, smul_zero]

private theorem exact_scale {a : ScalarForm M ℂ q} (t : ℝ) (ha : Exact q a) :
    Exact q (t • a) := by
  cases q with
  | zero =>
    change a = 0 at ha
    change t • a = 0
    rw [ha, smul_zero]
  | succ q => exact (ChernTransgression.boundaries M q).smul_mem t ha

private theorem signed_chern {E : SmoothBundle M ℝ} {W : SmoothBundle M ℂ}
    (D : E.Connection) (C : W.Connection)
    (ec : ∀ k, Characteristic.chern C k =
      Characteristic.evaluate (bundleMatrix D) k (fun _ => chernPoly k)) (j : ℕ) :
    pontryagin D j = ((-1 : ℝ)^j) • Characteristic.chern C (2*j) := by
  unfold pontryagin
  rw [evaluate_scalar (bundleMatrix D) (fun _ => chernPoly (2*j)) ((-1 : ℂ)^j), ← ec (2*j)]
  funext x
  apply AlternatingMap.ext
  intro v
  simp only [Pi.smul_apply, AlternatingMap.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]

/-- The two real connections extend on one smooth complexification.
Transgression there gives an exact difference even on a noncompact base. -/
theorem connection_independence : independence := by
  intro M
  refine ⟨ChernTransgression.complexInvariant M, ?_⟩
  intro E j
  obtain ⟨W, _, extD, _⟩ := ChernComplexification.extension M E
  intro D h hc
  obtain ⟨C, g, hg, _, _, ec⟩ := extD D h hc
  obtain ⟨closed, diff⟩ := (ChernTransgression.complexInvariant M W (2*j)).1 C g hg
  constructor
  · change DeRham (pontryagin D j) 0
    rw [signed_chern D C ec j]
    exact closed_scale _ closed
  · intro D' h' hc'
    obtain ⟨C', g', hg', _, _, ec'⟩ := extD D' h' hc'
    change Exact _ (pontryagin D j - pontryagin D' j)
    rw [signed_chern D C ec j, signed_chern D' C' ec' j, ← smul_sub]
    exact exact_scale _ (diff C' g' hg')

end IndexGeometry.GEO12.ChernForms
