import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BTransgress
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInvariantRules
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_3
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Dual.Lemmas
noncomputable section
namespace JointTopology.Bundles.Transgression
universe u
section
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
private inductive Jet (t : ℝ) : (ℝ → V) → V → Prop
| atom (a : ℝ → ℝ) (b : ℝ) (ha : Continuous a) (hb : HasDerivAt a b t) (v : V) :
    Jet t (fun r => a r • v) (b • v)
| add {f g : ℝ → V} {x y : V} : Jet t f x → Jet t g y → Jet t (fun r => f r + g r) (x+y)

variable {t : ℝ} {f : ℝ → V} {x : V}
private theorem Jet.const (v : V) : Jet t (fun _ => v) 0 := by
  simpa using Jet.atom (t := t) (fun _ => 1) 0 continuous_const (hasDerivAt_const t 1) v

private theorem Jet.scale (h : Jet t f x) {a : ℝ → ℝ} {b : ℝ}
    (ha : Continuous a) (hb : HasDerivAt a b t) :
    Jet t (fun r => a r • f r) (b • f t + a t • x) := by
  induction h with
  | atom c e hc he v =>
    simpa only [Pi.mul_apply, add_smul, smul_smul] using Jet.atom _ _ (ha.mul hc) (hb.mul he) v
  | add _ _ ih ij =>
    simpa only [smul_add, add_add_add_comm] using ih.add ij

private theorem Jet.deriv (h : Jet t f x) (l : V →ₗ[ℝ] ℝ) :
    HasDerivAt (fun r => l (f r)) (l x) t := by
  induction h with
  | atom a b ha hb v => simpa only [map_smul, smul_eq_mul] using hb.mul_const (l v)
  | add _ _ ih ij => simp only [map_add]; exact ih.add ij

private theorem Jet.integral (h : Jet t f x) : ∃ v, Integral f v := by
  induction h with
  | atom a b ha hb v =>
    refine ⟨(∫ r in (0:ℝ)..1, a r) • v, fun l => ?_⟩
    simp only [map_smul, smul_eq_mul, intervalIntegral.integral_mul_const]
    exact ⟨ha.mul continuous_const, trivial⟩
  | @add f g x y _ _ ih ij =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := ij
    refine ⟨v+w, fun l => ?_⟩
    simp only [map_add]
    exact ⟨(hv l).1.add (hw l).1, by rw [(hv l).2, (hw l).2,
      intervalIntegral.integral_add ((hv l).1.intervalIntegrable _ _) ((hw l).1.intervalIntegrable _ _)]⟩

theorem Integral.map (h : Integral f x) (l : V →ₗ[ℝ] W) :
    Integral (fun r => l (f r)) (l x) := fun a => h (a.comp l)

theorem Integral.unique {y : V} (h : Integral f x) (g : Integral f y) : x = y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro l
  rw [map_sub, (h l).2, (g l).2, sub_self]

private theorem Jet.multi {k : ℕ} {E : Fin k → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (T : MultilinearMap ℝ E W) (a : ∀ i, ℝ → E i) (b : ∀ i, E i)
    (h : ∀ i, Jet t (a i) (b i)) :
    Jet t (fun r => T (fun i => a i r))
      (∑ i, T (Function.update (fun j => a j t) i (b i))) := by
  induction k with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have e : (fun r => T (fun i => a i r)) = fun _ : ℝ => T 0 :=
      funext fun _ => congrArg T (Subsingleton.elim _ _)
    rw [e]
    exact Jet.const _
  | succ k ih =>
    let z := fun r (i : Fin k) => a i.succ r
    let w := fun i : Fin k => Function.update (z t) i (b i.succ)
    have aux (f : ℝ → E 0) (x : E 0) (hf : Jet t f x) :
        Jet t (fun r => T.curryLeft (f r) (z r))
          (T.curryLeft x (z t) + ∑ i, T.curryLeft (f t) (w i)) := by
      induction hf with
      | atom c e hc he v =>
        have hj := ih (T.curryLeft v) (fun i => a i.succ) (fun i => b i.succ) (fun i => h i.succ)
        simpa only [map_smul, smul_apply, Finset.smul_sum, z, w] using hj.scale hc he
      | add _ _ hl hr =>
        simpa only [map_add, add_apply, Finset.sum_add_distrib, add_add_add_comm] using hl.add hr
    have ec (r : ℝ) : Fin.cons (α := E) (a 0 r) (z r) = fun i => a i r := by
      funext i
      cases i using Fin.cases <;> simp [z]
    have e0 : Fin.cons (α := E) (b 0) (z t) = Function.update (fun i => a i t) 0 (b 0) := by
      conv => rhs; rw [← ec t, Fin.update_cons_zero]
    rw [Fin.sum_univ_succ]
    simpa only [MultilinearMap.curryLeft_apply, w, Fin.cons_update, ec, e0] using aux _ _ (h 0)
end

open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open SmoothManifolds ModelData InvariantData FormData FormRules InvariantRules
open Geo0702.Euler.PfaffianLocalAlgebra
open private eval_wedgeProduct pullback_wedgeProduct eval_degree_cast from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra
open private evalShift evalInsertion evalCastLie adComparison from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInvariantRules
open private W swap from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFormRules
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {n m d k r : ℕ} {G M N : Type u} [TopologicalSpace G] [Group G]
  [TopologicalSpace M] [TopologicalSpace N] {L : Manifold d .euclidean G} {H : LieStructure L}
  {S : Manifold n .euclidean M} {R : Manifold m .euclidean N}

section
variable {V : Type*} [Ring V] [Algebra ℝ V]
private def contraction (Q : homogeneous H k) :
    MultilinearMap ℝ (fun _ : Fin k => Fin d → V) V :=
  ∑ j : Fin k → Fin d, polarization Q (lieBasisVector L ∘ j) •
    (MultilinearMap.mkPiAlgebraFin ℝ k V).compLinearMap
      (fun i => LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => V) (j i))

private theorem contract_apply (Q : homogeneous H k) (v : Fin k → Fin d → V) :
    contraction Q v = ∑ j : Fin k → Fin d, polarization Q (lieBasisVector L ∘ j) •
      MultilinearMap.mkPiAlgebraFin ℝ k V (fun i => v i (j i)) := by
  simp only [contraction, sum_apply, smul_apply, MultilinearMap.compLinearMap_apply,
    LinearMap.proj_apply]
end

private def atPt (x : M) (r : ℕ) : VectorForm S d r →ₗ[ℝ] (Fin d → ExteriorAt S x) :=
  LinearMap.pi fun i => (evalForm x r).comp (LinearMap.proj i)

private theorem evalPolar (x : M) (Q : homogeneous H k) (p : Fin k → ℕ)
    (α : ∀ i, LieForm S L (p i)) :
    evalForm x _ (polarizedForm (S := S) Q p α) =
      contraction Q (fun i => atPt x (p i) (α i)) := by
  simp only [polarizedForm, multilinearWedge, map_sum, map_smul, eval_wedgeProduct,
    contract_apply, MultilinearMap.mkPiAlgebraFin_apply]
  rfl

private def polar (S : Manifold n .euclidean M) (Q : homogeneous H k) (p : Fin k → ℕ) :
    MultilinearMap ℝ (fun i => LieForm S L (p i)) (smoothFormValue S (∑ i, p i)) where
  toFun := polarizedForm (S := S) Q p
  map_update_add' := by
    intro _ a i y z
    apply eval_injective
    intro x
    let T := (contraction (V := ExteriorAt S x) Q).compLinearMap (fun j => atPt x (p j))
    simp only [map_add, evalPolar]
    exact T.map_update_add a i y z
  map_update_smul' := by
    intro _ a i c y
    apply eval_injective
    intro x
    let T := (contraction (V := ExteriorAt S x) Q).compLinearMap (fun j => atPt x (p j))
    simp only [map_smul, evalPolar]
    exact T.map_update_smul a i c y

private def P₂ (S : Manifold n .euclidean M) (Q : homogeneous H k) :
    MultilinearMap ℝ (fun _ : Fin k => LieForm S L 2) (smoothFormValue S (2*k)) :=
  (shift (by simp [Nat.mul_comm] : (∑ _ : Fin k, (2:ℕ)) = 2*k)).compMultilinearMap
    (polar S Q (fun _ => 2))

private theorem evalP₂ (x : M) (Q : homogeneous H k) (α : Fin k → LieForm S L 2) :
    evalForm x _ (P₂ S Q α) = contraction Q (fun i => atPt x 2 (α i)) := by
  unfold P₂
  rw [LinearMap.compMultilinearMap_apply, evalShift]
  exact evalPolar x Q _ α

private theorem symmP₂ (Q : homogeneous H k) (α : Fin k → LieForm S L 2)
    (σ : Equiv.Perm (Fin k)) : P₂ S Q (α ∘ σ) = P₂ S Q α := by
  apply eval_injective
  intro x
  rw [evalP₂, evalP₂, contract_apply, contract_apply]
  let e : Equiv.Perm (Fin k → Fin d) := Equiv.arrowCongr σ.symm (Equiv.refl _)
  symm
  apply Fintype.sum_equiv e
  intro j
  let z := fun i => evalForm x 2 (α i (j i))
  have hz (i l) : Commute (z i) (z l) := by
    have eq := congrArg (evalForm x (2+2)) (swap (α i (j i)) (α l (j l)))
    rw [map_smul, evalShift, ((show Even 2 from even_two).mul_right 2).neg_one_pow, one_smul] at eq
    exact eq
  change polarization Q (lieBasisVector L ∘ j) • (List.ofFn z).prod =
    polarization Q ((lieBasisVector L ∘ j) ∘ σ) • (List.ofFn (z ∘ σ)).prod
  rw [(polarizationRule Q).2.1 σ, (σ.ofFn_comp_perm z).prod_eq'
    (List.pairwise_ofFn.mpr fun _ _ _ => hz _ _)]

private theorem evalDshift (x : M) {l : ℕ} (h : r = l) (α : smoothFormValue S r) :
    evalForm x _ (exteriorDerivativeValue S l (shift h α)) =
    evalForm x _ (exteriorDerivativeValue S r α) := by cases h; rfl

private theorem slot_tail (A a : LieForm S L 1) (F : LieForm S L 2)
    (i : Fin (k+1)) (hi : i ≠ 0) :
    covariantDerivative H A (slots (L := L) a F i) =
    cast (congrArg (LieForm S L) (by simp [deg, hi] : 3 = deg i + 1))
      (covariantDerivative H A F) := by
  rw [slots, dite_eq_right hi]
  generalize_proofs h h'
  exact (by
    have aux (l : ℕ) (e : 2 = l) :
        covariantDerivative H A (cast (congrArg (LieForm S L) e) F) =
        cast (congrArg (LieForm S L) (congrArg (· + 1) e)) (covariantDerivative H A F) := by
      cases e; rfl
    exact aux _ (by simp [deg,hi]))

private theorem ins (x : M) (Q : homogeneous H k) (p : Fin k → ℕ)
    (α : ∀ i, LieForm S L (p i)) (i : Fin k) (β : LieForm S L (p i + 1)) :
    evalForm x _ (insertion (S := S) Q p α i β) =
      contraction Q (Function.update (fun j => atPt x (p j) (α j)) i (atPt x _ β)) := by
  rw [evalInsertion, contract_apply]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (_ • ·)
  apply congrArg
  funext l
  by_cases h : l = i
  · subst l; rw [Function.update_self, Function.update_self]; rfl
  · rw [Function.update_of_ne h, Function.update_of_ne h]; rfl

theorem dMixed (Q : homogeneous H (k+1)) (A a : LieForm S L 1) :
    diff S k (mixed Q a (localCurvature H A)) =
      P₂ S Q (Function.update (fun _ => localCurvature H A) 0 (covariantDerivative H A a)) := by
  let F := localCurvature H A
  let α := slots (k := k) (L := L) a F
  apply eval_injective
  intro x
  unfold diff mixed
  rw [LinearMap.comp_apply, evalShift, evalDshift, derivativeRule Q A, map_sum, evalP₂]
  rw [Finset.sum_eq_single (0 : Fin (k+1))]
  · rw [map_smul, ins]
    simp only [show Finset.Iio (0 : Fin (k+1)) = ∅ by ext; simp, Finset.sum_empty, pow_zero, one_smul]
    apply congrArg
    funext j
    by_cases hj : j = 0
    · subst j
      rw [Function.update_self, Function.update_self]
      rfl
    rw [Function.update_of_ne hj, Function.update_of_ne hj, slots, dite_eq_right hj]
    funext l
    exact evalCastLie (L := L) x (by simp [deg,hj] : 2 = deg j) F l
  · intro i _ hi
    rw [map_smul, ins, slot_tail A a _ i hi, Curvature.bianchi H A]
    have cz (l : ℕ) (e : 3 = l) :
        cast (congrArg (LieForm S L) e) (0 : LieForm S L 3) = 0 := by cases e; rfl
    rw [cz _ (by simp [deg,hi]), map_zero, MultilinearMap.map_update_zero, smul_zero]
  · simp

private theorem bracketSym (H : LieStructure L) (a b : LieForm S L 1) :
    formBracket H a b = formBracket H b a := by
  funext i
  have e := (FormRules.graded S H a b i).1
  have aux {V : Type u} [AddCommGroup V] [Module ℝ V] (v : V) :
      -((-1:ℝ)^(1*1:ℕ) • v) = v := by simp
  exact e.trans (aux (V := smoothFormValue S 2) (formBracket H b a i))

private theorem bracketAffine (H : LieStructure L) (a b c : LieForm S L 1) (t : ℝ) :
    formBracket H a (b + t • c) = formBracket H a b + t • formBracket H a c := by
  funext i
  have aux (x y z : smoothFormValue S 1) :
      wedgeValue x (y + t • z) = wedgeValue x y + t • wedgeValue x z :=
    (map_add (W S 1 1 x) _ _).trans (congrArg (_ + ·) (map_smul (W S 1 1 x) t z))
  simp only [formBracket, Pi.add_apply, Pi.smul_apply, aux, smul_add,
    Finset.sum_add_distrib, Finset.smul_sum, smul_comm _ t]

private theorem curvatureJet (H : LieStructure L) (A a : LieForm S L 1) (t : ℝ) :
    Jet t (fun r => localCurvature H (A + r • a)) (covariantDerivative H (A + t • a) a) := by
  let B := vectorDerivative a + formBracket H A a
  let C := (1/2 : ℝ) • formBracket H a a
  have exp (r : ℝ) : localCurvature H (A + r • a) =
      localCurvature H A + r • B + (r*r) • C := by
    have e : formBracket H (A + r • a) (A + r • a) =
        formBracket H A A + r • formBracket H A a +
        r • (formBracket H A a + r • formBracket H a a) := by
      rw [bracketAffine, bracketSym H _ A, bracketSym H _ a, bracketAffine,
        bracketAffine, bracketSym H a A]
    funext i
    simp only [localCurvature, e, B, C, vectorDerivative, Pi.add_apply, Pi.smul_apply,
      map_add, map_smul]
    module
  have ed : covariantDerivative H (A + t • a) a = 0 + (1:ℝ) • B + (1*t + t*1) • C := by
    change vectorDerivative a + formBracket H (A + t • a) a = _
    rw [bracketSym, bracketAffine, bracketSym H a A]
    unfold B C
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply]
    module
  rw [funext exp, ed]
  exact ((Jet.const _).add (Jet.atom _ _ continuous_id (hasDerivAt_id t) B)).add
    (Jet.atom _ _ (continuous_id.mul continuous_id) ((hasDerivAt_id t).mul (hasDerivAt_id t)) C)

private theorem mixedIntegral (Q : homogeneous H (k+1)) (A a : LieForm S L 1) :
    ∃ I, Integral (fun t : ℝ => mixed Q a (localCurvature H (A + t • a))) I := by
  let F := fun t : ℝ => localCurvature H (A + t • a)
  have h (i : Fin (k+1)) : ∃ b, Jet 0 (fun t => slots (L := L) a (F t) i) b := by
    by_cases hi : i = 0
    · subst i
      exact ⟨0, Jet.const _⟩
    · simp only [slots, dite_eq_right hi]
      have aux (l : ℕ) (e : 2 = l) :
          ∃ b, Jet 0 (fun t => cast (congrArg (LieForm S L) e) (F t)) b := by
        cases e
        exact ⟨_, curvatureJet H A a 0⟩
      exact aux _ (by simp [deg,hi])
  choose b hb using h
  let D : MultilinearMap ℝ (fun i : Fin (k+1) => LieForm S L (deg i))
      (smoothFormValue S (2*k+1)) :=
    (shift (S := S) (by simp [Fin.sum_univ_succ, deg, Nat.mul_comm, Nat.add_comm] :
      (∑ i : Fin (k+1), deg i) = 2*k+1)).compMultilinearMap (polar S Q deg)
  have hD := Jet.multi (W := smoothFormValue S (2*k+1)) D
    (fun i t => slots (L := L) a (F t) i) b hb
  exact hD.integral

theorem variation : variationType.{u} := by
  intro n d k M G _ _ _ S L H Q A C
  let a := C-A
  let F := fun r : ℝ => localCurvature H (A + r • a)
  constructor
  · intro t l
    let D := covariantDerivative H (A + t • a) a
    have hj := Jet.multi (W := smoothFormValue S (2*(k+1))) (P₂ S Q) (fun _ => F) (fun _ => D) (fun _ => curvatureJet H A a t)
    have e (i : Fin (k+1)) :
        P₂ S Q (Function.update (fun _ => F t) i D) = diff S k (integrand Q A C t) := by
      unfold integrand
      rw [dMixed]
      conv => rhs; rw [← symmP₂ Q _ (Equiv.swap i 0)]
      apply congrArg
      funext j
      by_cases h : j = i
      · subst j; simp [D,a]
      · have h' : Equiv.swap i 0 j ≠ 0 := by
          simpa using (Equiv.swap i 0).injective.ne h
        simp [Function.update_of_ne h, Function.update_of_ne h', F, a]
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ] at hj
    have eq (r : ℝ) : characteristicForm (S := S) Q (A + r • (C-A)) =
        P₂ S Q (fun _ => F r) := by
      apply eval_injective
      intro x
      unfold characteristicForm
      rw [eval_degree_cast x (by simp [Nat.mul_comm] : (∑ _ : Fin (k+1), (2:ℕ)) = 2*(k+1)), evalPolar, evalP₂]
    simp only [eq]
    exact hj.deriv l
  · obtain ⟨I,hI⟩ := mixedIntegral Q A a
    exact ⟨I,hI,hI.map (W := smoothFormValue S (2*(k+1))) (diff S k)⟩

private def matrixAd (H : LieStructure L) (g : G) (i j : Fin d) :=
  principalLieCoordinates L (principalAdjoint H g (lieBasisVector L j)) i

private theorem invariant {V : Type*} [Ring V] [Algebra ℝ V] (Q : homogeneous H k)
    (g : G) (z w : Fin k → Fin d → V)
    (h : ∀ l i, w l i = ∑ j, matrixAd H g i j • z l j) :
    contraction Q w = contraction Q z := by
  let T := MultilinearMap.mkPiAlgebraFin ℝ k V
  rw [contract_apply, contract_apply]
  simp only [h, MultilinearMap.map_sum, MultilinearMap.map_smul_univ, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have aux (l : Fin k) : Ad L H g (lieBasisVector L (j l)) =
      ∑ i, matrixAd H g i (j l) • lieBasisVector L i := by
    rw [adComparison]
    apply (principalLieCoordinates L).injective
    simp only [map_sum, map_smul, lieBasisVector, LinearEquiv.apply_symm_apply]
    funext i
    simp [Finset.sum_apply, Pi.single_apply, matrixAd, lieBasisVector]
  have eq := (polarizationRule Q).2.2.2 g (lieBasisVector L ∘ j)
  simp only [Function.comp_def, aux, MultilinearMap.map_sum, MultilinearMap.map_smul_univ] at eq
  rw [← show (∑ i : Fin k → Fin d, (∏ l, matrixAd H g (i l) (j l)) •
      polarization Q (lieBasisVector L ∘ i)) = polarization Q (lieBasisVector L ∘ j) from eq,
    Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_assoc, smul_comm]

private theorem pullMixed (Q : homogeneous H (k+1)) (a : LieForm S L 1) (F : LieForm S L 2)
    {f : N → M} (hf : IsSmooth R S f) :
    pullbackValue f hf _ (mixed Q a F) =
      mixed Q (vectorPullback f hf a) (vectorPullback f hf F) := by
  have ps {r l : ℕ} (e : r = l) (b : smoothFormValue S r) :
      pullbackValue f hf _ (shift e b) = shift e (pullbackValue f hf _ b) := by cases e; rfl
  have pc {j l : ℕ} (e : j = l) (b : LieForm S L j) :
      vectorPullback f hf (cast (congrArg (LieForm S L) e) b) =
      cast (congrArg (LieForm R L) e) (vectorPullback f hf b) := by cases e; rfl
  have sl (i : Fin (k+1)) : vectorPullback f hf (slots (L := L) a F i) =
      slots (L := L) (vectorPullback f hf a) (vectorPullback f hf F) i := by
    unfold slots
    split <;> rw [pc] <;> simp_all only [deg, ↓reduceIte]
  unfold mixed
  rw [ps]
  apply congrArg
  simp only [polarizedForm, multilinearWedge, map_sum, map_smul, pullback_wedgeProduct]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (_ • ·)
  apply congrArg
  funext i
  exact congrFun (sl i) (j i)

open ConnectionCharts Curvature
open private expandAd from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C5_3
open private test_eq from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BConnectionCharts
open private smooth_comp from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private chain from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMaurer
local notation "TS" => TangentData.TangentSpace

private def valAt (L : Manifold d .euclidean G) (x : M) (v : Fin r → TS S x) :
    LieForm S L r →ₗ[ℝ] PrincipalLieAlgebra L :=
  (principalLieCoordinates L).symm.toLinearMap.comp (LinearMap.pi fun i =>
    { toFun := fun a => ExteriorData.evaluate (TS S x) r ((a i).val x) v
      map_add' := by
        intro a b
        exact congrArg (fun e : AlternatingMap ℝ (TS S x) ℝ (Fin r) => e v)
          (map_add (ExteriorData.evaluate (TS S x) r) ((a i).val x) ((b i).val x))
      map_smul' := by
        intro c a
        exact congrArg (fun e : AlternatingMap ℝ (TS S x) ℝ (Fin r) => e v)
          (map_smul (ExteriorData.evaluate (TS S x) r) c ((a i).val x)) })

private theorem transform (H : LieStructure L) (g : G) (x : M) (a b : LieForm S L r)
    (h : ∀ v : Fin r → TS S x, valAt L x v b = principalAdjoint H g (valAt L x v a)) (i : Fin d) :
    atPt x r b i = ∑ j, matrixAd H g i j • atPt x r a j := by
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 x
  let e := (cotangentValue S).tangent.fiberCoordinates.equiv c hc x hp
  let : FiniteDimensional ℝ (TS S x) := FiniteDimensional.of_injective e.toLinearMap e.injective
  have eq : (b i).val x = ∑ j, matrixAd H g i j • (a j).val x := by
    apply (ExteriorAlgebraResults.alternating_interpretation (TS S x) r).injective
    ext v
    rw [map_sum]
    have hv := (congrFun (congrArg (principalLieCoordinates L) (h v)) i).trans
      (expandAd H g (valAt L x v a) i)
    simp only [valAt, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearMap.pi_apply, LinearMap.coe_mk, AddHom.coe_mk] at hv
    simpa only [map_smul, sum_apply, smul_apply, smul_eq_mul, matrixAd] using hv
  exact (congrArg Subtype.val eq).trans (by
    simp only [Submodule.coe_sum, Submodule.coe_smul]; rfl)

variable {P : Type u} [TopologicalSpace P] (B : SmoothPrincipalBundle S L H P)
private theorem affineEq {V W : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (l m : V →ₗ[ℝ] W) (e : W →ₗ[ℝ] W) (x y : V)
    (t : ℝ) (hx : m x = e (l x)) (hy : m y = e (l y)) :
    m (x + t • (y-x)) = e (l (x + t • (y-x))) := by
  simp only [map_add, map_smul, map_sub, hx, hy]

private def path (ω η : PrincipalConnection B) (t : ℝ) : PrincipalConnection B where
  form := ω.form + t • (η.form - ω.form)
  reproduces := by
    intro p ξ
    let l := valAt (S := B.totalManifold) L p (fun _ : Fin 1 => principalFundamental B p ξ)
    change l (ω.form + t • (η.form - ω.form)) = ξ
    rw [map_add, map_smul, map_sub l η.form ω.form, show l ω.form = ξ from ω.reproduces p ξ,
      show l η.form = ξ from η.reproduces p ξ, sub_self, smul_zero, add_zero]
  equivariant := by
    intro p g v
    let l := valAt (S := B.totalManifold) L p (fun _ : Fin 1 => v)
    let m := valAt (S := B.totalManifold) L (B.action.act p g) (fun _ : Fin 1 => principalRightDifferential B g p v)
    change m (ω.form + t • (η.form - ω.form)) =
      principalAdjoint H g⁻¹ (l (ω.form + t • (η.form - ω.form)))
    exact affineEq (V := PrincipalForm B 1) (W := PrincipalLieAlgebra L) l m
      (principalAdjoint H g⁻¹) ω.form η.form t (ω.equivariant p g v) (η.equivariant p g v)

private theorem path_local (ω η : PrincipalConnection B) (t : ℝ)
    {U : Set M} {hu : IsOpen U} (s : LocalSection B U hu) :
    localForm B (path B ω η t) s =
      localForm B ω s + t • (localForm B η s - localForm B ω s) := by
  funext i
  simp only [localForm, path, vectorPullback, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    map_add, map_smul]
  exact congrArg (fun y => pullbackValue _ s.smooth 1 (ω.form i) + t • y)
    (map_sub (pullbackValue _ s.smooth 1) (η.form i) (ω.form i))

private theorem mixedEq (Q : homogeneous H (k+1)) (a b : LieForm S L 1)
    (F D : LieForm S L 2) (g : M → G)
    (h : ∀ x v, ev (L := L) b x v = principalAdjoint H (g x) (ev (L := L) a x v))
    (e : ∀ x v w, eval₂ (L := L) D x v w =
      principalAdjoint H (g x) (eval₂ (L := L) F x v w)) :
    mixed Q b D = mixed Q a F := by
  apply eval_injective
  intro x
  unfold mixed
  rw [evalShift, evalShift, evalPolar, evalPolar]
  apply invariant Q (g x)
  intro i j
  by_cases hi : i = 0
  · subst i
    apply transform H (g x) x a b _ j
    intro v
    have hv : v = fun _ => v 0 := funext fun l => congrArg v (Subsingleton.elim _ _)
    rw [hv]
    exact h x (v 0)
  · rw [slots, dite_eq_right hi, slots, dite_eq_right hi]
    have aux (l : ℕ) (el : 2 = l) (Z : LieForm S L 2) :
        atPt x l (cast (congrArg (LieForm S L) el) Z) = atPt x 2 Z := by cases el; rfl
    rw [aux _ (by simp [deg,hi]), aux _ (by simp [deg,hi])]
    apply transform H (g x) x F D _ j
    intro v
    have hv : v = ![v 0, v 1] := by funext l; fin_cases l <;> rfl
    rw [hv]
    exact e x (v 0) (v 1)

open Specs.Geo0702.Holonomy.PrincipalDifferential
theorem «global» : globalType.{u} := by
  intro n d k M G P _ _ _ _ S L H B Q ω η U hu s V hv s' m N _ T a b g ha hb hg he
  dsimp only
  suffices eq : ∀ t, pullbackValue a ha _ (integrand Q (localForm B ω s) (localForm B η s) t) =
      pullbackValue b hb _ (integrand Q (localForm B ω s') (localForm B η s') t) by
    refine ⟨eq, fun I J hi hj => ?_⟩
    have hh := hi.map (W := smoothFormValue T (2*k+1)) (pullbackValue a ha (2*k+1))
    rw [funext eq] at hh
    exact hh.unique (hj.map (W := smoothFormValue T (2*k+1)) (pullbackValue b hb (2*k+1)))
  intro t
  unfold integrand
  rw [pullMixed, pullMixed, ← path_local, ← path_local]
  symm
  apply mixedEq Q _ _ _ _ (fun x => (g x)⁻¹) _ ((localForms B (path B ω η t) s).2 s' T a b g ha hb hg he)
  intro x v
  let l := valAt (S := T) L x (fun _ : Fin 1 => v)
  have changeSec (ρ : PrincipalConnection B) :
      l (vectorPullback b hb (localForm B ρ s')) =
      principalAdjoint H (g x)⁻¹ (l (vectorPullback a ha (localForm B ρ s))) +
        (1:ℝ) • theta H (g x) (differential T L g hg x v) := by
    have step {W : Set M} {hw : IsOpen W} (u : LocalSection B W hw)
        {z : N → W} (hz : IsSmooth T (openManifold S W hw) z) :
        l (vectorPullback z hz (localForm B ρ u)) =
        test (ev (L := L) ρ.form) (smooth_comp hz u.smooth) x v :=
      (ev_pull (L := L) hz (localForm B ρ u) x v).trans
        ((ev_pull (L := L) u.smooth ρ.form _ _).trans
          (congrArg (ev (L := L) ρ.form _) (chain hz u.smooth x v)))
    rw [step s' hb, step s ha]
    exact (test_eq (ev (L := L) ρ.form) (smooth_comp hb s'.smooth)
      (smoothChangeOfSection B _ (smooth_comp ha s.smooth) g hg) he x v).trans
        (chart B 1 ρ.form (conn_laws ρ) T _ (smooth_comp ha s.smooth) g hg x v)
  have sub {W : Set M} {hw : IsOpen W} (u : LocalSection B W hw)
      {z : N → W} (hz : IsSmooth T (openManifold S W hw) z) :
      vectorPullback z hz (localForm B η u - localForm B ω u) =
        vectorPullback z hz (localForm B η u) - vectorPullback z hz (localForm B ω u) := by
    funext i
    exact map_sub (pullbackValue z hz 1) _ _
  rw [sub, sub]
  change l (_ - _) = principalAdjoint H (g x)⁻¹ (l (_ - _))
  rw [map_sub l, map_sub l, changeSec, changeSec]
  have cancel {W : Type u} [AddCommGroup W] [Module ℝ W] (e : W →ₗ[ℝ] W) (y z c : W) :
      e y + c - (e z + c) = e (y-z) := by rw [add_sub_add_right_eq_sub, map_sub]
  exact cancel (W := PrincipalLieAlgebra L) (principalAdjoint H (g x)⁻¹) _ _ _

end JointTopology.Bundles.Transgression
