import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpinAction
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CliffordContraction
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Getzler

noncomputable section
namespace IndexGeometry.GEO12.Getzler
open scoped TensorProduct
variable {n : ℕ} {B : Type} [Ring B] [Algebra ℂ B] {d e : ℤ}
  {u u' : Jet n (Cl n B)} {v v' : Jet n (Forms n B)}

theorem Degree.one : Degree n B 0 1 1 := by
  simpa only [Algebra.TensorProduct.one_def] using Degree.coeff (n := n) (1 : B)

theorem Degree.pair (a b : Fin n) (z : B) :
    Degree n B 2 ((Spin.generator n a * Spin.generator n b) ⊗ₜ[ℂ] z)
      ((wedge a * wedge b) ⊗ₜ[ℂ] z) := by
  simpa only [show (1 : ℤ)+1+0 = 2 by decide, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] using
    (((Degree.gen (B := B) a).mul (.gen b)).mul (.coeff z))

theorem Degree.sum {ι : Type} (s : Finset ι) (f : ι → Cl n B) (g : ι → Forms n B)
    (h : ∀ i ∈ s, Degree n B d (f i) (g i)) :
    Degree n B d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact .add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem Weight.add (h : Weight d u v) (k : Weight d u' v') :
    Weight d (u+u') (v+v') := fun l => .add (h l) (k l)

theorem Weight.neg (h : Weight d u v) : Weight d (-u) (-v) := by
  intro l
  have k := (h l).scale (-1)
  convert k using 1
  · exact (neg_one_smul ℂ (u l)).symm
  · exact (neg_one_smul ℂ (v l)).symm

theorem Weight.lower (lt : d < e) (h : Weight d u v) : Weight e u 0 :=
  fun l => .lower (by omega) (h l)

theorem Weight.sum {ι : Type} (s : Finset ι) (f : ι → Jet n (Cl n B))
    (g : ι → Jet n (Forms n B)) (h : ∀ i ∈ s, Weight d (f i) (g i)) :
    Weight d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro l
  simp only [Finset.sum_apply]
  exact Degree.sum s _ _ fun i hi => h i hi l

theorem Weight.partialJet (i : Fin n) (h : Weight d u v) :
    Weight (d+1) (partialJet i u) (partialJet i v) := by
  intro l
  simpa only [Getzler.partialJet, List.length_cons, Nat.cast_add, Nat.cast_one,
    add_assoc, add_comm (1 : ℤ)] using h (i::l)

theorem splits_length (l : List (Fin n)) :
    ∀ p ∈ splits l, p.1.length + p.2.length = l.length := by
  induction l with
  | nil => simp [splits]
  | cons i l ih =>
    intro p hp
    simp only [splits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩ <;>
      simp only [List.length_cons] <;> have := ih q hq <;> omega

theorem Weight.product (h : Weight d u v) (k : Weight e u' v') :
    Weight (d+e) (product u u') (product v v') := by
  intro l
  unfold Getzler.product
  have hl := splits_length l
  generalize splits l = s at *
  induction s with
  | nil => exact .zero _
  | cons p s ih =>
    simp only [List.map_cons, List.sum_cons]
    refine .add ?_ (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have := hl p (by simp)
    convert (h p.1).mul (k p.2) using 1
    omega

theorem Weight.scalar (f : Jet n ℂ) :
    Weight 0 (scalarJet f : Jet n (Cl n B)) (constJet (f [] • 1)) := by
  rintro (_|⟨i,l⟩)
  · simpa [scalarJet, constJet] using (Degree.one (n := n) (B := B)).scale (f [])
  · exact .lower (by simp) (Degree.one.scale (f (i::l)))

theorem product_const {A : Type} [Ring A] (a : A) (f : Jet n A) :
    product (constJet a) f = fun l => a * f l := by
  funext l
  induction l generalizing f with
  | nil => simp [product, splits, constJet]
  | cons i l ih =>
    have h := ih (partialJet i f)
    simp only [product, splits, List.map_append, List.map_map, Function.comp_def,
      List.sum_append, constJet, zero_mul, partialJet] at h ⊢
    simpa using h

theorem Weight.unitScalar (f : Jet n ℂ) (hf : f [] = 1) (h : Weight d u v) :
    Weight d (Getzler.product (scalarJet f) u) v := by
  simpa only [hf, one_smul, zero_add, product_const, one_mul] using
    (Weight.scalar f).product h

theorem Weight.euler (j : ℕ) (h : Weight d u v) :
    Weight d (inverseEuler j u) (inverseEuler j v) := fun l => .scale _ (h l)

namespace Local
variable (P : Local n B)

theorem spinPart (i : Fin n) (l : List (Fin n)) :
    Degree n B 2 (P.connection i l)
      (∑ a, ∑ b, (P.omega i a b l / 4) • ((wedge a * wedge b) ⊗ₜ[ℂ] (1 : B))) := by
  unfold connection
  rw [← zero_add (∑ a, ∑ b, (P.omega i a b l / 4) • ((wedge a * wedge b) ⊗ₜ[ℂ] (1 : B)))]
  refine .add (.lower (by decide : (0 : ℤ) < 2) (.coeff _)) ?_
  exact Degree.sum _ _ _ fun a _ => Degree.sum _ _ _ fun b _ =>
    (Degree.pair a b 1).scale _

theorem connection_weight (i : Fin n) :
    Weight 1 (P.connection i) (P.modelConnection i) := by
  rintro (_|⟨j,_|⟨k,l⟩⟩)
  · simp only [connection, P.radial, zero_div, zero_smul, Finset.sum_const_zero,
      add_zero, modelConnection, List.length_nil, Nat.cast_zero]
    exact .lower (by decide : (0 : ℤ) < 1) (.coeff _)
  · have h (a b : Fin n) : -P.R i j a b / 8 = P.omega i a b [j] / 4 := by
      unfold R
      rw [eq_neg_of_add_eq_zero_left (P.radial₂ j i a b)]
      ring
    simp only [modelConnection, h, List.length_cons, List.length_nil]
    norm_num
    exact P.spinPart i [j]
  · exact .lower (by simp; omega) (P.spinPart i (j::k::l))

theorem curvPart (l : List (Fin n)) :
    Degree n B 2 (P.potential l)
      (∑ a, ∑ b ∈ Finset.univ.filter (a < ·), (wedge a * wedge b) ⊗ₜ[ℂ] P.F a b l) := by
  unfold potential
  rw [← zero_add (∑ a, ∑ b ∈ Finset.univ.filter (a < ·),
    (wedge a * wedge b) ⊗ₜ[ℂ] P.F a b l)]
  refine .add (.lower (by decide : (0 : ℤ) < 2) (.scale _ .one)) ?_
  exact Degree.sum _ _ _ fun a _ => Degree.sum _ _ _ fun b _ => Degree.pair a b _

theorem potential_weight : Weight 2 P.potential (constJet P.modelPotential) := by
  rintro (_|⟨i,l⟩)
  · simpa [constJet, modelPotential] using P.curvPart []
  · exact .lower (by simp) (P.curvPart (i::l))

theorem cov_weight (i : Fin n) (h : Weight d u v) :
    Weight (d+1) (cov P.connection i u) (cov P.modelConnection i v) := by
  apply (h.partialJet i).add
  rw [add_comm]
  exact (P.connection_weight i).product h

theorem contracted (i : Fin n) (h : Weight d u v) :
    Weight (d+2)
      (∑ j, product (scalarJet (P.metric i j)) (cov P.connection i (cov P.connection j u)))
      (cov P.modelConnection i (cov P.modelConnection i v)) := by
  have H (j : Fin n) : Weight (d+2)
      (product (scalarJet (P.metric i j)) (cov P.connection i (cov P.connection j u)))
      (if i = j then cov P.modelConnection i (cov P.modelConnection i v) else 0) := by
    have K := (Weight.scalar (P.metric i j)).product (P.cov_weight i (P.cov_weight j h))
    rw [P.normal, zero_add, show d+1+1 = d+2 by omega, product_const] at K
    split
    · subst j
      simpa only [ite_true, one_smul, one_mul] using K
    · rename_i hij
      simp [hij] at K; exact K
  simpa using Weight.sum Finset.univ _ _ (fun j _ => H j)

theorem square_weight (h : Weight d u v) : Weight (d+2) (P.square u) (P.H v) := by
  have drift (i : Fin n) : Weight (d+2)
      (product (scalarJet (P.drift i)) (cov P.connection i u)) 0 :=
    Weight.lower (by omega) ((Weight.scalar _).product (P.cov_weight i h))
  have hd := Weight.sum Finset.univ _ _ (fun i _ => drift i)
  rw [Finset.sum_const_zero] at hd
  have hc := Weight.sum Finset.univ _ _ (fun i _ => P.contracted i h)
  have hv := P.potential_weight.product h
  rw [add_comm] at hv
  simpa only [square, H, add_zero] using ((hc.neg.add hd).add hv)

theorem heat_weight (j : ℕ) : Weight (2*j) (P.heat j) (P.model j) := by
  induction j with
  | zero =>
    simpa only [heat, model, Nat.cast_zero, mul_zero, P.reciprocal, one_smul] using
      Weight.scalar (n := n) (B := B) P.invSqrtJ
  | succ j ih =>
    rw [heat, model, Nat.cast_succ, mul_add, mul_one]
    exact Weight.unitScalar _ P.reciprocal
      (Weight.euler _ (Weight.unitScalar _ P.density (P.square_weight ih)).neg)
end Local

theorem expansionTheorem : expansion := by
  intro n B _ _ P
  refine ⟨fun _ _ _ h => P.square_weight h, P.heat_weight, fun j => ?_⟩
  simpa using P.heat_weight j []

open scoped Matrix.Norms.Elementwise Kronecker ContDiff Topology
open Filter
variable {r : ℕ}
def represent : Cl n (Coef r) →ₗ[ℂ] Total n r :=
  TensorProduct.lift (Matrix.kroneckerBilinear (R := ℂ))

theorem represent_surj : Function.Surjective (represent (n := n) (r := r)) := by
  intro A
  refine ⟨∑ i, ∑ j, (Matrix.single i j (1 : ℂ)) ⊗ₜ[ℂ]
      (Matrix.of fun a b => A (i,a) (j,b)), ?_⟩
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [represent, Matrix.kroneckerBilinear, Matrix.kroneckerMapBilinear,
    Matrix.sum_apply, Matrix.single_apply, Matrix.kroneckerMap, ite_mul, ite_and]

theorem jet_lift (f : X n → Total n r) : ∃ u, realizes u f := by
  choose u hu using fun l => represent_surj (taylor f l)
  exact ⟨u, hu⟩

theorem pd_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X n → V} (hf : ContDiffAt ℝ ∞ f 0) (i : Fin n) :
    ContDiffAt ℝ ∞ (pd i f) 0 :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem euler_sum (f : X n → Total n r) (x : X n) :
    (∑ i, x i • pd i f x) = fderiv ℝ f x x := by
  unfold pd
  simp only [← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem euler_step {f g : X n → Total n r} (c : ℂ) (hf : ContDiffAt ℝ ∞ f 0)
    (h : (fun x => c • f x + fderiv ℝ f x x) =ᶠ[𝓝 0] g) (i : Fin n) :
    (fun x => (c+1) • pd i f x + fderiv ℝ (pd i f) x x) =ᶠ[𝓝 0] pd i g := by
  filter_upwards [(hf.of_le (show 2 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp),
    h.fderiv (𝕜 := ℝ)] with x hx he
  have df := hx.differentiableAt (by decide)
  have ddf := (hx.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  unfold pd
  erw [← he, fderiv_fun_add (df.const_smul c) (ddf.clm_apply differentiableAt_id),
    fderiv_fun_const_smul df c, fderiv_clm_apply ddf differentiableAt_id,
    fderiv_clm_apply ddf (differentiableAt_const _)]
  simp [add_smul, add_assoc]
  exact hx.isSymmSndFDerivAt (by simp) x (Pi.single i 1)

theorem euler_jet {f g : X n → Total n r} (c : ℂ) (hf : ContDiffAt ℝ ∞ f 0)
    (h : (fun x => c • f x + fderiv ℝ f x x) =ᶠ[𝓝 0] g) (l : List (Fin n)) :
    (c + l.length) • taylor f l = taylor g l := by
  induction l generalizing f g c with
  | nil => simpa [taylor] using h.eq_of_nhds
  | cons i l ih =>
    rw [taylor, taylor, List.length_cons, Nat.cast_add, Nat.cast_one,
      ← add_assoc, add_right_comm]
    exact ih _ (pd_smooth hf i) (euler_step c hf h i)

section Gauge
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : Fin n → X n → V}

theorem radial_derivative (i : Fin n) (x : X n)
    (h : ∀ j, DifferentiableAt ℝ (A j) x) :
    pd i (fun y => ∑ j, y j • A j y) x = (∑ j, x j • pd i (A j) x) + A i x := by
  have dp (j : Fin n) : DifferentiableAt ℝ (fun y : X n => y j) x := differentiableAt_apply j x
  unfold pd
  rw [fderiv_fun_sum (A := fun j (y : X n) => y j • A j y)
    (fun j _ => (dp j).smul (h j)), sum_apply]
  simp only [fderiv_fun_smul (dp _) (h _), add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, Finset.sum_add_distrib]
  simp [fderiv_apply, Pi.single_apply, ite_smul]

theorem radial_jets (h : ∀ i, ContDiffAt ℝ ∞ (A i) 0)
    (hr : (fun x => ∑ i, x i • A i x) =ᶠ[𝓝 0] (fun _ => 0)) (i : Fin n) :
    A i 0 = 0 ∧ ∀ j, pd i (A j) 0 + pd j (A i) 0 = 0 := by
  have hg : (fun x => (∑ j, x j • pd i (A j) x) + A i x) =ᶠ[𝓝 0] (fun _ => 0) := by
    have hd : ∀ᶠ x in 𝓝 (0 : X n), ∀ j, DifferentiableAt ℝ (A j) x := by
      rw [Filter.eventually_all]
      intro j
      exact ((h j).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp) |>.eventually (by simp)).mono
        fun _ hx => hx.differentiableAt (by decide)
    filter_upwards [hd, hr.fderiv (𝕜 := ℝ)] with x hx he
    rw [← radial_derivative i x hx]
    simp [pd, he]
  refine ⟨by simpa using hg.eq_of_nhds, fun j => ?_⟩
  have hd (k : Fin n) := (pd_smooth (h k) i).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun x => ∑ k, x k • pd i (A k) x) 0 :=
    DifferentiableAt.fun_sum fun k _ => (differentiableAt_apply k (0 : X n)).smul (hd k)
  have eq := congrArg (fun f : X n →L[ℝ] V => f (Pi.single j 1)) (hg.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_fun_add hs ((h i).differentiableAt (by simp)), add_apply] at eq
  change pd j (fun x => ∑ k, x k • pd i (A k) x) 0 + pd j (A i) 0 = _ at eq
  rw [radial_derivative j 0 hd] at eq
  simpa using eq
end Gauge

theorem Ball.radialLC (Q : Ball n r) (i : Fin n) :
    Q.LC i 0 = 0 ∧ ∀ j, pd i (Q.LC j) 0 + pd j (Q.LC i) 0 = 0 :=
  radial_jets (fun j => (Q.smooth.2.2 j).1) (Q.radial.mono fun _ hx => hx.2.1) i

theorem Ball.radialW (Q : Ball n r) (i : Fin n) :
    Q.W i 0 = 0 ∧ ∀ j, pd i (Q.W j) 0 + pd j (Q.W i) 0 = 0 :=
  radial_jets (fun j => (Q.smooth.2.2 j).2.1) (Q.radial.mono fun _ hx => hx.2.2.1) i

theorem Ball.radialL (Q : Ball n r) (i : Fin n) :
    Q.L i 0 = 0 ∧ ∀ j, pd i (Q.L j) 0 + pd j (Q.L i) 0 = 0 :=
  radial_jets (fun j => (Q.smooth.2.2 j).2.2) (Q.radial.mono fun _ hx => hx.2.2.2) i

section Smooth
variable {f g : X n → Total n r} {a b : Jet n (Cl n (Coef r))}
theorem taylor_congr (h : f =ᶠ[𝓝 0] g) (l : List (Fin n)) : taylor f l = taylor g l := by
  induction l generalizing f g with
  | nil => exact h.eq_of_nhds
  | cons i l ih =>
    rw [taylor,taylor]
    exact ih ((h.fderiv (𝕜 := ℝ)).mono fun x he => by unfold pd; erw [he]; rfl)

theorem realizes.congr (ha : realizes a f) (h : f =ᶠ[𝓝 0] g) : realizes a g :=
  fun l => (ha l).trans (taylor_congr h l)

theorem realizes.derivJet (ha : realizes a f) (i : Fin n) :
    realizes (partialJet i a) (Getzler.pd i f) := fun l => ha (i::l)

theorem smooth_diff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X n → V} (h : ContDiffAt ℝ ∞ f 0) :
    ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ f x :=
  ((h.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)).mono
    fun _ hx => hx.differentiableAt (by decide)

theorem taylor_add (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (l : List (Fin n)) : taylor (fun x => f x + g x) l = taylor f l + taylor g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    rw [taylor, taylor, taylor, ← ih (pd_smooth hf i) (pd_smooth hg i)]
    apply taylor_congr
    filter_upwards [smooth_diff hf, smooth_diff hg] with x hx hy
    unfold pd
    rw [fderiv_fun_add hx hy, add_apply]

theorem realizes.add (ha : realizes a f) (hb : realizes b g)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    realizes (a+b) (fun x => f x + g x) := by
  intro l
  rw [Pi.add_apply, map_add, ha l, hb l, taylor_add hf hg]

theorem realizes.neg (ha : realizes a f) : realizes (-a) (fun x => -f x) := by
  intro l
  rw [Pi.neg_apply, map_neg, ha l]
  clear ha
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [taylor, taylor, ih]
    congr 1
    funext x
    unfold pd
    rw [fderiv_fun_neg, neg_apply]

theorem product_partial {A : Type} [Ring A] (a b : Jet n A) (i : Fin n) :
    partialJet i (product a b) =
      product (partialJet i a) b + product a (partialJet i b) := by
  funext l
  simp [partialJet, product, splits, Function.comp_def]

theorem realizes.mul_scalar {s : X n → ℂ}
    (ha : realizes a f) (hf : ContDiffAt ℝ ∞ f 0) (hs : ContDiffAt ℝ ∞ s 0)
    (w : Jet n ℂ) (hw : ∀ l, w l = (List.foldl (fun h i => pd i h) s l) 0) :
    realizes (product (scalarJet w) a) (fun x => s x • f x) := by
  intro l
  induction l generalizing s w a f with
  | nil =>
    simp only [product, splits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, scalarJet, smul_mul_assoc, one_mul, map_smul, ha [], taylor, hw [], List.foldl_nil]
  | cons i l ih =>
    have eq : pd i (fun x => s x • f x) =ᶠ[𝓝 0]
        (fun x => pd i s x • f x + s x • pd i f x) := by
      filter_upwards [smooth_diff hs, smooth_diff hf] with x hx hy
      unfold pd
      rw [fderiv_fun_smul hx hy, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_comm]
    change represent (partialJet i (product (scalarJet w) a) l) = _
    erw [taylor, taylor_congr eq, taylor_add ((pd_smooth hs i).smul hf) (hs.smul (pd_smooth hf i)),
      product_partial, Pi.add_apply, map_add]
    exact congrArg₂ (· + ·)
      (ih ha hf (pd_smooth hs i) (partialJet i w) (fun t => hw (i::t)))
      (ih (ha.derivJet i) (pd_smooth hf i) hs w hw)
end Smooth

theorem realizes.eulerInverse {f g : X n → Total n r} {a : Jet n (Cl n (Coef r))}
    (j : ℕ) (ha : realizes a g) (hf : ContDiffAt ℝ ∞ f 0)
    (eq : (fun x => ((j+1 : ℕ) : ℂ) • f x + fderiv ℝ f x x) =ᶠ[𝓝 0] g) :
    realizes (inverseEuler (j+1) a) f := by
  intro l
  have hn : ((j+1 : ℕ) : ℂ) + l.length ≠ 0 := by
    rw [← Nat.cast_add]
    exact_mod_cast (show j+1+l.length ≠ 0 by omega)
  rw [inverseEuler, map_smul, ha l, ← euler_jet _ hf eq, inv_smul_smul₀ hn]

theorem realizes.one :
    realizes (constJet (1 : Cl n (Coef r))) (fun _ => (1 : Total n r)) := by
  intro l
  cases l with
  | nil =>
    change represent 1 = 1
    rw [represent, Algebra.TensorProduct.one_def, TensorProduct.lift.tmul]
    exact Matrix.one_kronecker_one
  | cons i l =>
    have hz (k : List (Fin n)) : taylor (fun _ => (0 : Total n r)) k = 0 := by
      induction k with
      | nil => rfl
      | cons j k ih =>
        rw [taylor]
        unfold pd
        simpa using ih
    rw [constJet, map_zero, taylor]
    unfold pd
    simpa using (hz l).symm

theorem product_const_right {A : Type} [Ring A] (a : A) (f : Jet n A) :
    product f (constJet a) = fun l => f l * a := by
  funext l
  induction l generalizing f with
  | nil => simp [product, splits, constJet]
  | cons i l ih =>
    have h := ih (partialJet i f)
    simp only [product, splits, List.map_append, List.map_map, Function.comp_def,
      List.sum_append, constJet, mul_zero, partialJet] at h ⊢
    simpa using h

def scalarTaylor (s : X n → ℂ) : Jet n ℂ :=
  fun l => (List.foldl (fun h i => pd i h) s l) 0

theorem Ball.heat_realizes (Q : Ball n r) (P : Local n (Coef r))
    (hs : ContDiffAt ℝ ∞ Q.Jhalf 0) (hn : Q.Jhalf 0 ≠ 0)
    (hp : P.sqrtJ = scalarTaylor Q.Jhalf)
    (hi : P.invSqrtJ = scalarTaylor (fun x => (Q.Jhalf x)⁻¹))
    (sq : ∀ f : X n → Total n r, ContDiffAt ℝ ∞ f 0 →
      ∀ u, realizes u f → realizes (P.square u) (Q.D (Q.D f)))
    (m : ℕ) (u : ℕ → X n → Total n r) (hu : Q.transport m u) :
    ∀ j ≤ m, realizes (P.heat j) (u j) := by
  have hinv : ContDiffAt ℝ ∞ (fun x => (Q.Jhalf x)⁻¹) 0 := hs.inv hn
  have ne := hs.continuousAt.eventually_ne hn
  intro j hj
  induction j with
  | zero =>
    have h := (realizes.one (n := n) (r := r)).mul_scalar contDiffAt_const hinv
      P.invSqrtJ (fun l => congrFun hi l)
    rw [product_const_right] at h
    simp only [mul_one] at h
    exact h.congr (hu.2.1.mono fun _ hx => hx.symm)
  | succ j ih =>
    have prev := sq _ (hu.1 j (by omega)) _ (ih (by omega))
    let f := fun x => Q.Jhalf x • u (j+1) x
    have hf : ContDiffAt ℝ ∞ f 0 := hs.smul (hu.1 _ hj)
    let z := ((j+1 : ℕ) : ℂ)
    have he : (fun x => z • f x + fderiv ℝ f x x) =ᶠ[𝓝 0]
        (fun x => -(Q.Jhalf x • Q.D (Q.D (u j)) x)) := by
      filter_upwards [hu.2.2 j hj] with x hx
      rw [← euler_sum]
      exact hx
    have hg : ContDiffAt ℝ ∞ (Q.D (Q.D (u j))) 0 := by
      have hh := (contDiffAt_const (c := z) |>.smul hf).add
        ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_id)
      apply (hinv.smul hh.neg).congr_of_eventuallyEq
      filter_upwards [he, ne] with x hx hx'
      change _ = (Q.Jhalf x)⁻¹ • -(z • f x + fderiv ℝ f x x)
      rw [hx, neg_neg, inv_smul_smul₀ hx']
    have k := (prev.mul_scalar hg hs P.sqrtJ (fun l => congrFun hp l)).neg
    rw [Local.heat]
    apply ((k.eulerInverse j hf he).mul_scalar hf hinv P.invSqrtJ (fun l => congrFun hi l)).congr
    filter_upwards [ne] with x hx
    exact inv_smul_smul₀ hx _

namespace Ball
variable (Q : Ball n r)

theorem Jhalf_zero : Q.Jhalf 0 = 1 := by simp [Jhalf, Q.origin]

theorem Jhalf_smooth : ContDiffAt ℝ ∞ Q.Jhalf 0 := by
  have ent (i j : Fin n) : ContDiffAt ℝ ∞ (fun x => Q.θ x i j) 0 := by
    let m : Spin.Rotation n →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ _ i j
    exact m.toContinuousLinearMap.contDiff.contDiffAt.comp 0 Q.smooth.1
  have hd : ContDiffAt ℝ ∞ (fun x => (Q.θ x).det) 0 := by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => ent (σ i) i)
  have h := (hd.abs (by simp [Q.origin])).sqrt (by simp [Q.origin])
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0 h

theorem e_zero : Q.e 0 = 1 := by
  simpa [Q.origin] using Q.dual.self_of_nhds

def rawTaylor {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : X n → V) : Jet n V :=
  fun l => (List.foldl (fun h i => pd i h) f l) 0

def metricJet (i j : Fin n) : Jet n ℂ :=
  scalarTaylor fun x => ((Q.e x * (Q.e x).transpose) i j : ℂ)

def omegaJet (i a b : Fin n) : Jet n ℂ := fun l => (rawTaylor (Q.LC i) l b a : ℂ)

def localData (drift : Fin n → Jet n ℂ) (scal : Jet n ℂ)
    (FW : Fin n → Fin n → Jet n (Coef r)) (FL : Fin n → Fin n → Jet n ℂ) :
    Local n (Coef r) where
  metric := Q.metricJet
  normal i j := by simp [metricJet, scalarTaylor, Q.e_zero, Matrix.one_apply]; split <;> simp
  drift := drift
  omega := Q.omegaJet
  radial i a b := by simp [omegaJet, rawTaylor, (Q.radialLC i).1]
  radial₂ i j a b := by
    have h := congrArg (fun m : Spin.Rotation n => m b a) ((Q.radialLC j).2 i)
    simpa [omegaJet, rawTaylor, ← Complex.ofReal_add] using congrArg Complex.ofReal h
  twist i := rawTaylor (Q.W i)
  det i := scalarTaylor (Q.L i)
  scal := scal
  FW := FW
  FL := FL
  sqrtJ := scalarTaylor Q.Jhalf
  invSqrtJ := scalarTaylor (fun x => (Q.Jhalf x)⁻¹)
  density := Q.Jhalf_zero
  reciprocal := by simp [scalarTaylor, Q.Jhalf_zero]
end Ball

theorem represent_mul (x y : Cl n (Coef r)) :
    represent (x*y) = represent x * represent y := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp [add_mul, ha,hb]
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add c d hc hd => simp [mul_add, hc,hd]
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact Matrix.mul_kronecker_mul a c b d

def matrixProd : Total n r →L[ℝ] Total n r →L[ℝ] Total n r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (LinearMap.mul ℝ _ x).toContinuousLinearMap
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }

section Bilinear
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : V →L[ℝ] V →L[ℝ] V) {f g : X n → V}
theorem smooth_bilin (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    ContDiffAt ℝ ∞ (fun x => M (f x) (g x)) 0 :=
  (M.contDiff.contDiffAt.comp 0 hf).clm_apply hg

theorem pd_bilin (i : Fin n) (x : X n) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => M (f y) (g y)) x = M (pd i f x) (g x) + M (f x) (pd i g x) := by
  unfold pd
  have h := (M.hasFDerivAt.comp x hf.hasFDerivAt).clm_apply hg.hasFDerivAt
  erw [h.fderiv, add_apply, add_comm]
  rfl
end Bilinear

section MatrixJet
variable {f g : X n → Total n r} {a b : Jet n (Cl n (Coef r))}

theorem smooth_mul (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    ContDiffAt ℝ ∞ (fun x => f x * g x) 0 :=
  smooth_bilin matrixProd hf hg

theorem pd_mul (i : Fin n) (x : X n) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  exact pd_bilin matrixProd i x hf hg

theorem realizes.mul (ha : realizes a f) (hb : realizes b g)
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    realizes (product a b) (fun x => f x * g x) := by
  intro l
  induction l generalizing f g a b with
  | nil =>
    change represent (product a b []) = _
    have ea : represent (a []) = f 0 := ha []
    have eb : represent (b []) = g 0 := hb []
    simp [product, splits, represent_mul, ea, eb, taylor]
  | cons i l ih =>
    have eq : pd i (fun x => f x * g x) =ᶠ[𝓝 0]
        (fun x => pd i f x * g x + f x * pd i g x) := by
      filter_upwards [smooth_diff hf,smooth_diff hg] with x hx hy
      exact pd_mul i x hx hy
    change represent (partialJet i (product a b) l) = _
    rw [taylor, taylor_congr eq, taylor_add (smooth_mul (pd_smooth hf i) hg)
      (smooth_mul hf (pd_smooth hg i)), product_partial, Pi.add_apply, map_add]
    exact congrArg₂ (· + ·) (ih (ha.derivJet i) hb (pd_smooth hf i) hg)
      (ih ha (hb.derivJet i) hf (pd_smooth hg i))
end MatrixJet

theorem realizes.sum {ι : Type} (s : Finset ι) (a : ι → Jet n (Cl n (Coef r)))
    (f : ι → X n → Total n r) (hf : ∀ i, ContDiffAt ℝ ∞ (f i) 0)
    (h : ∀ i, realizes (a i) (f i)) :
    realizes (∑ i ∈ s, a i) (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro l
    rw [Pi.zero_apply, map_zero]
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [taylor]
      unfold pd
      simpa using ih
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih (hf i) (ContDiffAt.sum fun j _ => hf j)

open Ball in
theorem realizes.linear {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : V →L[ℝ] Total n r) (f : X n → V) (hf : ContDiffAt ℝ ∞ f 0)
    (a : Jet n (Cl n (Coef r))) (ha : ∀ l, represent (a l) = M (rawTaylor f l)) :
    realizes a (fun x => M (f x)) := by
  intro l
  change represent (a l) = _
  rw [ha]
  clear ha
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [taylor]
    refine (ih _ (pd_smooth hf i)).trans (taylor_congr ?_ l)
    filter_upwards [smooth_diff hf] with x hx
    unfold pd
    erw [(M.hasFDerivAt.comp x hx.hasFDerivAt).fderiv]
    rfl

namespace Ball
variable (Q : Ball n r)

def liftW (c : Spin.Mat n) : Coef r →L[ℝ] Total n r :=
  ((Matrix.kroneckerBilinear (R := ℂ) c).restrictScalars ℝ).toContinuousLinearMap

def liftLC (a b : Fin n) : Spin.Rotation n →L[ℝ] Total n r :=
  let m : Spin.Rotation n →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ _ b a
  (Complex.ofRealCLM.comp m.toContinuousLinearMap).smulRight
    ((1/4 : ℂ) • ((Spin.generator n a * Spin.generator n b) ⊗ₖ (1 : Coef r)))

theorem liftLC_eq (a b : Fin n) (m : Spin.Rotation n) :
    liftLC (r := r) a b m = ((m b a : ℂ) / 4) •
      ((Spin.generator n a * Spin.generator n b) ⊗ₖ (1 : Coef r)) := by
  change (m b a : ℂ) • ((1/4 : ℂ) • ((Spin.generator n a * Spin.generator n b) ⊗ₖ (1 : Coef r))) = _
  rw [smul_smul, ← mul_div_assoc, mul_one]

def centralLift : ℂ →L[ℝ] Coef r :=
  (ContinuousLinearMap.id ℝ ℂ).smulRight ((1/2 : ℂ) • (1 : Coef r))

theorem centralLift_eq (z : ℂ) : centralLift (r := r) z = (z / 2) • (1 : Coef r) := by
  change z • ((1/2 : ℂ) • (1 : Coef r)) = _
  rw [smul_smul, ← mul_div_assoc, mul_one]
end Ball

structure SmoothJet (a : Jet n (Cl n (Coef r))) (f : X n → Total n r) : Prop where
  smooth : ContDiffAt ℝ ∞ f 0
  jet : realizes a f

namespace SmoothJet
variable {a b : Jet n (Cl n (Coef r))} {f g : X n → Total n r}
theorem add (h : SmoothJet a f) (k : SmoothJet b g) :
    SmoothJet (a+b) (fun x => f x + g x) :=
  ⟨h.smooth.add k.smooth, h.jet.add k.jet h.smooth k.smooth⟩

theorem neg (h : SmoothJet a f) : SmoothJet (-a) (fun x => -f x) :=
  ⟨h.smooth.neg, h.jet.neg⟩

theorem mul (h : SmoothJet a f) (k : SmoothJet b g) :
    SmoothJet (product a b) (fun x => f x * g x) :=
  ⟨smooth_mul h.smooth k.smooth, h.jet.mul k.jet h.smooth k.smooth⟩

theorem scalar (h : SmoothJet a f) {s : X n → ℂ} (hs : ContDiffAt ℝ ∞ s 0) :
    SmoothJet (product (scalarJet (scalarTaylor s)) a) (fun x => s x • f x) :=
  ⟨hs.smul h.smooth, h.jet.mul_scalar h.smooth hs _ (fun _ => rfl)⟩

theorem sum {ι : Type} (s : Finset ι) (a : ι → Jet n (Cl n (Coef r)))
    (f : ι → X n → Total n r) (h : ∀ i, SmoothJet (a i) (f i)) :
    SmoothJet (∑ i ∈ s, a i) (fun x => ∑ i ∈ s, f i x) :=
  ⟨ContDiffAt.sum fun i _ => (h i).smooth, realizes.sum s a f
    (fun i => (h i).smooth) (fun i => (h i).jet)⟩

theorem linear {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : V →L[ℝ] Total n r) (f : X n → V) (hf : ContDiffAt ℝ ∞ f 0)
    (a : Jet n (Cl n (Coef r))) (ha : ∀ l, represent (a l) = M (Ball.rawTaylor f l)) :
    SmoothJet a (fun x => M (f x)) :=
  ⟨M.contDiff.contDiffAt.comp 0 hf, realizes.linear M f hf a ha⟩
end SmoothJet

namespace Ball
variable (Q : Ball n r)
variable (dft : Fin n → Jet n ℂ) (sc : Jet n ℂ)
  (fw : Fin n → Fin n → Jet n (Coef r)) (fl : Fin n → Fin n → Jet n ℂ)

theorem conn_jet (i : Fin n) :
    SmoothJet ((Q.localData dft sc fw fl).connection i) (Q.conn i) := by
  have W := SmoothJet.linear (liftW (n := n) (r := r) 1) (Q.W i)
    (Q.smooth.2.2 i).2.1 (fun l => (1 : Spin.Mat n) ⊗ₜ[ℂ] rawTaylor (Q.W i) l)
    (fun _ => rfl)
  have L := SmoothJet.linear ((liftW (n := n) (r := r) 1).comp centralLift) (Q.L i)
    (Q.smooth.2.2 i).2.2 (fun l => (1 : Spin.Mat n) ⊗ₜ[ℂ] centralLift (r := r) (rawTaylor (Q.L i) l))
    (fun _ => rfl)
  have S (a b : Fin n) := SmoothJet.linear (liftLC (r := r) a b) (Q.LC i)
    (Q.smooth.2.2 i).1 (fun l => (Q.omegaJet i a b l / 4) •
      ((Spin.generator n a * Spin.generator n b) ⊗ₜ[ℂ] (1 : Coef r))) (by
        intro l
        rw [map_smul]
        exact (liftLC_eq (r := r) a b (rawTaylor (Q.LC i) l)).symm)
  have H := (W.add L).add (SmoothJet.sum Finset.univ _ _
    (fun a => SmoothJet.sum Finset.univ _ _ (S a)))
  convert H using 1
  · funext l
    simp only [Local.connection, localData, Pi.add_apply, Finset.sum_apply,
      TensorProduct.tmul_add, centralLift_eq, scalarTaylor, rawTaylor]
  · funext x
    simp only [conn, ContinuousLinearMap.comp_apply, centralLift_eq,
      Matrix.kronecker_add]
    refine congrArg₂ (· + ·) rfl ?_
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      (liftLC_eq (r := r) a b (Q.LC i x)).symm

def nabla (i : Fin n) (f : X n → Total n r) (x : X n) :=
  pd i f x + Q.conn i x * f x

theorem nabla_jet (i : Fin n) {a : Jet n (Cl n (Coef r))} {f : X n → Total n r}
    (h : SmoothJet a f) :
    SmoothJet (cov (Q.localData dft sc fw fl).connection i a) (Q.nabla i f) :=
  (SmoothJet.add (a := partialJet i a) (f := pd i f)
    ⟨pd_smooth h.smooth i, h.jet.derivJet i⟩ ((Q.conn_jet dft sc fw fl i).mul h))
end Ball

namespace Ball
variable (Q : Ball n r)

def inverseMetric (i j : Fin n) (x : X n) : ℂ := (Q.e x * (Q.e x).transpose) i j

theorem smooth_metric (i j : Fin n) : ContDiffAt ℝ ∞ (Q.inverseMetric i j) 0 := by
  have ent (a b : Fin n) : ContDiffAt ℝ ∞ (fun x => Q.e x a b) 0 := by
    let m : Spin.Rotation n →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ _ a b
    exact m.toContinuousLinearMap.contDiff.contDiffAt.comp 0 Q.smooth.2.1
  unfold inverseMetric
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0
    (ContDiffAt.sum (s := Finset.univ) fun a _ => (ent i a).mul (ent j a))

/-- Smooth lower order coefficients for the coordinate Lichnerowicz formula.
The two curvature fields are taken on the orthonormal frame. -/
structure Fields (n r : ℕ) where
  drift : Fin n → X n → ℂ
  sc : X n → ℂ
  fw : Fin n → Fin n → X n → Coef r
  fl : Fin n → Fin n → X n → ℂ
  hd : ∀ i, ContDiffAt ℝ ∞ (drift i) 0
  hs : ContDiffAt ℝ ∞ sc 0
  hw : ∀ a b, ContDiffAt ℝ ∞ (fw a b) 0
  hl : ∀ a b, ContDiffAt ℝ ∞ (fl a b) 0

variable (Z : Fields n r)

def data := Q.localData (fun i => scalarTaylor (Z.drift i)) (scalarTaylor Z.sc)
  (fun a b => rawTaylor (Z.fw a b)) (fun a b => scalarTaylor (Z.fl a b))

def Fields.V (x : X n) : Total n r :=
  (Z.sc x / 4) • (1 : Total n r) +
    ∑ a, ∑ b ∈ Finset.univ.filter (a < ·),
      ((Spin.generator n a * Spin.generator n b) ⊗ₖ
        (Z.fw a b x + (Z.fl a b x / 2) • (1 : Coef r)))

def quarter : ℂ →L[ℝ] Total n r :=
  (ContinuousLinearMap.id ℝ ℂ).smulRight ((1/4 : ℂ) • (1 : Total n r))

theorem quarter_eq (z : ℂ) : quarter (r := r) (n := n) z = (z/4) • (1 : Total n r) := by
  change z • ((1/4 : ℂ) • (1 : Total n r)) = _
  rw [smul_smul, ← mul_div_assoc, mul_one]

theorem V_jet : SmoothJet (Q.data Z).potential Z.V := by
  let c (a b : Fin n) := Spin.generator n a * Spin.generator n b
  have W (a b) := SmoothJet.linear (liftW (r := r) (c a b)) (Z.fw a b)
    (Z.hw a b) (fun l => c a b ⊗ₜ[ℂ] rawTaylor (Z.fw a b) l) (fun _ => rfl)
  have L (a b) := SmoothJet.linear ((liftW (r := r) (c a b)).comp centralLift) (Z.fl a b)
    (Z.hl a b) (fun l => c a b ⊗ₜ[ℂ] centralLift (r := r) (rawTaylor (Z.fl a b) l))
    (fun _ => rfl)
  have S := SmoothJet.linear (quarter (n := n) (r := r)) Z.sc Z.hs
    (fun l => (scalarTaylor Z.sc l / 4) • (1 : Cl n (Coef r))) (by
      intro l
      rw [map_smul]
      have h : represent (1 : Cl n (Coef r)) = 1 := realizes.one []
      rw [h]
      exact (quarter_eq (n := n) (r := r) _).symm)
  have H := S.add (SmoothJet.sum Finset.univ _ _
    (fun a => SmoothJet.sum (Finset.univ.filter (a < ·)) _ _
      (fun b => (W a b).add (L a b))))
  convert H using 1
  · funext l
    simp only [Local.potential, data, localData, Pi.add_apply, Finset.sum_apply, Local.F,
      TensorProduct.tmul_add, centralLift_eq, scalarTaylor, rawTaylor, c]
  · funext x
    simp only [Fields.V, ContinuousLinearMap.comp_apply, centralLift_eq, Matrix.kronecker_add]
    exact congrArg₂ (· + ·) (quarter_eq (r := r) (n := n) (Z.sc x)).symm rfl
end Ball

namespace Ball
variable (Q : Ball n r) (Z : Fields n r)

def laplace (f : X n → Total n r) (x : X n) : Total n r :=
  -(∑ i, ∑ j, Q.inverseMetric i j x • Q.nabla i (Q.nabla j f) x) +
  (∑ i, Z.drift i x • Q.nabla i f x) + Z.V x * f x

theorem laplace_jet {a : Jet n (Cl n (Coef r))} {f : X n → Total n r}
    (h : SmoothJet a f) : SmoothJet ((Q.data Z).square a) (Q.laplace Z f) := by
  have nc (i : Fin n) {u : Jet n (Cl n (Coef r))} {g : X n → Total n r}
      (k : SmoothJet u g) :
      SmoothJet (cov (Q.data Z).connection i u) (Q.nabla i g) :=
    Q.nabla_jet _ _ _ _ i k
  have rough := SmoothJet.sum Finset.univ _ _ fun i => SmoothJet.sum Finset.univ _ _
    fun j => (nc i (nc j h)).scalar (Q.smooth_metric i j)
  have drift := SmoothJet.sum Finset.univ _ _ fun i => (nc i h).scalar (Z.hd i)
  exact (rough.neg.add drift).add ((Q.V_jet Z).mul h)
end Ball

/-- Unweighted, local form of twisted Lichnerowicz needed for the coordinate bridge. -/
def localLichnerowicz : Prop :=
  ∀ {n r : ℕ} (Q : Ball n r), ∃ Z : Ball.Fields n r,
    (∀ i j, Z.fw i j 0 = pd i (Q.W j) 0 - pd j (Q.W i) 0) ∧
    (∀ i j, Z.fl i j 0 = pd i (Q.L j) 0 - pd j (Q.L i) 0) ∧
    ∀ f : X n → Total n r, ContDiffAt ℝ ∞ f 0 →
      Q.laplace Z f =ᶠ[𝓝 0] Q.D (Q.D f)

theorem geometric_of_localLichnerowicz (H : localLichnerowicz) : geometric := by
  intro n r Q
  obtain ⟨Z,hw,hl,he⟩ := H Q
  have sq (f : X n → Total n r) (hf : ContDiffAt ℝ ∞ f 0)
      (a) (ha : realizes a f) : realizes ((Q.data Z).square a) (Q.D (Q.D f)) :=
    (Q.laplace_jet Z ⟨hf,ha⟩).jet.congr (he f hf)
  refine ⟨Q.data Z, ?_, ?_, fun f hf => ⟨jet_lift f, sq f hf⟩, ?_⟩
  · intro i j a b
    simp [Local.R, Ball.data, Ball.localData, Ball.omegaJet, Ball.rawTaylor,
      (Q.radialLC i).1, (Q.radialLC j).1]
  · intro i j
    simp [Local.F, Ball.data, Ball.localData, Ball.rawTaylor, scalarTaylor,
      (Q.radialW i).1, (Q.radialW j).1, hw, hl]
  · exact Q.heat_realizes _ Q.Jhalf_smooth (by rw [Q.Jhalf_zero]; exact one_ne_zero)
      rfl rfl sq
end IndexGeometry.GEO12.Getzler

/-! ### Coordinate proof of the local Lichnerowicz identity

The global FrameLift carries a closedness hypothesis. Here all identities
are derived from the coframe and connection on a neighborhood of the pole.
Only two derivatives at nearby points are needed. -/
namespace IndexGeometry.GEO12.Getzler.Ball
open scoped Matrix.Norms.Elementwise Kronecker ContDiff Topology Matrix
open Filter Spin
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {n r : ℕ}

section Calc
variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {x : X n}
  {f g : X n → V}

lemma pd_map (L : V →L[ℝ] U) (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    pd i (fun y => L (f y)) x = L (pd i f x) := by
  unfold pd
  erw [(L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  rfl

lemma pd_eq (h : f =ᶠ[𝓝 x] g) (i : Fin n) : pd i f x = pd i g x := by
  unfold pd
  erw [h.fderiv_eq]

lemma pd_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  unfold pd
  rw [fderiv_fun_add hf hg, add_apply]

lemma pd_diff (hf : ContDiffAt ℝ 2 f x) (i : Fin n) : DifferentiableAt ℝ (pd i f) x :=
  ((hf.fderiv_right (m := 1) (by decide)).clm_apply
    (contDiffAt_const (c := Pi.single i 1))).differentiableAt (by decide)

lemma pd_symm (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have h := (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  unfold pd
  rw [fderiv_clm_apply h (differentiableAt_const _), fderiv_clm_apply h (differentiableAt_const _)]
  simp
  exact hf.isSymmSndFDerivAt (by simp) _ _

lemma pd_sum {ι : Type} [Fintype ι] (F : ι → X n → V)
    (h : ∀ j, DifferentiableAt ℝ (F j) x) (i : Fin n) :
    pd i (fun y => ∑ j, F j y) x = ∑ j, pd i (F j) x := by
  unfold pd
  rw [fderiv_fun_sum (A := F) (fun j _ => h j), sum_apply]

lemma near2 (h : ContDiffAt ℝ ∞ f 0) : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ 2 f y :=
  (h.of_le (by simp)).eventually (by simp)
end Calc


section Matrices
variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

def matProd : (Matrix ι ι 𝕜) →L[ℝ] (Matrix ι ι 𝕜) →L[ℝ] (Matrix ι ι 𝕜) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (LinearMap.mul ℝ _ x).toContinuousLinearMap
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }

variable {x : X n} {f g : X n → (Matrix ι ι 𝕜)}
lemma mat_diff (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y : X n => (f y * g y : Matrix ι ι 𝕜)) x :=
  by
    have h {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] V →L[ℝ] V)
        {u v : X n → V} (du : DifferentiableAt ℝ u x) (dv : DifferentiableAt ℝ v x) :
        DifferentiableAt ℝ (fun y => L (u y) (v y)) x :=
      (L.differentiableAt.comp x du).clm_apply dv
    exact h matProd hf hg
lemma mat_smooth (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    ContDiffAt ℝ ∞ (fun y : X n => (f y * g y : Matrix ι ι 𝕜)) 0 :=
  smooth_bilin matProd hf hg

lemma mat_pd (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pd i (fun y : X n => (f y * g y : Matrix ι ι 𝕜)) x = pd i f x * g x + f x * pd i g x :=
  pd_bilin matProd i x hf hg

def entry (a b : ι) : (Matrix ι ι 𝕜) →L[ℝ] 𝕜 :=
  (Matrix.entryLinearMap ℝ 𝕜 a b).toContinuousLinearMap

omit [DecidableEq ι] in
lemma entry_pd (hf : DifferentiableAt ℝ f x) (i : Fin n) (a b : ι) :
    pd i (fun y => f y a b) x = pd i f x a b := pd_map (V := Matrix ι ι 𝕜) (U := 𝕜) (entry a b) hf i

def curv (A : Fin n → X n → (Matrix ι ι 𝕜)) (i j : Fin n) (y : X n) :=
  pd i (A j) y - pd j (A i) y + (A i y * A j y - A j y * A i y)

lemma curv_smooth {A : Fin n → X n → (Matrix ι ι 𝕜)} (h : ∀ i, ContDiffAt ℝ ∞ (A i) 0) (i j : Fin n) :
    ContDiffAt ℝ ∞ (curv A i j) 0 :=
  ((pd_smooth (h j) i).sub (pd_smooth (h i) j)).add
    ((mat_smooth (h i) (h j)).sub (mat_smooth (h j) (h i)))

omit [DecidableEq ι] in
lemma curv_swap (A : Fin n → X n → (Matrix ι ι 𝕜)) (i j : Fin n) :
    curv A j i x = -curv A i j x := by unfold curv; abel

def deriv (A : Fin n → X n → (Matrix ι ι 𝕜)) (i : Fin n) (f : X n → (Matrix ι ι 𝕜)) (y : X n) :=
  pd i f y + A i y * f y

lemma deriv_diff {A : Fin n → X n → (Matrix ι ι 𝕜)} (h : ∀ i, DifferentiableAt ℝ (A i) x)
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) : DifferentiableAt ℝ (deriv A i f) x :=
  (pd_diff hf i).add (mat_diff (h i) (hf.differentiableAt (by decide)))

lemma deriv_comm {A : Fin n → X n → (Matrix ι ι 𝕜)} (h : ∀ i, DifferentiableAt ℝ (A i) x)
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    deriv A i (deriv A j f) x - deriv A j (deriv A i f) x = curv A i j x * f x := by
  have df := hf.differentiableAt (by decide)
  unfold deriv curv
  rw [pd_add (pd_diff hf j) (mat_diff (h j) df), pd_add (pd_diff hf i) (mat_diff (h i) df),
    mat_pd (h j) df, mat_pd (h i) df, pd_symm hf i j]
  noncomm_ring
end Matrices

structure Regular (Q : Ball n r) (x : X n) : Prop where
  θ : ContDiffAt ℝ 2 Q.θ x
  e : DifferentiableAt ℝ Q.e x
  lc : ∀ i, DifferentiableAt ℝ (Q.LC i) x
  w : ∀ i, DifferentiableAt ℝ (Q.W i) x
  line : ∀ i, DifferentiableAt ℝ (Q.L i) x
  dual : ∀ᶠ y in 𝓝 x, Q.θ y * Q.e y = 1
  skew : ∀ᶠ y in 𝓝 x, ∀ i, (Q.LC i y)ᵀ = -Q.LC i y
  tor : ∀ᶠ y in 𝓝 x, ∀ i j b, deriv Q.LC i Q.θ y b j = deriv Q.LC j Q.θ y b i

variable {Q : Ball n r} {x : X n}
theorem regular (Q : Ball n r) : ∀ᶠ x in 𝓝 0, Q.Regular x := by
  have d {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {f : Fin n → X n → V} (h : ∀ i, ContDiffAt ℝ ∞ (f i) 0) :
      ∀ᶠ x in 𝓝 0, ∀ i, DifferentiableAt ℝ (f i) x :=
    eventually_all.mpr fun i => (near2 (h i)).mono fun _ hy => hy.differentiableAt (by decide)
  filter_upwards [near2 Q.smooth.1, near2 Q.smooth.2.1, d (fun i => (Q.smooth.2.2 i).1),
    d (fun i => (Q.smooth.2.2 i).2.1), d (fun i => (Q.smooth.2.2 i).2.2),
    Q.dual.eventually_nhds, Q.skew.eventually_nhds, Q.torsion.eventually_nhds]
    with x ht he hl hw hn hd hk hr
  exact ⟨ht,he.differentiableAt (by decide),hl,hw,hn,hd,
    hk.mono fun _ hy i => (hy i).1, hr.mono fun _ hy i j b => hy i j b⟩

/-- Covariantly differentiating the first Cartan equation preserves
symmetry in the two coordinate labels. Cycling its commutator gives Bianchi. -/
lemma Regular.second (h : Q.Regular x) (i j k b : Fin n) :
    deriv Q.LC i (deriv Q.LC j Q.θ) x b k = deriv Q.LC i (deriv Q.LC k Q.θ) x b j := by
  have H : (fun y => deriv Q.LC j Q.θ y b k) =ᶠ[𝓝 x] (fun y => deriv Q.LC k Q.θ y b j) :=
    h.tor.mono fun _ hy => hy j k b
  have E := pd_eq H i
  rw [entry_pd (deriv_diff h.lc h.θ j),entry_pd (deriv_diff h.lc h.θ k)] at E
  simp only [deriv, Matrix.add_apply, Matrix.mul_apply] at E ⊢
  rw [E]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun a _ =>
    congrArg (Q.LC i x b a * ·) (h.tor.self_of_nhds j k a))

lemma Regular.cyclic (h : Q.Regular x) (i j k b : Fin n) :
    (curv Q.LC i j x * Q.θ x) b k + (curv Q.LC j k x * Q.θ x) b i +
    (curv Q.LC k i x * Q.θ x) b j = 0 := by
  simp only [← deriv_comm h.lc h.θ, Matrix.sub_apply]
  rw [h.second i j k, h.second j k i, h.second k i j]
  abel

lemma Regular.skewC (h : Q.Regular x) (i j : Fin n) :
    (curv Q.LC i j x)ᵀ = -curv Q.LC i j x := by
  have ds (a b : Fin n) : (pd a (Q.LC b) x)ᵀ = -pd a (Q.LC b) x := by
    ext k l
    have H : (fun y => Q.LC b y l k) =ᶠ[𝓝 x] (fun y => -Q.LC b y k l) :=
      h.skew.mono fun y hy => congrArg (fun m : Rotation n => m k l) (hy b)
    have E := pd_eq H a
    have hn (f : X n → ℝ) : pd a (fun y => -f y) x = -pd a f x := by
      unfold pd
      rw [fderiv_fun_neg, neg_apply]
    rw [entry_pd (h.lc b), hn, entry_pd (h.lc b)] at E
    exact E
  simp only [curv, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
    ds, h.skew.self_of_nhds, neg_mul, mul_neg]
  abel

def frameSum {V : Type} [AddCommGroup V] [Module ℝ V] (e : Rotation n)
    (A : Fin n → Fin n → V) (a b : Fin n) :=
  ∑ i, ∑ j, (e i a * e j b) • A i j

def RM (Q : Ball n r) (x : X n) (a b c d : Fin n) : ℝ :=
  frameSum (Q.e x) (fun i j => curv Q.LC i j x) a b d c

lemma RM_exp (Q : Ball n r) (x : X n) (a b c d : Fin n) :
    Q.RM x a b c d = ∑ i, ∑ j, (Q.e x i a * Q.e x j b) * curv Q.LC i j x d c := by
  simp [RM, frameSum, Matrix.sum_apply]

lemma RM_first (Q : Ball n r) (x : X n) (a b c d : Fin n) :
    Q.RM x b a c d = -Q.RM x a b c d := by
  rw [RM_exp,RM_exp,Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [curv_swap Q.LC i j, Matrix.neg_apply, mul_neg, mul_comm (Q.e x j b)]

lemma Regular.last (h : Q.Regular x) (a b c d : Fin n) :
    Q.RM x a b d c = -Q.RM x a b c d := by
  rw [RM_exp,RM_exp]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have E : curv Q.LC i j x c d = -curv Q.LC i j x d c :=
    congrArg (fun m : Rotation n => m d c) (h.skewC i j)
  rw [E, mul_neg]

lemma rotSum (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma Regular.bianchi (h : Q.Regular x) (a b c d : Fin n) :
    Q.RM x a b c d + Q.RM x b c a d + Q.RM x c a b d = 0 := by
  let F (a b c i j k : Fin n) := (Q.e x i a * Q.e x j b * Q.e x k c) *
    (curv Q.LC i j x * Q.θ x) d k
  have E (a b c : Fin n) : Q.RM x a b c d = ∑ i, ∑ j, ∑ k, F a b c i j k := by
    rw [RM_exp]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have M := congrArg (fun m : Rotation n => m d c)
      (show curv Q.LC i j x * Q.θ x * Q.e x = curv Q.LC i j x by
        rw [mul_assoc, h.dual.self_of_nhds, mul_one])
    change (∑ k, (curv Q.LC i j x * Q.θ x) d k * Q.e x k c) = _ at M
    rw [← M, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by unfold F; ring
  rw [E,E,E, ← rotSum (F b c a), ← rotSum (F c a b), ← rotSum (fun i j k => F c a b j k i)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => ?_
  unfold F
  linear_combination (Q.e x i a * Q.e x j b * Q.e x k c) * h.cyclic i j k d

lemma Regular.pair (h : Q.Regular x) (a b c d : Fin n) :
    Q.RM x c d a b = Q.RM x a b c d := by
  have H (i j k l : Fin n) : Q.RM x i j k l - Q.RM x i k j l + Q.RM x j k i l = 0 := by
    have B := h.bianchi i j k l
    rw [RM_first Q x i k] at B
    linarith
  have A := H a b c d
  have B := H a b d c
  have C := H a c d b
  have D := H b c d a
  rw [h.last a b c d] at B
  rw [h.last a c b d, h.last a d b c] at C
  rw [h.last b c a d, h.last b d a c, h.last c d a b] at D
  linarith

/-- Christoffel matrices obtained by converting ∇ᵢθ to the coordinate frame. -/
def gamma (Q : Ball n r) (i : Fin n) (y : X n) :=
  Q.e y * deriv Q.LC i Q.θ y

lemma Regular.gamma_symm (h : Q.Regular x) (i j k : Fin n) :
    Q.gamma i x k j = Q.gamma j x k i := by
  simp only [gamma, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun b _ =>
    congrArg (Q.e x k b * ·) (h.tor.self_of_nhds i j b)

lemma Regular.de (h : Q.Regular x) (i : Fin n) :
    pd i Q.e x = Q.e x * Q.LC i x - Q.gamma i x * Q.e x := by
  have H := pd_eq (f := fun y => Q.θ y * Q.e y) (g := fun _ => 1) h.dual i
  rw [mat_pd (h.θ.differentiableAt (by decide)) h.e] at H
  have eθ := mul_eq_one_comm.mp h.dual.self_of_nhds
  have h0 : pd i (fun _ => (1 : Rotation n)) x = 0 := by simp [pd]
  rw [h0] at H
  have D := congrArg (Q.e x * ·) H
  rw [mul_add, ← mul_assoc (Q.e x) (Q.θ x), eθ, one_mul, mul_zero] at D
  unfold gamma deriv
  rw [mul_add, add_mul, mul_assoc (Q.e x) (Q.LC i x * Q.θ x),
    mul_assoc (Q.LC i x), h.dual.self_of_nhds, mul_one,
    mul_assoc (Q.e x) (pd i Q.θ x)]
  rw [eq_neg_of_add_eq_zero_right D]
  abel

def drift (Q : Ball n r) (k : Fin n) (y : X n) : ℝ :=
  ∑ i, ∑ j, (Q.e y * (Q.e y)ᵀ) i j * Q.gamma i y k j

lemma gamma_smooth (Q : Ball n r) (i : Fin n) :
    ContDiffAt ℝ ∞ (Q.gamma i) 0 :=
  mat_smooth Q.smooth.2.1 ((pd_smooth Q.smooth.1 i).add
    (mat_smooth (Q.smooth.2.2 i).1 Q.smooth.1))

lemma ent_smooth {f : X n → Rotation n} (h : ContDiffAt ℝ ∞ f 0) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y => f y i j) 0 :=
  (entry (𝕜 := ℝ) i j).contDiff.contDiffAt.comp 0 h

lemma drift_smooth (Q : Ball n r) (k : Fin n) : ContDiffAt ℝ ∞ (Q.drift k) 0 := by
  unfold drift
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.mul ?_
    (ent_smooth (Q.gamma_smooth i) k j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact ContDiffAt.sum (s := Finset.univ) fun a _ =>
    (ent_smooth Q.smooth.2.1 i a).mul (ent_smooth Q.smooth.2.1 j a)

/-! The operators C, T and S act on the same tensor product. They represent
Clifford multiplication, coefficient endomorphisms and the spin Lie algebra
action, respectively. All curvature contractions below use real scalars. -/

def C (a : Fin n) : Total n r := generator n a ⊗ₖ (1 : Coef r)

def T (n : ℕ) (A : Coef r) : Total n r := (1 : Mat n) ⊗ₖ A

def S (A : Rotation n) : Total n r :=
  (1/4 : ℝ) • ∑ a, ∑ b, A b a • (C a * C b : Total n r)

lemma CC (a b : Fin n) :
    (C a * C b : Total n r) = (generator n a * generator n b) ⊗ₖ (1 : Coef r) := by
  rw [C,C, ← Matrix.mul_kronecker_mul, one_mul]

lemma CT (a : Fin n) (A : Coef r) : C a * T n A = T n A * C a := by
  rw [C,T, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    one_mul, mul_one, one_mul, mul_one]

lemma T_mul (A B : Coef r) : T n (A*B) = T n A * T n B := by
  rw [T,T,T, ← Matrix.mul_kronecker_mul, one_mul]

lemma ST (A : Rotation n) (B : Coef r) : S A * T n B = T n B * S A := by
  have hc (a b : Fin n) : C a * C b * T n B = T n B * (C a * C b) := by
    rw [mul_assoc, CT, ← mul_assoc, CT, mul_assoc]
  simp only [S, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum,
    hc]

lemma conn_eq (Q : Ball n r) (i : Fin n) (y : X n) :
    Q.conn i y = T n (Q.W i y + (Q.L i y / 2) • (1 : Coef r)) + S (Q.LC i y) := by
  simp only [conn, T, S, Finset.smul_sum, smul_smul, CC, ← Complex.coe_smul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    div_mul_eq_mul_div, one_mul]

def CAR (n r : ℕ) : Prop := ∀ i j : Fin n,
  (C i * C j + C j * C i : Total n r) = if i = j then (-2 : ℝ) • (1 : Total n r) else 0

lemma CAR.comm (h : CAR n r) (a b k : Fin n) :
    C a * C b * C k - C k * (C a * C b) =
    (2 : ℝ) • ((if a = k then C b else 0) - (if b = k then C a else 0) : Total n r) := by
  calc
    _ = C a * (C b * C k + C k * C b) - (C a * C k + C k * C a) * C b := by noncomm_ring
    _ = _ := by
      rw [h a k, h b k]
      split_ifs <;> simp [smul_sub]
      abel

lemma CAR.SC (h : CAR n r) (A : Rotation n) (sk : Aᵀ = -A) (k : Fin n) :
    S A * C k - C k * S A = ∑ a, A a k • (C a : Total n r) := by
  have ha (a : Fin n) : A k a = -A a k := congrArg (fun m : Rotation n => m a k) sk
  unfold S
  simp only [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum,
    ← smul_sub, ← Finset.sum_sub_distrib, h.comm]
  simp only [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero]
  simp [ha]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by module

def spinLin : Rotation n →L[ℝ] Total n r :=
  LinearMap.toContinuousLinearMap
    { toFun := S
      map_add' := by intros; simp [S,add_smul,Finset.sum_add_distrib,smul_add]
      map_smul' := by
        intro c A
        simp only [S, Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul]
        simp [mul_left_comm] }

lemma CAR.SS (h : CAR n r) (A B : Rotation n) (sk : Aᵀ = -A) :
    (S A * S B - S B * S A : Total n r) = S (A * B - B * A) := by
  have hs (i k : Fin n) : A k i = -A i k := congrArg (fun m : Rotation n => m i k) sk
  have he (a b : Fin n) :
      (S A * (C a * C b) - C a * C b * S A : Total n r) =
      (∑ k, A k a • (C k : Total n r)) * C b + C a * (∑ k, A k b • (C k : Total n r)) := by
    rw [← h.SC A sk a, ← h.SC A sk b]
    noncomm_ring
  change S A * ((1/4 : ℝ) • ∑ a, ∑ b, B b a • (C a * C b : Total n r)) -
    ((1/4 : ℝ) • ∑ a, ∑ b, B b a • (C a * C b : Total n r)) * S A = _
  simp only [smul_mul_assoc,mul_smul_comm,Finset.sum_mul,Finset.mul_sum,
    ← smul_sub,← Finset.sum_sub_distrib,he]
  simp only [S, Matrix.sub_apply, Matrix.mul_apply, sub_smul, Finset.sum_smul,
    smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← smul_add, sub_eq_add_neg, add_comm _ (-_)]
  congr 1
  simp only [Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hs k a, mul_neg, neg_smul]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

def twistA (Q : Ball n r) (i : Fin n) (y : X n) :=
  Q.W i y + (Q.L i y / 2) • (1 : Coef r)

def tLin (n : ℕ) : Coef r →L[ℝ] Total n r :=
  ((Matrix.kroneckerBilinear (R := ℂ) (1 : Mat n)).restrictScalars ℝ).toContinuousLinearMap

def halfLin : ℂ →L[ℝ] Coef r :=
  (ContinuousLinearMap.id ℝ ℂ).smulRight ((1/2 : ℂ) • (1 : Coef r))

lemma half_eq (z : ℂ) : halfLin (r := r) z = (z/2) • (1 : Coef r) := by
  change z • ((1/2 : ℂ) • (1 : Coef r)) = _
  rw [smul_smul, ← mul_div_assoc, mul_one]

lemma twist_eq (Q : Ball n r) (i : Fin n) :
    Q.twistA i = fun y => Q.W i y + halfLin (Q.L i y) := by
  funext y
  rw [twistA,half_eq]

lemma Regular.dt (h : Q.Regular x) (i : Fin n) : DifferentiableAt ℝ (Q.twistA i) x := by
  rw [twist_eq]
  exact (h.w i).add ((halfLin (r := r)).differentiableAt.comp x (h.line i))

lemma conn_lin (Q : Ball n r) (i : Fin n) :
    Q.conn i = fun y => tLin n (Q.twistA i y) + spinLin (Q.LC i y) :=
  funext (Q.conn_eq i)

lemma Regular.dc (h : Q.Regular x) (i : Fin n) : DifferentiableAt ℝ (Q.conn i) x := by
  rw [conn_lin]
  exact ((tLin (r := r) n).differentiableAt.comp x (h.dt i)).add
    ((spinLin (n := n) (r := r)).differentiableAt.comp x (h.lc i))

lemma Regular.dconn (h : Q.Regular x) (i j : Fin n) :
    pd i (Q.conn j) x = T n (pd i (Q.twistA j) x) + S (pd i (Q.LC j) x) := by
  rw [conn_lin]
  erw [pd_add ((tLin (r := r) n).differentiableAt.comp x (h.dt j))
    ((spinLin (n := n) (r := r)).differentiableAt.comp x (h.lc j))]
  exact congrArg₂ (· + ·) (pd_map (tLin n) (h.dt j) i) (pd_map spinLin (h.lc j) i)

lemma Regular.curv_conn (h : Q.Regular x) (hc : CAR n r) (i j : Fin n) :
    curv Q.conn i j x = T n (curv Q.twistA i j x) + S (curv Q.LC i j x) := by
  have ht (a b : Coef r) : T n (a-b) = T n a - T n b := map_sub (tLin n) a b
  have hs (a b : Rotation n) : (S (a-b) : Total n r) = S a - S b :=
    map_sub (spinLin (r := r)) a b
  have ht' (a b : Coef r) : T n (a+b) = T n a + T n b := map_add (tLin n) a b
  have hs' (a b : Rotation n) : (S (a+b) : Total n r) = S a + S b :=
    map_add (spinLin (r := r)) a b
  unfold curv
  rw [h.dconn,h.dconn,ht',hs',ht,hs,ht,T_mul,T_mul,
    ← hc.SS _ _ (h.skew.self_of_nhds i)]
  simp only [conn_eq, twistA, add_mul, mul_add, ST]
  abel

lemma Regular.twist_curv (h : Q.Regular x) (i j : Fin n) :
    curv Q.twistA i j x = curv Q.W i j x + halfLin (pd i (Q.L j) x - pd j (Q.L i) x) := by
  have dc (a b : Fin n) :
      pd a (Q.twistA b) x = pd a (Q.W b) x + halfLin (pd a (Q.L b) x) := by
    rw [twist_eq]
    erw [pd_add (h.w b) ((halfLin (r := r)).differentiableAt.comp x (h.line b))]
    exact congrArg (_ + ·) (pd_map halfLin (h.line b) a)
  unfold curv
  rw [dc,dc,map_sub]
  simp only [twistA, add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_add]
  rw [smul_comm (Q.L i x / 2) (Q.L j x / 2)]
  abel

def formW (Q : Ball n r) (a b : Fin n) (y : X n) :=
  frameSum (Q.e y) (fun i j => curv Q.W i j y) a b

def formL (Q : Ball n r) (a b : Fin n) (y : X n) :=
  frameSum (Q.e y) (fun i j => pd i (Q.L j) y - pd j (Q.L i) y) a b

def formT (Q : Ball n r) (a b : Fin n) (y : X n) :=
  frameSum (Q.e y) (fun i j => curv Q.twistA i j y) a b

lemma Regular.form_eq (h : Q.Regular x) (a b : Fin n) :
    Q.formT a b x = Q.formW a b x + (Q.formL a b x / 2) • (1 : Coef r) := by
  rw [← half_eq]
  simp only [formT,formW,formL,frameSum,h.twist_curv,smul_add,Finset.sum_add_distrib,map_sum,
    map_smul]

lemma Regular.frame_curv (h : Q.Regular x) (hc : CAR n r) (a b : Fin n) :
    frameSum (Q.e x) (fun i j => curv Q.conn i j x) a b =
      T n (Q.formT a b x) + S (frameSum (Q.e x) (fun i j => curv Q.LC i j x) a b) := by
  change _ = tLin n (Q.formT a b x) + spinLin (frameSum (Q.e x) (fun i j => curv Q.LC i j x) a b)
  simp only [formT,frameSum,h.curv_conn hc,smul_add,Finset.sum_add_distrib,map_sum,map_smul]
  rfl
open private contraction_sum from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.CliffordContraction

def scalarR (Q : Ball n r) (y : X n) := ∑ a, ∑ b, Q.RM y a b b a

lemma Regular.spin_contraction (h : Q.Regular x) (hc : CAR n r) :
    (∑ a, ∑ b, (C a * C b : Total n r) *
      S (frameSum (Q.e x) (fun i j => curv Q.LC i j x) a b)) =
      (Q.scalarR x / 2) • (1 : Total n r) := by
  have H := contraction_sum (C (r := r)) hc (Q.RM x) (Q.RM_first x)
      h.last h.pair h.bianchi
  simp only [S, Finset.mul_sum, mul_smul_comm, ← mul_assoc, ← Finset.smul_sum]
  change (1/4 : ℝ) • (∑ a, ∑ b, ∑ i, ∑ j,
    Q.RM x a b i j • (C a * C b * C i * C j : Total n r)) = _
  rw [H,smul_smul,scalarR]
  congr 1
  ring

lemma CAR.off (h : CAR n r) {a b : Fin n} (e : a ≠ b) :
    (C b * C a : Total n r) = -(C a * C b) :=
  eq_neg_of_add_eq_zero_right (by rw [h a b, ite_eq_right e])

lemma half_pair (F : Fin n → Fin n → Total n r) (sym : ∀ a b, F a b = F b a)
    (diag : ∀ a, F a a = 0) :
    (1/2 : ℝ) • (∑ a, ∑ b, F a b) = ∑ a, ∑ b ∈ Finset.univ.filter (a < ·), F a b := by
  let G (a b : Fin n) := if a < b then F a b else 0
  have he (a b : Fin n) : F a b = G a b + G b a := by
    rcases lt_trichotomy a b with h|h|h
    · simp [G,h,h.not_gt]
    · subst b; simp [G,diag]
    · simp [G,h,h.not_gt,sym a b]
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun b _ => he a b
  rw [eq]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => G b a)]
  simp only [G,Finset.sum_filter]
  module

lemma Regular.W_contraction (h : Q.Regular x) (hc : CAR n r) :
    (1/2 : ℝ) • (∑ a, ∑ b, C a * C b * T n (Q.formT a b x)) =
      ∑ a, ∑ b ∈ Finset.univ.filter (a < ·),
        (generator n a * generator n b) ⊗ₖ
          (Q.formW a b x + (Q.formL a b x / 2) • (1 : Coef r)) := by
  have swap (a b : Fin n) : Q.formT b a x = -Q.formT a b x := by
    unfold formT frameSum
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [curv_swap Q.twistA i j, mul_comm, smul_neg]
  have diag (a : Fin n) : Q.formT a a x = 0 := by
    have hd := swap a a
    exact (smul_right_injective (Coef r) (two_ne_zero : (2 : ℝ) ≠ 0))
      (by dsimp only; rw [smul_zero,two_smul, ← sub_neg_eq_add, ← hd,sub_self])
  have td : T n (0 : Coef r) = 0 := map_zero (tLin n)
  have tn (u : Coef r) : T n (-u) = -T n u := map_neg (tLin n) u
  rw [half_pair]
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [h.form_eq, CC, T, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  · intro a b
    by_cases e : a = b
    · subst b; rfl
    rw [hc.off e, swap a b, tn, neg_mul, mul_neg, neg_neg]
  · intro a
    rw [diag,td,mul_zero]

def Vcurv (Q : Ball n r) (x : X n) : Total n r :=
  (Q.scalarR x / 4) • (1 : Total n r) +
  ∑ a, ∑ b ∈ Finset.univ.filter (a < ·),
    (generator n a * generator n b) ⊗ₖ
      (Q.formW a b x + (Q.formL a b x / 2) • (1 : Coef r))

lemma Regular.contraction (h : Q.Regular x) (hc : CAR n r) :
    (1/2 : ℝ) • (∑ a, ∑ b, C a * C b *
      frameSum (Q.e x) (fun i j => curv Q.conn i j x) a b) = Q.Vcurv x := by
  simp only [h.frame_curv hc,mul_add,Finset.sum_add_distrib,smul_add,
    h.W_contraction hc,h.spin_contraction hc,Vcurv]
  rw [add_comm, smul_smul]
  congr 2
  ring

lemma CAR.split (hc : CAR n r) (H : Fin n → Fin n → Total n r) :
    (∑ a, ∑ b, C a * C b * H a b) =
      -(∑ a, H a a) + (1/2 : ℝ) • (∑ a, ∑ b, C a * C b * (H a b - H b a)) := by
  have E : (∑ a, ∑ b, (C a * C b + C b * C a) * H a b) =
      (-2 : ℝ) • (∑ a, H a a) := by
    unfold CAR at hc; simp [hc,ite_mul, Finset.smul_sum]
  simp only [add_mul,Finset.sum_add_distrib] at E
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun a b => C a * C b * H b a),
      eq_sub_of_add_eq' E]
  module

lemma frame_trace (e : Rotation n) (A : Fin n → Fin n → Total n r) :
    (∑ a, frameSum e A a a) = ∑ i, ∑ j, (e * eᵀ) i j • A i j := by
  unfold frameSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul]

def Hess (Q : Ball n r) (f : X n → Total n r) (y : X n) (i j : Fin n) :=
  deriv Q.conn i (deriv Q.conn j f) y - ∑ k, Q.gamma i y k j • deriv Q.conn k f y

lemma Regular.hess_skew (h : Q.Regular x) {f : X n → Total n r}
    (hf : ContDiffAt ℝ 2 f x) (a b : Fin n) :
    frameSum (Q.e x) (Q.Hess f x) a b - frameSum (Q.e x) (Q.Hess f x) b a =
      frameSum (Q.e x) (fun i j => curv Q.conn i j x) a b * f x := by
  unfold frameSum
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (Q.e x j b), ← smul_sub, smul_mul_assoc, ← deriv_comm h.dc hf]
  unfold Hess
  simp only [h.gamma_symm j i, sub_sub_sub_cancel_right]

lemma trace_hess (Q : Ball n r) (x : X n) (f : X n → Total n r) :
    -(∑ a, frameSum (Q.e x) (Q.Hess f x) a a) =
    -(∑ i, ∑ j, Q.inverseMetric i j x • Q.nabla i (Q.nabla j f) x) +
      ∑ k, Q.drift k x • Q.nabla k f x := by
  rw [frame_trace]
  simp only [Hess, smul_sub, Finset.sum_sub_distrib, inverseMetric, Complex.coe_smul,
    neg_sub, drift, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [sub_eq_neg_add]
  refine congrArg₂ (· + ·) rfl ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

def rowC (j : Fin n) : Rotation n →L[ℝ] Total n r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ∑ a, A j a • (C a : Total n r)
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum,smul_smul] }

lemma row_eq (j : Fin n) (A : Rotation n) :
    rowC (r := r) j A = ∑ a, A j a • (C a : Total n r) := rfl

def c (Q : Ball n r) (j : Fin n) (y : X n) : Total n r := rowC j (Q.e y)

lemma D_eq (Q : Ball n r) (f : X n → Total n r) :
    Q.D f = fun y => ∑ j, Q.c j y * deriv Q.conn j f y := by
  funext y
  rw [D,Finset.sum_comm]
  simp only [c,row_eq,Finset.sum_mul,smul_mul_assoc,Complex.coe_smul,deriv,C]

lemma Regular.cdiff (h : Q.Regular x) (j : Fin n) : DifferentiableAt ℝ (Q.c j) x :=
  (rowC (r := r) j).differentiableAt.comp x h.e

/-- Clifford compatibility in the coordinate coframe. The Christoffel
correction here supplies exactly the drift in the rough Laplacian. -/
lemma Regular.compat (h : Q.Regular x) (hc : CAR n r) (i j : Fin n) :
    pd i (Q.c j) x + (Q.conn i x * Q.c j x - Q.c j x * Q.conn i x) =
      -(∑ k, Q.gamma i x j k • Q.c k x) := by
  have E : pd i (Q.c j) x = rowC j (pd i Q.e x) := pd_map (rowC j) h.e i
  have K (a : Fin n) : Q.conn i x * C a - C a * Q.conn i x =
      ∑ b, Q.LC i x b a • (C b : Total n r) := by
    rw [conn_eq, add_mul, mul_add, CT, add_sub_add_left_eq_sub,
      hc.SC _ (h.skew.self_of_nhds i)]
  rw [E,h.de,map_sub]
  have L (A B : Rotation n) : rowC (r := r) j (A * B) =
      ∑ k, A j k • rowC (r := r) k B := by
    simp only [row_eq,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
  simp only [L,c,row_eq,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    ← Finset.sum_sub_distrib, ← smul_sub,K]
  have sk (a b : Fin n) : Q.LC i x b a = -Q.LC i x a b :=
    congrArg (fun A : Rotation n => A a b) (h.skew.self_of_nhds i)
  simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have H : (∑ b, Q.LC i x b k • (C b : Total n r)) =
      -(∑ a, Q.LC i x k a • (C a : Total n r)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [sk k b,neg_smul]
  rw [H,smul_neg]
  abel

lemma Regular.nablaC (h : Q.Regular x) (hc : CAR n r) (i j : Fin n)
    {g : X n → Total n r} (hg : DifferentiableAt ℝ g x) :
    deriv Q.conn i (fun y => Q.c j y * g y) x =
      Q.c j x * deriv Q.conn i g x - (∑ k, Q.gamma i x j k • Q.c k x) * g x := by
  have E := h.compat hc i j
  unfold deriv
  rw [mat_pd (h.cdiff j) hg, eq_sub_of_add_eq E]
  noncomm_ring

lemma Regular.nablaD (h : Q.Regular x) (hc : CAR n r) (i : Fin n)
    {f : X n → Total n r} (hf : ContDiffAt ℝ 2 f x) :
    deriv Q.conn i (Q.D f) x = ∑ j, Q.c j x * Q.Hess f x i j := by
  have d (j : Fin n) := deriv_diff h.dc hf j
  rw [D_eq]
  let G := fun j y => Q.c j y * deriv Q.conn j f y
  have E : deriv Q.conn i (fun y => ∑ j, G j y) x = ∑ j, deriv Q.conn i (G j) x := by
    unfold deriv
    rw [pd_sum G (fun j => mat_diff (h.cdiff j) (d j)),Finset.mul_sum,Finset.sum_add_distrib]
  rw [E]
  unfold G
  simp only [h.nablaC hc _ _ (d _),Hess, mul_sub,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun j k => Q.gamma i x j k • (Q.c k x * deriv Q.conn j f x))]

lemma coord_to_frame (Q : Ball n r) (x : X n) (A : Fin n → Fin n → Total n r) :
    (∑ i, Q.c i x * ∑ j, Q.c j x * A i j) =
    ∑ a, ∑ b, C a * C b * frameSum (Q.e x) A a b := by
  simp only [c,row_eq,frameSum,Finset.mul_sum,Finset.sum_mul,smul_mul_assoc,mul_smul_comm,
    Finset.smul_sum, smul_smul, mul_assoc]
  let F (p q : Fin n × Fin n) := (Q.e x p.1 q.1 * Q.e x p.2 q.2) •
    (C q.1 * (C q.2 * A p.1 p.2))
  have E : (∑ p, ∑ q, F p q) = ∑ q, ∑ p, F p q := Finset.sum_comm
  simp only [Fintype.sum_prod_type, F] at E
  refine Eq.trans ?_ E
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

theorem Regular.square (h : Q.Regular x) (hc : CAR n r) {f : X n → Total n r}
    (hf : ContDiffAt ℝ 2 f x) :
    Q.D (Q.D f) x =
    -(∑ i, ∑ j, Q.inverseMetric i j x • Q.nabla i (Q.nabla j f) x) +
      (∑ k, Q.drift k x • Q.nabla k f x) + Q.Vcurv x * f x := by
  rw [D_eq Q (Q.D f)]
  simp only [h.nablaD hc _ hf]
  rw [coord_to_frame,hc.split,trace_hess, ← h.contraction hc, smul_mul_assoc]
  simp only [h.hess_skew hf, Finset.sum_mul, mul_assoc]

lemma frameSmooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : Ball n r) {A : Fin n → Fin n → X n → V}
    (h : ∀ i j, ContDiffAt ℝ ∞ (A i j) 0) (a b : Fin n) :
    ContDiffAt ℝ ∞ (fun y => frameSum (Q.e y) (fun i j => A i j y) a b) 0 :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((ent_smooth Q.smooth.2.1 i a).mul (ent_smooth Q.smooth.2.1 j b)).smul (h i j)

lemma scalarSmooth (Q : Ball n r) : ContDiffAt ℝ ∞ Q.scalarR 0 := by
  unfold scalarR
  exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
    ent_smooth (Q.frameSmooth (curv_smooth (fun i => (Q.smooth.2.2 i).1)) a b) a b

def fields (Q : Ball n r) : Fields n r where
  drift k y := Q.drift k y
  sc y := Q.scalarR y
  fw := Q.formW
  fl := Q.formL
  hd k := Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (Q.drift_smooth k)
  hs := Complex.ofRealCLM.contDiff.contDiffAt.comp 0 Q.scalarSmooth
  hw a b := Q.frameSmooth (curv_smooth (fun i => (Q.smooth.2.2 i).2.1)) a b
  hl a b := Q.frameSmooth (A := fun i j y => pd i (Q.L j) y - pd j (Q.L i) y)
    (fun i j => (pd_smooth (Q.smooth.2.2 j).2.2 i).sub
      (pd_smooth (Q.smooth.2.2 i).2.2 j)) a b

lemma fieldsV (Q : Ball n r) (x : X n) : Q.fields.V x = Q.Vcurv x := by
  simp only [Fields.V, fields, Vcurv, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    Complex.coe_smul]

lemma frame_one {V : Type} [AddCommGroup V] [Module ℝ V] (A : Fin n → Fin n → V) (a b : Fin n) :
    frameSum 1 A a b = A a b := by
  simp [frameSum, Matrix.one_apply, mul_ite, ite_smul]

lemma liftedCAR (h : ∀ i j : Fin n, generator n i * generator n j +
    generator n j * generator n i = if i = j then (-2 : ℂ) • (1 : Mat n) else 0) :
    CAR n r := by
  intro i j
  rw [CC,CC,← Matrix.add_kronecker,h]
  split
  · rw [Matrix.smul_kronecker, Matrix.one_kronecker_one, ← Complex.coe_smul]
    simp
  · rw [Matrix.zero_kronecker]

theorem local_formula : localLichnerowicz := by
  intro n r Q
  refine ⟨Q.fields, ?_, ?_, ?_⟩
  · intro i j
    change Q.formW i j 0 = _
    rw [formW, Q.e_zero, frame_one]
    simp [curv, (Q.radialW i).1, (Q.radialW j).1]
  · intro i j
    change Q.formL i j 0 = _
    rw [formL, Q.e_zero, frame_one]
  · intro f hf
    filter_upwards [Q.regular, near2 hf] with x hx hfx
    have hc : CAR n r := liftedCAR SpinAction.generatorCAR
    rw [hx.square hc hfx, laplace, fieldsV]
    simp only [fields, Complex.coe_smul]

end IndexGeometry.GEO12.Getzler.Ball

namespace IndexGeometry.GEO12.Getzler

theorem geometricTheorem : geometric :=
  geometric_of_localLichnerowicz Ball.local_formula

end IndexGeometry.GEO12.Getzler
