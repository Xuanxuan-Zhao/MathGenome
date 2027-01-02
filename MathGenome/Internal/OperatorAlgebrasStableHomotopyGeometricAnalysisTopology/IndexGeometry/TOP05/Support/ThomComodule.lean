import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomEdgeComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_12
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MilnorProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.MilnorConvolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.UniversalSquareStep
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OddPower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomComodule
import Mathlib.RingTheory.PowerSeries.Expand

noncomputable section
namespace IndexGeometry.TOP05.ThomComodule
open ThomComoduleSpec PowerSeries
variable {R : Type} [CommRing R]

@[simp] theorem unit_zero (a : ℕ → R) : constantCoeff (unitSeries a) = 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [unitSeries]

@[simp] theorem unit_succ (a : ℕ → R) (n : ℕ) :
    coeff (n+1) (unitSeries a) = a n := by simp [unitSeries]

@[simp] theorem strict_zero (a : ℕ → R) : constantCoeff (strict a) = 0 := by
  simp [strict]

@[simp] theorem strict_succ (a : ℕ → R) (n : ℕ) :
    coeff (n+1) (strict a) = coeff n (unitSeries a) := by
  simp [strict]

theorem substOK (a : ℕ → R) : HasSubst (strict a) :=
  .of_constantCoeff_zero (strict_zero a)

theorem formula (b d : ℕ → R) (n : ℕ) :
    compose b d n = b n + d n +
      ∑ i ∈ Finset.range n, b i * coeff (n-i) (unitSeries d ^ (i+2)) := by
  unfold compose
  rw [coeff_subst' (substOK d), finsum_eq_sum_of_support_subset _
    (s := Finset.range (n+2+1))]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [smul_eq_mul, strict_succ, unit_succ, coeff_zero_eq_constantCoeff,
      strict_zero, unit_zero, zero_mul, one_mul, add_zero]
    simp only [strict, mul_pow, coeff_mul_X_pow', Nat.add_le_add_iff_right,
      Nat.add_sub_add_right, le_refl, ite_true, tsub_self, coeff_zero_eq_constantCoeff,
      map_pow, unit_zero, one_pow, mul_one]
    simp only [Nat.zero_le, ite_true, Nat.zero_add, pow_one, show n+2-1 = n+1 by omega, unit_succ]
    rw [add_comm, add_assoc (b n) (d n), add_comm (d n)]
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    simp [(Finset.mem_range.mp hi).le]
  · intro i hi
    change i ∈ Finset.range _
    rw [Finset.mem_range]
    by_contra! he
    apply hi
    simp [strict, mul_pow, coeff_mul_X_pow', show ¬ i ≤ n+2 by omega]

private theorem coeff_agree (a b : ℕ → R) (n : ℕ) (h : ∀ i < n, a i = b i)
    (k j : ℕ) (hj : j ≤ n) :
    coeff j (unitSeries a ^ k) = coeff j (unitSeries b ^ k) := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨u,v⟩ huv
    have he : u + v = j := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    dsimp
    rw [ih u (by omega)]
    cases v with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ v => simp [h v (by omega)]

theorem triangular (p : ℕ) (a b : ℕ → R) (n : ℕ) (h : ∀ i < n, a i = b i) :
    splitMap p a n - a n = splitMap p b n - b n := by
  classical
  have hs (c : ℕ → R) :
      part (fun i => ¬special p i) c n + part (special p) c n = c n := by
    by_cases e : special p n <;> simp [part,e]
  have hp (s : ℕ → Prop) (i : ℕ) (hi : i < n) : part s a i = part s b i := by
    simp [part,h i hi]
  unfold splitMap
  rw [formula, formula, hs, hs, add_sub_cancel_left, add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hp _ i (Finset.mem_range.mp hi), coeff_agree _ _ n (hp _) _ _ (Nat.sub_le ..)]

def recover (p : ℕ) (b : ℕ → R) (n : ℕ) : R :=
  let a := fun i => if _h : i < n then recover p b i else 0
  b n - splitMap p a n
termination_by n

theorem right_inverse (p : ℕ) (b : ℕ → R) : splitMap p (recover p b) = b := by
  funext n
  let a := fun i => if i < n then recover p b i else 0
  have h := triangular p (recover p b) a n (by intro i hi; simp [a,hi])
  have ha : a n = 0 := by simp [a]
  have hr : recover p b n = b n - splitMap p a n := by
    rw [recover]
    simp [a]
  rw [hr,ha,sub_zero] at h
  exact sub_eq_iff_eq_add.mp h |>.trans (add_sub_cancel ..)

theorem bijective_points (p : ℕ) : Function.Bijective (splitMap (R := R) p) := by
  refine ⟨?_, fun b => ⟨recover p b, right_inverse p b⟩⟩
  intro a b e
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have t := triangular p a b n ih
    rw [e] at t
    exact sub_right_inj.mp t

theorem natural (p : ℕ) {S : Type} [CommRing S] (f : R →+* S) (a : ℕ → R) :
    f ∘ splitMap p a = splitMap p (f ∘ a) := by
  have hm (s : ℕ → Prop) : PowerSeries.map f (unitSeries (part s a)) =
      unitSeries (part s (f ∘ a)) := by
    ext i
    rw [coeff_map]
    cases i with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ i => by_cases h : s i <;> simp [part,h]
  funext n
  unfold Function.comp splitMap
  rw [formula, formula]
  simp only [map_add, map_sum, map_mul, ← coeff_map, map_pow, hm]
  have t (s : ℕ → Prop) (i : ℕ) : f (part s a i) = part s (f ∘ a) i := by
    by_cases h : s i <;> simp [part,h]
  simp only [t, Function.comp_def]

open MvPolynomial in
theorem split_bijective (p : ℕ) : Function.Bijective (splitHom p) := by
  let x : ℕ → Poly p := MvPolynomial.X
  let f := splitHom p
  let g : Poly p →ₐ[ZMod p] Poly p := aeval (recover p x)
  have hf : f ∘ x = splitMap p x := by
    funext n
    simp [x, f, splitHom]
  have hg : g ∘ x = recover p x := by
    funext n
    simp [x,g]
  have hgf : g.comp f = AlgHom.id _ _ := by
    apply algHom_ext
    intro n
    change g ((f ∘ x) n) = x n
    rw [hf]
    exact congrFun ((natural p g.toRingHom x).trans
      ((congrArg (splitMap p) hg).trans (right_inverse p x))) n
  have hfg : f.comp g = AlgHom.id _ _ := by
    apply algHom_ext
    intro n
    change (f ∘ (g ∘ x)) n = x n
    rw [hg]
    apply congrFun _ n
    apply (bijective_points p).1
    exact (natural p f.toRingHom (recover p x)).symm.trans (by
      rw [right_inverse]; exact hf)
  exact (AlgEquiv.ofAlgHom f g hfg hgf).bijective

theorem splitting : ThomComoduleSpec.splitting :=
  fun p _ => ⟨split_bijective p, fun _ _ => bijective_points p⟩


theorem strict_compose (b d : ℕ → R) :
    strict (compose b d) = (strict b).subst (strict d) := by
  ext n
  match n with
  | 0 =>
    rw [coeff_zero_eq_constantCoeff, strict_zero]
    exact (constantCoeff_subst_eq_zero (strict_zero d) (strict b) (strict_zero b)).symm
  | 1 =>
    rw [strict_succ, coeff_zero_eq_constantCoeff, unit_zero,
      coeff_subst' (substOK d), finsum_eq_single _ 1]
    · simp [strict_succ, coeff_zero_eq_constantCoeff]
    · intro i hi
      by_cases e : i = 0
      · simp [e, coeff_zero_eq_constantCoeff]
      simp [strict, mul_pow, coeff_mul_X_pow', show ¬ i ≤ 1 by omega]
  | n+2 => rw [strict_succ, unit_succ]; rfl

theorem compose_assoc (a b d : ℕ → R) :
    compose (compose a b) d = compose a (compose b d) := by
  funext n
  unfold compose
  change coeff (n+2) ((strict (compose a b)).subst (strict d)) =
    coeff (n+2) ((strict a).subst (strict (compose b d)))
  rw [strict_compose, strict_compose, subst_comp_subst_apply (substOK b) (substOK d)]

variable {p : ℕ}

theorem support_power {a : ℕ → R} (ha : additive p a) {n : ℕ}
    (h : coeff n (strict a) ≠ 0) : ∃ k : ℕ, n = p^k := by
  match n with
  | 0 => simp [coeff_zero_eq_constantCoeff] at h
  | 1 => exact ⟨0, by simp⟩
  | i+2 =>
    rw [strict_succ, unit_succ] at h
    obtain ⟨j,hj⟩ := show special p i from by_contra fun hn => h (ha i hn)
    exact ⟨j+1,hj⟩

variable [CharP R p]

theorem additive_compose (hp : p.Prime) {a d : ℕ → R}
    (ha : additive p a) (hd : additive p d) : additive p (compose a d) := by
  let : Fact p.Prime := ⟨hp⟩
  intro i hi
  unfold compose
  rw [coeff_subst' (substOK d)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro n
  by_cases e : coeff n (strict a) = 0
  · rw [e,zero_smul]
  obtain ⟨k,rfl⟩ := support_power ha e
  rw [← map_iterateFrobenius_expand p hp.ne_zero, coeff_map, coeff_expand]
  split
  · rename_i h
    have hz : coeff ((i+2)/p^k) (strict d) = 0 := by
      by_contra hn
      obtain ⟨l,hl⟩ := support_power hd hn
      have he := Nat.mul_div_cancel' h
      rw [hl, ← pow_add] at he
      cases he' : k+l with
      | zero => rw [he', pow_zero] at he; omega
      | succ j => exact hi ⟨j,he.symm.trans (by rw [he'])⟩
    rw [hz,map_zero,smul_zero]
  · rw [map_zero,smul_zero]

theorem milnor (hp : p.Prime) {a : ℕ → R} (ha : additive p a) (d : ℕ → R) (k : ℕ) :
    coord p (compose a d) k =
      ∑ j ∈ Finset.range (k+1), coord p d (k-j) ^ (p^j) * coord p a j := by
  let : Fact p.Prime := ⟨hp⟩
  unfold coord
  rw [strict_compose, coeff_subst' (substOK d), finsum_eq_sum_of_support_subset _
    (s := (Finset.range (k+1)).image (fun j => p^j))]
  · rw [Finset.sum_image (pow_right_strictMono₀ hp.one_lt).injective.injOn]
    apply Finset.sum_congr rfl
    intro j hj
    have h : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [← map_iterateFrobenius_expand p hp.ne_zero, coeff_map, coeff_expand,
      ite_eq_left ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mpr h),
      show p^k / p^j = p^(k-j) from by
        exact Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _) (Nat.pow_sub_mul_pow p h).symm,
      iterateFrobenius_def, smul_eq_mul, mul_comm]
  · intro n hn
    change coeff n (strict a) • coeff (p^k) (strict d ^ n) ≠ 0 at hn
    obtain ⟨j,rfl⟩ := support_power ha (show coeff n (strict a) ≠ 0 by
      intro e; exact hn (by rw [e, zero_smul]))
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), rfl⟩
    by_contra h
    apply hn
    rw [← map_iterateFrobenius_expand p hp.ne_zero, coeff_map,
      coeff_expand_of_not_dvd _ _ _ (mt (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h),
      map_zero, smul_zero]

omit [CharP R p] in
theorem coord_congr (a b : ℕ → R) (hp : p.Prime)
    (h : ∀ i, special p i → a i = b i) (k : ℕ) : coord p a k = coord p b k := by
  unfold coord
  cases k with
  | zero => rw [pow_zero, show (1:ℕ) = 0+1 by rfl, strict_succ, strict_succ, coeff_zero_eq_constantCoeff, unit_zero,unit_zero]
  | succ j =>
    have hl := hp.two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)
    obtain ⟨i, he⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_comm] at he
    rw [he, strict_succ, strict_succ, unit_succ, unit_succ, h i ⟨j,he.symm⟩]

theorem equivariance : ThomComoduleSpec.equivariance := by
  classical
  intro p hp R _ _ a d hd
  let b := part (special p) a
  have hb : additive p b := by intro i hi; simp [b,part,hi]
  have he := additive_compose hp hb hd
  have hc (i : ℕ) (hi : ¬ special p i) : action p a d i = a i := by
    change part _ a i + compose b d i = _
    simp [he i hi, part, hi]
  have hs (i : ℕ) (hi : special p i) : action p a d i = compose b d i := by
    change part _ a i + compose b d i = _
    simp [part,hi]
  refine ⟨?_,hc,?_⟩
  · have h₁ : part (special p) (action p a d) = compose b d := by
      funext i
      by_cases e : special p i
      · simp [part,e,hs i e]
      · simp [part,e,he i e]
    have h₂ : part (fun i => ¬special p i) (action p a d) =
        part (fun i => ¬special p i) a := by
      funext i
      by_cases e : special p i <;> simp [part,e,hc]
    unfold splitMap
    rw [h₁,h₂,compose_assoc]
  · intro k
    rw [coord_congr _ _ hp hs, milnor hp hb]
    apply Finset.sum_congr rfl
    intro i _
    rw [coord_congr b a hp (by intro n hn; simp [b,part,hn])]


theorem graded : ThomComoduleSpec.graded := by
  intro p R _ r a
  have hm (s : ℕ → Prop) (i : ℕ) : part s (scale r a) i = r^(i+1) * part s a i := by
    by_cases e : s i <;> simp [part, e, scale]
  have hu (s : ℕ → Prop) : unitSeries (part s (scale r a)) =
      rescale r (unitSeries (part s a)) := by
    ext i
    rw [coeff_rescale]
    cases i with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ i => rw [unit_succ, unit_succ,hm]
  funext n
  change compose _ _ n = r^(n+1) * compose _ _ n
  rw [formula,formula,hu,mul_add,mul_add,Finset.mul_sum,hm,hm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [hm,← map_pow,coeff_rescale, mul_mul_mul_comm, ← pow_add,
    show i+1+(n-i) = n+1 by have := Finset.mem_range.mp hi; omega]

private theorem decomposable (p : ℕ) (a : ℕ → Poly p)
    (ha : ∀ i, a i ∈ augmentation p) (n : ℕ) :
    splitMap p a n - a n ∈ augmentation p ^ 2 := by
  classical
  let f := (MvPolynomial.constantCoeff : Poly p →+* ZMod p)
  have h (s : ℕ → Prop) (i : ℕ) : f (part s a i) = 0 := by
    have e : f (a i) = 0 := RingHom.mem_ker.mp (ha i)
    by_cases t : s i <;> simp [part,t,e]
  have hu : PowerSeries.map f (unitSeries (part (special p) a)) = 1 := by
    ext i
    rw [coeff_map]
    cases i with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ i => simp [h,coeff_one]
  have hs : part (fun i => ¬special p i) a n + part (special p) a n = a n := by
    by_cases e : special p n <;> simp [part,e]
  unfold splitMap
  rw [formula,hs,add_sub_cancel_left,sq]
  apply Submodule.sum_mem
  intro i hi
  apply Ideal.mul_mem_mul
  · exact RingHom.mem_ker.mpr (h _ i)
  · apply RingHom.mem_ker.mpr
    rw [← coeff_map, map_pow, hu,one_pow, coeff_one, ite_eq_right]
    exact Nat.ne_of_gt (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))

theorem residues : ThomComoduleSpec.residues := by
  intro p
  let e := AlgEquiv.ofBijective (splitHom p) (split_bijective p)
  refine ⟨e,rfl,?_⟩
  let x : ℕ → Poly p := MvPolynomial.X
  have hx (i : ℕ) : x i ∈ augmentation p :=
    RingHom.mem_ker.mpr (MvPolynomial.constantCoeff_X _ i)
  have he : e ∘ x = splitMap p x := by
    funext i
    change splitHom p (MvPolynomial.X i) = _
    simp [splitHom,x]
  have h : splitMap p (e.symm ∘ x) = x := by
    rw [← show e.symm.toAlgHom.toRingHom ∘ splitMap p x = splitMap p (e.symm ∘ x)
      from natural p e.symm.toAlgHom.toRingHom x, ← he]
    funext i
    exact e.symm_apply_apply _
  have hy (i : ℕ) : (e.symm ∘ x) i ∈ augmentation p := by
    let f := (MvPolynomial.constantCoeff : Poly p →+* ZMod p)
    apply RingHom.mem_ker.mpr
    have h₁ := natural p f (e.symm ∘ x)
    rw [h] at h₁
    have hz : f ∘ x = 0 := by funext j; exact RingHom.mem_ker.mp (hx j)
    have ht : splitMap p (0 : ℕ → ZMod p) = 0 := by
      funext j
      simp [splitMap,formula,part]
    rw [hz] at h₁
    exact congrFun ((bijective_points p).1 (h₁.symm.trans ht.symm)) i
  intro i
  constructor
  · change (e ∘ x) i - x i ∈ _
    rw [he]
    exact decomposable p x hx i
  · have t := decomposable p _ hy i
    rw [h] at t
    simpa [x] using (augmentation p ^ 2).neg_mem t


section Cobar
open Finset
variable (p : ℕ) [CharP R p]
local notation "M" => milnorMul (R := R) p

theorem milnor_assoc (hp : p.Prime) (x y z : ℕ → R) :
    M (M x y) z = M x (M y z) := by
  let : Fact p.Prime := ⟨hp⟩
  funext n
  simp only [milnorMul, ← iterateFrobenius_def p, map_sum, map_mul, sum_mul, mul_sum]
  simp only [iterateFrobenius_def]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1 + a.2,a.1⟩) (fun b _ => ⟨b.2,b.1-b.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_range] at *
    omega
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_range] at *
    omega
  · rintro ⟨i,j⟩ h
    simp
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma,mem_range] at h
    dsimp
    rw [Nat.add_sub_of_le (by omega : j ≤ i)]
  · rintro ⟨i,j⟩ h
    dsimp
    rw [Nat.add_sub_cancel_left, Nat.sub_sub, ← pow_mul, ← pow_add, Nat.add_comm j i,
      mul_assoc]

omit [CharP R p] in
theorem solve_eq (x t : ℕ → R) (n : ℕ) :
    solve p x t n = t n - ∑ j ∈ range n, x (n-j) ^ (p^j) * solve p x t j := by
  rw [solve]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [dite_eq_left (mem_range.mp hi)]

omit [CharP R p] in
theorem mul_solve (x t : ℕ → R) (hx : x 0 = 1) : M x (solve p x t) = t := by
  funext n
  rw [milnorMul, sum_range_succ, Nat.sub_self,hx,one_pow,one_mul]
  rw [add_comm]; exact sub_eq_iff_eq_add.mp (solve_eq p x t n).symm |>.symm

omit [CharP R p] in
theorem mul_injective (x : ℕ → R) (hx : x 0 = 1) : Function.Injective (M x) := by
  intro y z h
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := congrFun h n
    simp only [milnorMul, sum_range_succ, Nat.sub_self,hx,one_pow,one_mul] at e
    have hs : ∑ i ∈ range n, x (n-i) ^ (p^i) * y i =
        ∑ i ∈ range n, x (n-i) ^ (p^i) * z i := by
      apply sum_congr rfl
      intro i hi
      rw [ih i (mem_range.mp hi)]
    rw [hs] at e
    exact add_left_cancel e

omit [CharP R p] in
theorem milnor_zero (x y : ℕ → R) (hx : x 0 = 1) (hy : y 0 = 1) :
    M x y 0 = 1 := by simp [milnorMul,hx,hy]

omit [CharP R p] in
theorem milnor_unit (hp : p.Prime) (y : ℕ → R) : M (first 1) y = y := by
  funext n
  rw [milnorMul, sum_range_succ]
  have h : ∑ j ∈ range n, first (1:R) (n-j) ^ (p^j) * y j = 0 := by
    apply sum_eq_zero
    intro j hj
    have hn := Nat.sub_pos_of_lt (mem_range.mp hj)
    simp [first,hn.ne',zero_pow (pow_ne_zero j hp.ne_zero)]
  rw [h]; simp [first]

omit [CharP R p] in
theorem milnor_add (x y z : ℕ → R) : M x (y+z) = M x y + M x z := by
  funext n
  simp [milnorMul,mul_add,sum_add_distrib]

omit [CharP R p] in
theorem inverse_residue (hp : p.Prime) (z : ℕ → R) (_hz : z 0 = 1)
    (I : Ideal R) (hi : ∀ i, 0 < i → z i ∈ I)
    (n : ℕ) (hn : 0 < n) : solve p z (first 1) n + z n ∈ I ^ 2 := by
  let w := solve p z (first 1)
  have hw : w 0 = 1 := by unfold w; rw [solve_eq]; simp [first]
  have hm (j : ℕ) (hj : 0 < j) : w j ∈ I := by
    unfold w
    rw [solve_eq, first, ite_eq_right hj.ne',zero_sub]
    apply I.neg_mem
    apply Submodule.sum_mem
    intro i h
    exact I.mul_mem_right _ (I.pow_mem_of_mem (hi _ (Nat.sub_pos_of_lt (mem_range.mp h)))
      _ (pow_pos hp.pos _))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [solve_eq, first, ite_eq_right (Nat.succ_ne_zero _), zero_sub, sum_range_succ']
  change -( (∑ j ∈ range k, z (k+1-(j+1)) ^ (p^(j+1)) * w (j+1)) +
    z (k+1-0) ^ (p^0) * w 0) + z (k+1) ∈ I ^ 2
  rw [hw,pow_zero,pow_one,mul_one,Nat.sub_zero, neg_add,add_assoc,neg_add_cancel,
    add_zero,sq]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro i h
  apply Ideal.mul_mem_mul _ (hm _ (Nat.succ_pos _))
  exact I.pow_mem_of_mem (hi _ (Nat.sub_pos_of_lt (Nat.succ_lt_succ (mem_range.mp h))))
    _ (pow_pos hp.pos _)

theorem comparison : ThomComoduleSpec.comparison := by
  intro p hp R _ _
  dsimp only
  refine ⟨?_,?_,?_,inverse_residue p hp⟩
  · intro x y z t u hx hy hz
    unfold cycle
    have hyz := milnor_zero p y z hy hz
    have hxyz := milnor_zero p x _ hx hyz
    rw [milnor_assoc p hp]
    apply mul_injective p _ hxyz
    rw [mul_solve p _ _ hxyz, milnor_add, mul_solve p _ _ hxyz,
      milnor_assoc p hp, mul_solve p _ _ hyz]
  · intro t
    rw [cycle, milnor_unit p hp]
    have h := mul_solve p (first 1) t (by simp [first])
    rwa [milnor_unit p hp] at h
  · intro z hz r
    rw [cycle, milnor_unit p hp]
    apply mul_injective p _ hz
    rw [mul_solve p _ _ hz]
    funext i
    change first r i = ∑ j ∈ range (i+1), z (i-j) ^ (p^j) * (solve p z (first 1) j * r)
    simp only [← mul_assoc, ← sum_mul]
    change first r i = milnorMul p z (solve p z (first 1)) i * r
    rw [mul_solve p _ _ hz]
    by_cases h : i = 0 <;> simp [first,h]

end Cobar

theorem atTwo : ThomComoduleSpec.atTwo := by
  intro R _ _ x y hy
  dsimp only
  constructor
  · funext n
    change frobenius R 2 (milnorMul 2 x y n) = _
    simp only [milnorMul, map_sum, map_mul, map_pow, frobenius_def]
  · funext n
    simp only [milnorMul, Pi.add_apply]
    rw [Finset.sum_range_succ', add_comm]
    simp only [hy, Nat.add_sub_add_right,Nat.sub_zero,pow_zero,pow_one,mul_one, pow_succ' (2:ℕ),pow_mul]

open MvPolynomial in
theorem eval_split (p : ℕ) [Algebra (ZMod p) R] (a : ℕ → R) (f : Poly p) :
    aeval a (splitHom p f) = aeval (splitMap p a) f := by
  have h : (aeval a).comp (splitHom p) = aeval (splitMap p a) := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,splitHom,aeval_X]
    have e : (aeval a : Poly p →ₐ[ZMod p] R).toRingHom ∘ MvPolynomial.X = a := by
      funext j; exact aeval_X _ _
    exact congrFun ((natural p (aeval a : Poly p →ₐ[ZMod p] R).toRingHom MvPolynomial.X).trans
      (congrArg (splitMap p) e)) i
  exact DFunLike.congr_fun h f

open MvPolynomial in
theorem eval_part (p : ℕ) [Algebra (ZMod p) R] (s : ℕ → Prop) (a : ℕ → R) (f : Poly p) :
    aeval a ((aeval (part s MvPolynomial.X) : Poly p →ₐ[ZMod p] Poly p) f) = aeval (part s a) f := by
  have h : (aeval a).comp (aeval (part s MvPolynomial.X) : Poly p →ₐ[ZMod p] Poly p) =
      aeval (part s a) := by
    apply algHom_ext
    intro i
    by_cases e : s i <;> simp [part,e]
  exact DFunLike.congr_fun h f

theorem compose_zero (a : ℕ → R) : compose a 0 = a := by
  have h : unitSeries (0 : ℕ → R) = 1 := by
    ext n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ n => simp [coeff_one]
  have he : strict (0 : ℕ → R) = X := by rw [strict,h,one_mul]
  funext i
  rw [compose,he,X_subst,strict_succ,unit_succ]

open MvPolynomial in
theorem coinvariants : ThomComoduleSpec.coinvariants := by
  classical
  intro p hp f
  let s := fun i => ¬special p i
  constructor
  · intro h
    let x : ℕ → Poly p := MvPolynomial.X
    have h₁ : part s (part s x) = part s x := by
      funext i; by_cases e : s i <;> simp [part,e]
    have h₂ : part (special p) (part s x) = 0 := by
      funext i; by_cases e : special p i <;> simp [s,part,e]
    rw [eval_split]
    change aeval (compose (part s (part s x)) (part (special p) (part s x))) f =
      aeval (compose (part s x) (part (special p) x)) f
    rw [h₁,h₂,compose_zero]
    exact (h (Poly p) _ _ (by intro i hi; simp [part,hi])).symm
  · intro h R _ _ b d hd
    let : Fact p.Prime := ⟨hp⟩
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact Subsingleton.elim _ _
    let : CharP R p := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) R) p hp.ne_zero
    obtain ⟨a,rfl⟩ := (bijective_points p).surjective b
    have he (v : ℕ → R) : aeval (part s v) (splitHom p f) = aeval v (splitHom p f) :=
      (eval_part p s v _).symm.trans (congrArg (aeval v) h)
    obtain ⟨e,hi,_⟩ := equivariance p hp R a d hd
    have ht : part s (action p a d) = part s a := by
      funext i; by_cases t : special p i <;> simp [s,part,t,hi]
    rw [e,← eval_split,← eval_split,← he (action p a d),ht,he]

end IndexGeometry.TOP05.ThomComodule

noncomputable section
namespace IndexGeometry.TOP05.ThomComodule
open ThomComoduleSpec CategoryTheory HomologicalComplex ThomHomologySpec ThomLevels
open P202Specs.SingularChains P202Specs.UniversalCoefficientsHomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (p : ℕ)
def reduceWords {ι : Type} : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ZMod p) :=
  Finsupp.mapRange.linearMap (modMap p)

theorem words_surj {ι : Type} : Function.Surjective (reduceWords (ι := ι) p) :=
  Finsupp.mapRange_surjective (modMap p) (map_zero _) ZMod.intCast_surjective

theorem words_exact {ι : Type} (x : ι →₀ ℤ) :
    reduceWords p x = 0 ↔ ∃ y, (p : ℤ) • y = x := by
  constructor
  · intro h
    refine ⟨x.mapRange (fun a => a / (p : ℤ)) (by simp),?_⟩
    ext i
    have hi : (x i : ZMod p) = 0 := DFunLike.congr_fun h i
    rw [Finsupp.smul_apply,Finsupp.mapRange_apply,smul_eq_mul]
    exact Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi)
  · rintro ⟨y,rfl⟩
    ext i
    change (((((p : ℤ) • y) i : ℤ)) : ZMod p) = 0
    simp [Finsupp.smul_apply]

private abbrev K (X : TopCat.{0}) := complex ℤ ℤ X

private def seq (X : TopCat.{0}) : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk ((p : ℤ) • 𝟙 (K X)) (coefficientMap ℤ ℤ (modMap p) X) (by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (words_exact p (ι := Simplex X i) ((p : ℤ) • x)).mpr ⟨x,rfl⟩)

private theorem sexact (hp : p.Prime) (X : TopCat.{0}) : (seq p X).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  refine @ShortComplex.ShortExact.mk _ _ _ _ ?_ ?_ ?_
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro x hx
    exact (words_exact p (ι := Simplex X i) x).mp hx
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro x y h
    change (p : ℤ) • (x : Simplex X i →₀ ℤ) = (p : ℤ) • y at h
    exact smul_right_injective (Simplex X i →₀ ℤ) (Int.natCast_ne_zero.mpr hp.ne_zero) h
  · apply (ModuleCat.epi_iff_surjective _).mpr
    exact words_surj p (ι := Simplex X i)

private theorem mul_map (X : TopCat.{0}) (n : ℕ) :
    homologyMap (seq p X).f n = (p : ℤ) • 𝟙 ((K X).homology n) := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n
  change F.map ((p : ℤ) • 𝟙 (K X)) = (p : ℤ) • 𝟙 (F.obj (K X))
  rw [Functor.map_zsmul,F.map_id]

private def toNat (A : Type) [AddCommGroup A] (X : TopCat.{0}) (n : ℕ) :
    ((ordinaryComplex ℤ A X).homology (n : ℤ)) ≃ₗ[ℤ] (complex ℤ A X).homology n :=
  ((complex ℤ A X).extendHomologyIso (degreeEmbedding 0)
    (j := n) (j' := (n : ℤ)) (zero_add _)).toLinearEquiv

private theorem toNat_reduce (X : TopCat.{0}) (n : ℕ) (x : HZ X n) :
    toNat (ZMod p) X n (reduce p X n x) =
      homologyMap (seq p X).g n (toNat ℤ X n x) := by
  exact ConcreteCategory.congr_hom (extendHomologyIso_hom_naturality
    (coefficientMap ℤ ℤ (modMap p) X) (degreeEmbedding 0)
    (j := n) (j' := (n : ℤ)) (zero_add _)) x

theorem reduction : ThomComoduleSpec.reduction := by
  intro p hp X n
  have hs := sexact p hp X
  have hm (i : ℕ) (x : (K X).homology i) :
      homologyMap (seq p X).f i x = (p : ℤ) • x := by rw [mul_map]; rfl
  constructor
  · intro x
    rw [← (toNat (ZMod p) X (n+1)).map_eq_zero_iff, toNat_reduce]
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hs.homology_exact₂ (n+1))
        (toNat ℤ X (n+1) x) hx
      refine ⟨(toNat ℤ X (n+1)).symm y, (toNat ℤ X (n+1)).injective ?_⟩
      rw [map_zsmul, LinearEquiv.apply_symm_apply, ← hm]
      exact hy
    · rintro ⟨y,rfl⟩
      rw [map_zsmul, ← hm]
      have e : homologyMap (seq p X).f (n+1) ≫ homologyMap (seq p X).g (n+1) = 0 := by
        rw [← homologyMap_comp, ShortComplex.zero, homologyMap_zero]
      exact ConcreteCategory.congr_hom e (toNat ℤ X (n+1) y)
  · intro ht x
    let z := toNat (ZMod p) X (n+1) x
    have rel : (ComplexShape.down ℕ).Rel (n+1) n := rfl
    have hz : hs.δ (n+1) n rel z = 0 := by
      apply (toNat ℤ X n).symm.injective
      rw [map_zero]
      apply ht
      have e : (p : ℤ) • (hs.δ (n+1) n rel z : (K X).homology n) = 0 := by
        rw [← hm]
        exact ConcreteCategory.congr_hom (hs.δ_comp (n+1) n rel) z
      exact (map_zsmul (toNat ℤ X n).symm (p : ℤ) _).symm.trans
        ((congrArg (toNat ℤ X n).symm e).trans (map_zero _))
    obtain ⟨y,hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hs.homology_exact₃ (n+1) n rel) z hz
    refine ⟨(toNat ℤ X (n+1)).symm y, (toNat (ZMod p) X (n+1)).injective ?_⟩
    rw [toNat_reduce,LinearEquiv.apply_symm_apply]
    exact hy

section
variable {U V U' V' : Type} [AddCommGroup U] [AddCommGroup V]
  [AddCommGroup U'] [AddCommGroup V']
  [Module ℤ U] [Module ℤ V] [Module ℤ U'] [Module ℤ V']

private def quotientAt (q : U →ₗ[ℤ] V) : Prop :=
  Function.Surjective q ∧ ∀ x, q x = 0 ↔ ∃ y, (p : ℤ) • y = x

private theorem descend {q : U →ₗ[ℤ] V} {q' : U' →ₗ[ℤ] V'}
    (h : quotientAt p q) (h' : quotientAt p q') (f : U →ₗ[ℤ] U') :
    ∃ g : V →ₗ[ℤ] V', (∀ x, g (q x) = q' (f x)) ∧
      (Function.Bijective f → Function.Bijective g) := by
  have le : LinearMap.ker q ≤ LinearMap.ker (q'.comp f) := by
    intro x hx
    obtain ⟨y,rfl⟩ := (h.2 x).mp hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, map_zsmul]
    exact (h'.2 _).mpr ⟨_,rfl⟩
  let g := q.liftOfSurjective h.1 ⟨q'.comp f,le⟩
  have eq (x : U) : g (q x) = q' (f x) := by simp [g]
  refine ⟨g,eq, fun hf => ⟨?_,?_⟩⟩
  · apply (injective_iff_map_eq_zero g).mpr
    intro z hz
    obtain ⟨x,rfl⟩ := h.1 z
    rw [eq] at hz
    obtain ⟨y,hy⟩ := (h'.2 _).mp hz
    obtain ⟨a,rfl⟩ := hf.2 y
    exact (h.2 _).mpr ⟨a,hf.1 (by rw [map_zsmul,hy])⟩
  · intro z
    obtain ⟨y,rfl⟩ := h'.1 z
    obtain ⟨x,rfl⟩ := hf.2 y
    exact ⟨q x,eq x⟩

end

private theorem qwords {ι : Type} : quotientAt p (reduceWords p (ι := ι)) :=
  ⟨words_surj p, words_exact p⟩

private theorem rsingle {ι : Type} (a : ι) :
    reduceWords p (Finsupp.single a 1) = Finsupp.single a 1 := by
  simp [reduceWords, Finsupp.mapRange.linearMap,modMap]

private theorem qeven (hp : p.Prime) (X : TopCat.{0})
    (odd : ∀ i, Subsingleton (HZ X (2*i+1))) (n : ℕ) (hn : 0 < n) :
    quotientAt p (reduce p X (2*n)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [show 2 * (m+1) = 2*m+1+1 by omega]
  have h := reduction p hp X (2*m+1)
  exact ⟨h.2 (fun _ _ => (odd m).elim ..),h.1⟩

private theorem qodd (hp : p.Prime) (X : TopCat.{0})
    (odd : ∀ i, Subsingleton (HZ X (2*i+1))) (n : ℕ)
    {ι : Type} (b : Module.Basis ι ℤ (HZ X (2*n))) :
    Subsingleton (HP p X (2*n+1)) := by
  have ht : ∀ y : HZ X (2*n), (p : ℤ) • y = 0 → y = 0 := by
    intro y hy
    apply b.repr.injective
    apply smul_right_injective (ι →₀ ℤ) (Int.natCast_ne_zero.mpr hp.ne_zero)
    dsimp only
    rw [← map_zsmul,hy,map_zero,smul_zero]
  let := odd n
  exact ((reduction p hp X (2*n)).2 ht).subsingleton

theorem modThom : ThomComoduleSpec.modThom := by
  obtain ⟨_,_,x,hx,h⟩ := ThomHomology.calculation
  refine ⟨x,hx,?_⟩
  intro A R ha hb hc hd c
  obtain ⟨b,hg,hm,hl⟩ := h A R ha hb hc hd c
  refine ⟨b,hg,hm,?_⟩
  intro p hp
  have q (r k : ℕ) (hr : 0 < r) : quotientAt p (red p A r k) :=
    qeven p hp _ (hl r hr).1 _ (Nat.add_pos_left hr k)
  constructor
  · intro r k hr
    obtain ⟨g,e,hg'⟩ := descend p (q r k hr) (qwords p) (b r k hr).repr.toLinearMap
    refine ⟨LinearEquiv.ofBijective g (hg' (b r k hr).repr.bijective), e, ?_,
      (q r k hr).1, qodd p hp _ (hl r hr).1 _ (b r k hr)⟩
    intro a
    change g _ = _
    rw [e, LinearEquiv.coe_coe, Module.Basis.repr_self,rsingle]
  · intro d hs
    obtain ⟨e,g,hf,ι,he,hi,ht,hprod⟩ :=
      ThomHomology.spectrum A R ha hb hc hd c x b hx hg hm d hs
    choose j hj using fun r k hr => descend p (q r k hr) (qwords p) (ι r k hr)
    refine ⟨e,g,hf,j,?_,fun r k hr hk => (hj r k hr).2 (hi r k hr hk),?_,?_⟩
    · intro r k hr a
      rw [(hj r k hr).1,he,rsingle]
    · intro r k hr
      obtain ⟨f,hh,_,hcomm⟩ := ht r k hr
      obtain ⟨fp,hfp,_⟩ := descend p (q r k hr) (q (r+1) k (Nat.succ_pos _)) f
      refine ⟨f,fp,hh,hfp,?_⟩
      intro y
      obtain ⟨v,rfl⟩ := (q r k hr).1 y
      rw [hfp,(hj _ _ _).1,(hj _ _ _).1,hcomm]
    · intro r s k l hr hs' a v
      obtain ⟨w,z,hw,hz,hι⟩ := hprod r s k l hr hs' a v
      refine ⟨w,z,hw,hz,?_⟩
      rw [(hj _ _ _).1,hι,rsingle]

end IndexGeometry.TOP05.ThomComodule

noncomputable section
namespace IndexGeometry.TOP05.ThomComodule
open ThomComoduleSpec MilnorSpec

private def orderedList (m : ℕ →₀ ℕ) := m.toMultiset.sort (· ≤ ·)

private lemma ordered_powers (m : ℕ →₀ ℕ) : powersOf (orderedList m) = m := by
  rw [powersOf,orderedList,Multiset.sort_eq,Finsupp.toMultiset_toFinsupp]

private lemma powers_ordered {l : List ℕ} (h : l.Pairwise (· ≤ ·)) :
    orderedList (powersOf l) = l := by
  apply List.Perm.eq_of_pairwise' (Multiset.pairwise_sort ..) h
  rw [← Multiset.coe_eq_coe, Multiset.sort_eq, powersOf,
    Multiset.toFinsupp_toMultiset]

private lemma degree_powers (d : ℕ → ℕ) (l : List ℕ) :
    degreeSum d (powersOf l) = (l.map d).sum := by
  rw [degreeSum, powersOf, Multiset.toFinsupp_toMultiset, Multiset.map_coe, Multiset.sum_coe]

private lemma degree_encode (p : ℕ) (a : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)) :
    degreeSum (xiDeg p) (encodePowers p a).1 + degreeSum (tauDeg p) (encodePowers p a).2 =
    degreeSum (fun i => 2*(p^i-1)) a.1 +
      degreeSum (if p = 2 then xiDeg 2 else tauDeg p) a.2 := by
  by_cases h : p = 2
  · subst p
    have e : (fun i : ℕ => 2*(2^i-1)) = fun i => xiDeg 2 i + xiDeg 2 i := by
      funext i
      simp [xiDeg,two_mul]
    rw [e]
    simp only [encodePowers,ite_true,degreeSum,map_add,Multiset.map_add,Multiset.sum_add,
      Multiset.sum_map_add,map_zero,Multiset.map_zero,Multiset.sum_zero,add_zero]
  · have he : xiDeg p = fun i => 2*(p^i-1) := by funext i; simp [xiDeg,h]
    simp [encodePowers,h,he]

private lemma encode_inj {p d : ℕ} {a b : SplitIndex p d}
    (h : encodePowers p a.val = encodePowers p b.val) : a = b := by
  apply Subtype.ext
  by_cases hp : p = 2
  · have he (i : ℕ) := DFunLike.congr_fun (congrArg Prod.fst h) i
    simp [encodePowers,hp] at he
    apply Prod.ext <;> ext i <;> have := he i <;> have ha := a.property.2.1 i <;>
      have hb := b.property.2.1 i <;> omega
  · simpa [encodePowers,hp] using h

private lemma build_index (p d : ℕ) (a : SplitIndex p d) :
    ∃ b : Index p d, (powersOf b.val.1,powersOf b.val.2) = encodePowers p a.val := by
  let z := encodePowers p a.val
  have h₁ : z.1 0 = 0 := by
    by_cases hp : p = 2
    · simp [z,encodePowers,hp,a.property.1,a.property.2.2.1 hp]
    · simp [z,encodePowers,hp,a.property.1]
  have h₂ : ∀ i, z.2 i ≤ 1 := by
    by_cases hp : p = 2
    · simp [z,encodePowers,hp]
    · simpa [z,encodePowers,hp] using a.property.2.1
  refine ⟨⟨(orderedList z.1, orderedList z.2),?_,Multiset.pairwise_sort ..,?_,?_,?_⟩,?_⟩
  · intro i hi
    apply Nat.pos_of_ne_zero
    rintro rfl
    have h : Multiset.count 0 ((orderedList z.1 : List ℕ) : Multiset ℕ) = 0 := by
      rw [orderedList,Multiset.sort_eq,Finsupp.count_toMultiset,h₁]
    exact Multiset.count_eq_zero.mp h hi
  · have hn : (orderedList z.2).Nodup := by
      change ((orderedList z.2 : List ℕ) : Multiset ℕ).Nodup
      rw [orderedList,Multiset.sort_eq,Multiset.nodup_iff_count_le_one]
      simpa using h₂
    have hl : (orderedList z.2).Pairwise (· ≤ ·) := Multiset.pairwise_sort ..
    exact (hl.and hn).imp fun h => lt_of_le_of_ne h.1 h.2
  · intro h
    simp [orderedList,z,encodePowers,h]
  · dsimp only
    rw [← degree_powers,← degree_powers,ordered_powers,ordered_powers]
    exact (degree_encode p _).trans a.property.2.2.2
  · dsimp only
    rw [ordered_powers,ordered_powers]

private lemma decode_index (p d : ℕ) (b : Index p d) :
    ∃ a : SplitIndex p d, (powersOf b.val.1,powersOf b.val.2) = encodePowers p a.val := by
  let m := powersOf b.val.1
  let t := powersOf b.val.2
  have h₁ : m 0 = 0 := by
    change Multiset.count 0 (b.val.1 : Multiset ℕ) = 0
    apply Multiset.count_eq_zero.mpr
    intro h
    exact (Nat.lt_irrefl 0) (b.property.1 0 h)
  have h₂ : ∀ i, t i ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp (show (b.val.2 : Multiset ℕ).Nodup from
      b.property.2.2.1.nodup)
  have deg (a : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)) (e : (m,t) = encodePowers p a) :
      degreeSum (fun i => 2*(p^i-1)) a.1 +
        degreeSum (if p = 2 then xiDeg 2 else tauDeg p) a.2 = d := by
    rw [← degree_encode, ← e]
    simpa only [m,t,degree_powers] using b.property.2.2.2.2
  by_cases hp : p = 2
  · let x := m.mapRange (fun i => i / 2) (by decide)
    let y := m.mapRange (fun i => i % 2) (by decide)
    have he : (m,t) = encodePowers p (x,y) := by
      rw [encodePowers,ite_eq_left hp]
      apply Prod.ext
      · ext i
        simp only [x,y,Finsupp.add_apply,Finsupp.mapRange_apply]
        omega
      · simp [t,powersOf,b.property.2.2.2.1 hp]
    refine ⟨⟨(x,y),?_,?_,?_,deg _ he⟩,he⟩
    · simp [x,h₁]
    · intro i; exact Nat.le_of_lt_succ (Nat.mod_lt (m i) (by decide : 0 < 2))
    · intro _; simp [y,h₁]
  · have he : (m,t) = encodePowers p (m,t) := by simp [encodePowers,hp]
    exact ⟨⟨(m,t),h₁,h₂,fun h => (hp h).elim,deg _ he⟩, he⟩

private lemma powers_inj {p d : ℕ} {b c : Index p d}
    (e : (powersOf b.val.1,powersOf b.val.2) = (powersOf c.val.1,powersOf c.val.2)) :
    b = c := by
  have h (b : Index p d) : b.val.2.Pairwise (· ≤ ·) :=
    b.property.2.2.1.imp fun e => le_of_lt e
  apply Subtype.ext
  apply Prod.ext
  · rw [← powers_ordered b.property.2.1,← powers_ordered c.property.2.1,(Prod.mk.inj e).1]
  · rw [← powers_ordered (h b),← powers_ordered (h c),(Prod.mk.inj e).2]

theorem milnorIndices : ThomComoduleSpec.milnorIndices := by
  intro p d
  choose f hf using build_index p d
  have hb : Function.Bijective f := by
    constructor
    · intro a b h
      apply encode_inj
      rw [← hf,← hf,h]
    · intro b
      obtain ⟨a,ha⟩ := decode_index p d b
      exact ⟨a,powers_inj ((hf a).trans ha.symm)⟩
  exact ⟨Equiv.ofBijective f hb,hf⟩

end IndexGeometry.TOP05.ThomComodule

noncomputable section
namespace IndexGeometry.TOP05.ThomComodule
open ThomComoduleSpec
variable {R : Type} [CommRing R] (p : ℕ) (x : ℕ → R)

theorem odd_matrix_apply (hx : x 0 = 1) (n : ℕ) :
    oddMatrix p x (oddBasis R n) =
      (∑ j ∈ Finset.range n, x (n-j) ^ (p^j) • oddBasis R j) + oddBasis R n := by
  unfold oddMatrix oddBasis
  rw [Finsupp.linearCombination_single,one_smul,Finset.sum_range_succ,Nat.sub_self,
    hx,one_pow,one_smul]

private def invOdd (n : ℕ) : V R :=
  oddBasis R n - ∑ j ∈ Finset.range n,
    x (n-j) ^ (p^j) • (if _h : j < n then invOdd j else 0)
termination_by n

private lemma invOdd_eq (n : ℕ) :
    invOdd p x n = oddBasis R n -
      ∑ j ∈ Finset.range n, x (n-j) ^ (p^j) • invOdd p x j := by
  rw [invOdd]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [dite_eq_left (Finset.mem_range.mp hj)]

private lemma onOddBasis (f : V R →ₗ[R] V R)
    (h : ∀ i, f (oddBasis R i) = oddBasis R i) : f = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro i r
  have e : Finsupp.single i r = r • oddBasis R i := by
    rw [oddBasis, Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [e,map_smul,h]
  rfl

private theorem oddInverse (hx : x 0 = 1) :
    ∃ g : V R →ₗ[R] V R, (oddMatrix p x).comp g = LinearMap.id ∧
      g.comp (oddMatrix p x) = LinearMap.id := by
  let g := Finsupp.linearCombination R (invOdd p x)
  have hg (i : ℕ) : g (oddBasis R i) = invOdd p x i := by
    unfold g; rw [oddBasis,Finsupp.linearCombination_single,one_smul]
  refine ⟨g,onOddBasis _ ?_,onOddBasis _ ?_⟩
  · intro i
    rw [LinearMap.comp_apply,hg]
    induction i using Nat.strong_induction_on with
    | h n ih =>
      rw [invOdd_eq,map_sub,odd_matrix_apply p x hx,map_sum]
      have e : ∑ j ∈ Finset.range n,
          oddMatrix p x (x (n-j) ^ (p^j) • invOdd p x j) =
          ∑ j ∈ Finset.range n, x (n-j) ^ (p^j) • oddBasis R j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [map_smul,ih j (Finset.mem_range.mp hj)]
      rw [e,add_sub_cancel_left]
  · intro i
    rw [LinearMap.comp_apply,odd_matrix_apply p x hx,map_add,map_sum,hg,invOdd_eq]
    simp only [map_smul,hg,add_sub_cancel]

private theorem exterior_zero (a : ExteriorAlgebra R (V R)) :
    ExteriorAlgebra.map (0 : V R →ₗ[R] V R) a =
      algebraMap R _ (ExteriorAlgebra.algebraMapInv a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι x => simp [ExteriorAlgebra.algebraMapInv]
  | mul a b ha hb => rw [map_mul,ha,hb,map_mul,map_mul]
  | add a b ha hb => rw [map_add,ha,hb,map_add,map_add]

theorem exterior : ThomComoduleSpec.exterior := by
  intro p R _ x hx
  obtain ⟨g,hg,hg'⟩ := oddInverse p x hx
  let f := oddMatrix p x
  have he : Function.Bijective (ExteriorAlgebra.map f) :=
    (AlgEquiv.ofAlgHom (ExteriorAlgebra.map f) (ExteriorAlgebra.map g)
      (by rw [ExteriorAlgebra.map_comp_map,hg,ExteriorAlgebra.map_id])
      (by rw [ExteriorAlgebra.map_comp_map,hg',ExteriorAlgebra.map_id])).bijective
  refine ⟨⟨Function.LeftInverse.injective (g := g) (fun a => DFunLike.congr_fun hg' a),fun a => ⟨g a,DFunLike.congr_fun hg a⟩⟩,he,?_,?_⟩
  · unfold exteriorCoaction
    rw [ExteriorAlgebra.map_comp_map,ExteriorAlgebra.map_comp_map]
    rfl
  · intro a
    constructor
    · intro h
      let s := LinearMap.snd R (V R) (V R)
      have e : ((ExteriorAlgebra.map s).comp (exteriorCoaction f)) a =
          ((ExteriorAlgebra.map s).comp (ExteriorAlgebra.map (LinearMap.inl R (V R) (V R)))) a :=
        congrArg (ExteriorAlgebra.map s) h
      unfold exteriorCoaction at e
      rw [ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map] at e
      change ExteriorAlgebra.map f a = ExteriorAlgebra.map (0 : V R →ₗ[R] V R) a at e
      refine ⟨ExteriorAlgebra.algebraMapInv a, he.1 ?_⟩
      rw [e,exterior_zero,AlgHom.commutes]
    · rintro ⟨r,rfl⟩
      rw [AlgHom.commutes,AlgHom.commutes]

end IndexGeometry.TOP05.ThomComodule

noncomputable section
namespace IndexGeometry.TOP05.ThomComodule
open ThomComoduleSpec ThomHomologySpec
set_option backward.isDefEq.respectTransparency false

def wordPolynomial (p k : ℕ) : (Word k →₀ ZMod p) ≃ₗ[ℤ] homogeneous p k :=
  (MvPolynomial.basisRestrictSupport (ZMod p) {m | weight m = k}).repr.symm.restrictScalars ℤ

theorem wordPolynomial_single (p k : ℕ) (a : Word k) :
    (wordPolynomial p k (Finsupp.single a 1)).val = MvPolynomial.monomial a.val 1 :=
  congrArg AddMonoidAlgebra.ofCoeff (Finsupp.supportedEquivFinsupp_symm_single
    (R := ZMod p) {m | weight m = k} a (1 : ZMod p))

theorem polynomialThom : ThomComoduleSpec.polynomialThom := by
  intro p A R c b h d hd
  obtain ⟨e,g,hf,ι,ha,hb,hc,hm⟩ := h.2 d hd
  let j := fun r k hr => (wordPolynomial p k).toLinearMap.comp (ι r k hr)
  have he (r k : ℕ) (hr : 0 < r) (a : Mono r k) :
      (j r k hr (red p A r k (b r k hr a))).val = MvPolynomial.monomial a.val 1 := by
    unfold j
    rw [LinearMap.comp_apply,ha,LinearEquiv.coe_coe,
      wordPolynomial_single]
  refine ⟨e,g,hf,j,he,fun r k hr hk =>
    (wordPolynomial p k).bijective.comp (hb r k hr hk),?_,?_⟩
  · intro r k hr
    obtain ⟨f,fp,ht,hp,heq⟩ := hc r k hr
    exact ⟨f,fp,ht,hp,fun y => congrArg (wordPolynomial p k) (heq y)⟩
  · intro r s k l hr hs a v
    obtain ⟨w,z,hw,hz,hι⟩ := hm r s k l hr hs a v
    refine ⟨z,hz,?_⟩
    rw [he,he,MvPolynomial.monomial_mul_monomial,one_mul,← hw]
    unfold j
    rw [LinearMap.comp_apply,hι,LinearEquiv.coe_coe,wordPolynomial_single]

end IndexGeometry.TOP05.ThomComodule

noncomputable section
namespace IndexGeometry.TOP05.ThomComodule
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.UniversalCoefficientsCohomology
open OddPowerSpec ThomHomologySpec ThomLevels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private def absIso (X : TopCat.{0}) (n : ℕ) :
    HZ X n ≃ₗ[ℤ] (Chains.integralChains (absPair X)).homology (n : ℤ) := by
  let : IsEmpty (absPair X).sub := ⟨fun x => x.property⟩
  let := P202.Homology.emptySubspace_projection_isIso ℤ ℤ (absPair X)
  exact (homologyMapIso (asIso (projection (ordinaryFunctor ℤ ℤ) (absPair X))) (n : ℤ)).toLinearEquiv

private lemma evalIso (p : ℕ) (X : TopCat.{0}) (n : ℕ) [Module.Free ℤ (HZ X n)] :
    Function.Bijective (evaluation ℤ (ZMod p) (Chains.integralChains (absPair X))
      ((n+1 : ℕ) : ℤ)) := by
  let C := Chains.integralChains (absPair X)
  let j := previousDegree (n+1)
  have : Module.Free ℤ (C.homology j) := Module.Free.of_equiv (absIso X n)
  let P := AlgebraicExt.resolutionFamily ℤ (C.homology j)
  have : Subsingleton (actualExt ℤ (ZMod p) C j) :=
    P103.Ch11.VanishingAndFlatness.ext_projective ℤ (C.homology j) (ZMod p)
      Module.Projective.of_free P.val P.property 0
  obtain ⟨α,_,_,ex,surj,_⟩ :=
    (P202.UniversalCoefficientsCohomology.all_degrees ℤ (ZMod p)).2 (absPair X) (n+1)
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,surj⟩
  intro a ha
  obtain ⟨b,rfl⟩ := (ex a).mp ha
  rw [show b = 0 from Subsingleton.elim _ _,map_zero]

theorem odd_coh (p : ℕ) (X : TopCat.{0}) (n : ℕ) [Module.Free ℤ (HZ X n)]
    [Subsingleton (HZ X (n+1))] : Subsingleton (Coh p (absPair X) (n+1)) := by
  have := (absIso X (n+1)).symm.injective.subsingleton
  have e := (evalIso p X n).injective
  refine ⟨fun a b => e ?_⟩
  ext y
  rw [show y = 0 from Subsingleton.elim ..,map_zero,map_zero]

open UniversalHomologySpec ThomComoduleSpec
private def topLetter (p k : ℕ) := if p = 2 then 2*p^k else p^k

private lemma line_succ (p k : ℕ) :
    lineWord p (k+1) = topLetter p k :: lineWord p k := by
  by_cases e : p = 2 <;> simp [lineWord,MilnorSpec.tower,topLetter,e]

private lemma line_lb {p : ℕ} (hp : p.Prime) (k i : ℕ)
    (ha : admissible p (i :: lineWord p k)) (hi : i ≠ 0) (hi' : p = 2 → i ≠ 1) :
    topLetter p k ≤ i := by
  rw [admissible,ite_eq_right hi] at ha
  cases k with
  | zero =>
    by_cases e : p = 2
    · simp [topLetter,e]; exact by have := hi' e; omega
    · simp [topLetter,e]; omega
  | succ k =>
    have h : topLetter p k ≠ 0 := by
      unfold topLetter
      split <;> simp [hp.ne_zero]
    rw [line_succ,follows,ite_eq_right h] at ha
    have e : topLetter p (k+1) = p * topLetter p k := by
      unfold topLetter
      split <;> rw [pow_succ']; ring
    rw [e]
    exact ha.1

private lemma line_deg {p : ℕ} (hp : p.Prime) (k : ℕ) :
    degree p 2 (lineWord p k) = 2*p^k := by
  induction k with
  | zero => simp [lineWord,MilnorSpec.tower,degree,UniversalHomologySpec.weight]
  | succ k ih =>
    rw [line_succ, degree,UniversalHomologySpec.weight,add_left_comm,
      ← degree,ih,topLetter,shift]
    by_cases e : p = 2
    · subst p; simp [pow_succ]; ring
    · simp only [ite_eq_right e,ite_eq_right (pow_ne_zero k hp.ne_zero)]
      rw [pow_succ, Nat.mul_sub, mul_one]
      have := Nat.mul_le_mul_left (2*p^k) hp.one_lt.le
      rw [mul_one] at this
      rw [← mul_assoc 2 (p^k) p]
      omega

private lemma noCast {p i j : ℕ} {X : Pair.{0}} (h : i = j) {x : Coh p X i}
    (hx : ProductSpec.regrade h x ≠ 0) : x ≠ 0 := by subst j; exact hx

private lemma line_only {p : ℕ} (hp : p.Prime) {X : Pair.{0}} (a : Letters p X)
    (hz : ∀ i n, a i n 0 = 0)
    (hu : ∀ k i (x : Coh p X (2*p^k)), (p = 2 → i ≠ 0) → a i _ x ≠ 0 →
      i ≠ 0 ∧ (p = 2 → i ≠ 1) ∧ i ≤ topLetter p k) : supportedOnLine a := by
  intro x w ha h
  induction w with
  | nil => exact ⟨0, by simp [lineWord,MilnorSpec.tower], by simp [degree,UniversalHomologySpec.weight]⟩
  | cons i w ih =>
    rw [onLine] at h
    have hh := noCast _ h
    have hw : onLine a x w ≠ 0 := by
      intro e
      rw [e,hz] at hh
      exact hh rfl
    obtain ⟨k,rfl,hd⟩ := ih ha.2 hw
    have limit (d : ℕ) (he : d = 2*p^k) (y : Coh p X d) (hy : a i d y ≠ 0) :
        i = topLetter p k := by
      subst d
      obtain ⟨hi,hi',hle⟩ := hu k i y (by
        intro hp2 hi0
        have hbad := ha.1
        rw [ite_eq_left hi0] at hbad
        exact hbad.1 hp2) hy
      exact le_antisymm hle (line_lb hp k i ha hi hi')
    have eq : i :: lineWord p k = lineWord p (k+1) := by
      rw [limit _ hd _ hh,line_succ]
    exact ⟨k+1,eq,eq.symm ▸ line_deg hp (k+1)⟩

private lemma sq_support {X : Pair.{0}}
    (ho : ∀ i, Subsingleton (Coh 2 X (2*(i+1)+1))) (S : SteenrodSpec.Squares) :
    supportedOnLine (squareLetters S X) := by
  apply line_only (by decide)
  · intro i n; rw [squareLetters,map_zero,map_zero,map_zero]
  intro k i x h hne
  refine ⟨h rfl,?_,?_⟩
  · intro _ hi
    subst i
    have e : Subsingleton (Coh 2 X (2*2^k+1)) := by
      have hp : 0 < 2^k := pow_pos (by decide) _
      simpa only [Nat.sub_add_cancel hp] using ho (2^k-1)
    exact hne (e.elim ..)
  · change i ≤ 2*2^k
    by_contra! he
    exact hne (by rw [squareLetters,S.laws.relative_unstable X _ i he,LinearMap.zero_apply,map_zero])

private lemma pw_support {p : ℕ} (hp : p.Prime) (h : p ≠ 2) {X : Pair.{0}}
    (ho : ∀ i, Subsingleton (Coh p X (2*(i+1)+1)))
    (P : Powers.{0} p) (B : Beta.{0} p) (hP : Laws P) :
    supportedOnLine (powerLetters h P B X) := by
  apply line_only hp
  · intro i n
    unfold powerLetters
    have z {j l : ℕ} (e : j=l) : ProductSpec.regrade (P := X) (C := ZMod p) e 0 = 0 := by subst l; rfl
    split <;> rw [map_zero,z]
  intro k i x _ hne
  have hi : i ≠ 0 := by
    rintro rfl
    have e : Subsingleton (Coh p X (2*p^k+1)) := by
      have hl : 0 < p^k := pow_pos hp.pos _
      simpa only [Nat.sub_add_cancel hl] using ho (p^k-1)
    rw [powerLetters,dite_eq_left rfl] at hne
    exact noCast _ hne (e.elim ..)
  refine ⟨hi,fun he => (h he).elim,?_⟩
  rw [topLetter,ite_eq_right h]
  by_contra! hi'
  rw [powerLetters,dite_eq_right hi] at hne
  exact noCast _ hne (by rw [hP.2.2.1 X _ _ (by omega),LinearMap.zero_apply])

theorem lineSupport : ThomComoduleSpec.lineSupport := by
  intro A R ha hb hc hd c
  obtain ⟨_,_,_,_,h⟩ := ThomHomology.calculation
  obtain ⟨b,_,_,hl⟩ := h A R ha hb hc hd c
  have ho (p i : ℕ) : Subsingleton (Coh p (absPair (T A 1)) (2*(i+1)+1)) := by
    have : Module.Free ℤ (HZ (T A 1) (2*(i+1))) := by
      rw [Nat.add_comm i 1]
      exact Module.Free.of_basis (b 1 i (by decide))
    let := (hl 1 (by decide)).1 (i+1)
    exact odd_coh p (T A 1) (2*(i+1))
  exact ⟨ho,sq_support (ho 2),fun p hp h => pw_support hp h (ho p)⟩

end IndexGeometry.TOP05.ThomComodule

noncomputable section
namespace IndexGeometry.TOP05.ThomComodule
open CategoryTheory CategoryTheory.Limits HomologicalComplex P202Specs.RelativeSingularChains
open JointGeometry.Spectra.Specs OddPowerSpec SmashSpec OrdinarySpec ThomComoduleSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private lemma pt_split (X : BasedSpace.{0}) :
    ∃ j : Chains.integralChains (pt X) ⟶ sing.obj X.space,
      j ≫ projection sing (pt X) = 𝟙 _ := by
  let r : X.space ⟶ (pt X).sub := TopCat.ofHom ⟨fun _ => ⟨X.point,rfl⟩,continuous_const⟩
  have hr : (pt X).inclusion ≫ r = 𝟙 _ := by
    ext u
    exact (show u.val = X.point from u.property).symm
  let i := inclusion sing (pt X)
  have h : i ≫ sing.map r = 𝟙 _ := by unfold i P202Specs.RelativeSingularChains.inclusion; rw [← sing.map_comp,hr,sing.map_id]
  have hz : i ≫ (𝟙 _ - sing.map r ≫ i) = 0 := by
    rw [Preadditive.comp_sub,Category.comp_id,← Category.assoc,h,Category.id_comp,sub_self]
  refine ⟨cokernel.desc i _ hz,?_⟩
  apply (cancel_epi (cokernel.π i)).mp
  change cokernel.π i ≫ cokernel.desc i _ hz ≫ cokernel.π i = _
  rw [cokernel.π_desc_assoc,Preadditive.sub_comp,Category.id_comp,Category.assoc,
    cokernel.condition,Limits.comp_zero,sub_zero,Category.comp_id]

private lemma pt_sub (p : ℕ) (X : BasedSpace.{0}) (n : ℕ)
    (h : Subsingleton (Coh p (absPair X.space) n)) :
    Subsingleton (Coh p (pt X) n) := by
  let F := (contra (ZMod p)) ⋙ HomologicalComplex.homologyFunctor
    (ModuleCat ℤ) (ComplexShape.up ℤ) (n : ℤ)
  let π := projection sing (absPair X.space)
  let : IsEmpty (absPair X.space).sub := ⟨fun x => x.property⟩
  let : IsIso π := P202.Homology.emptySubspace_projection_isIso ℤ ℤ _
  have hsub : Subsingleton (F.obj (Opposite.op (Chains.integralChains (absPair X.space)))) := h
  have ht : Subsingleton (F.obj (Opposite.op (sing.obj X.space))) :=
    (ConcreteCategory.bijective_of_isIso (F.map (inv π).op)).1.subsingleton
  obtain ⟨j,hj⟩ := pt_split X
  have hin : Function.Injective (F.map (projection sing (pt X)).op) := by
    apply Function.LeftInverse.injective (g := F.map j.op)
    intro a
    exact ConcreteCategory.congr_hom (show F.map (projection sing (pt X)).op ≫ F.map j.op =
      𝟙 _ by rw [← F.map_comp,← op_comp,hj,op_id,F.map_id]) a
  exact hin.subsingleton

end IndexGeometry.TOP05.ThomComodule

noncomputable section
namespace IndexGeometry.TOP05.ThomComodule
open ThomComoduleSpec OddPowerSpec UniversalHomologySpec SmashSpec
open P202Specs.RelativeSingularChains JointGeometry.Spectra.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem top_pos {p : ℕ} (hp : p.Prime) (k : ℕ) : topLetter p k ≠ 0 := by
  unfold topLetter
  split <;> simp [hp.ne_zero]

private theorem line_adm {p : ℕ} (hp : p.Prime) (k : ℕ) : admissible p (lineWord p k) := by
  induction k with
  | zero => simp [lineWord,MilnorSpec.tower,admissible]
  | succ k ih =>
    rw [line_succ,admissible,ite_eq_right (top_pos hp k)]
    refine ⟨?_,ih⟩
    cases k with
    | zero => simp [lineWord,MilnorSpec.tower,follows]
    | succ k =>
      rw [line_succ,follows,ite_eq_right (top_pos hp k)]
      exact le_of_eq (by unfold topLetter; split <;> rw [pow_succ']; ring)

private lemma regrade_heq {p i j : ℕ} {X : Pair.{0}} (e : i=j) (x : Coh p X i) :
    HEq (ProductSpec.regrade e x) x := by subst j; rfl

private theorem line_action {p : ℕ} (hp : p.Prime) {X : Pair.{0}}
    (a : Letters p X) (ha : supportedOnLine a) (c : Cups p X) (hc : IsCup c)
    (h : ∀ k (x : Coh p X (2*p^k)),
      HEq (a (topLetter p k) _ x) (iterateCup c x (p-1))) :
    towerAction a := by
  refine ⟨ha,c,hc,fun k => ⟨line_adm hp k,line_deg hp k,fun x => ?_⟩⟩
  rw [line_succ,onLine]
  refine (regrade_heq _ _).trans ?_
  have step (d : ℕ) (e : d = 2*p^k) (y : Coh p X d) :
      HEq (a (topLetter p k) d y) (iterateCup c (ProductSpec.regrade e y) (p-1)) := by
    subst d; exact h k y
  exact step _ _ _

private lemma iterate_two {X : Pair.{0}} (c : Cups 2 X) {n : ℕ} (x : Coh 2 X n) :
    HEq (iterateCup c x 1) (c n n x x) := by
  rw [iterateCup,iterateCup]
  refine (regrade_heq _ _).trans ?_
  have e (m : ℕ) (h : n = m) : HEq (c m n (ProductSpec.regrade h x) x) (c n n x x) := by
    subst m; rfl
  exact e _ _

theorem rankOneOperations : ThomComoduleSpec.rankOneOperations := by
  intro A R ha hb hc hd coord
  let Y := A.level 1
  let X := pt Y
  have ho (p i : ℕ) : Subsingleton (Coh p X (2*(i+1)+1)) :=
    pt_sub p Y _ ((lineSupport A R ha hb hc hd coord).1 p i)
  constructor
  · intro S
    have cup := OddPower.cups_spec 2 X
    apply line_action (by decide) _ (sq_support (ho 2) S) _ cup
    intro k x
    exact (heq_of_eq (UniversalSquareStep.square_top S (X := Y) cup x)).trans
      (iterate_two _ x).symm
  · intro p hp h P B hP
    obtain ⟨c,hc',ht,_⟩ := hP.2.2.2.2.2.1 X
    apply line_action hp _ (pw_support hp h (ho p) P B hP) c hc'
    intro k x
    rw [topLetter,ite_eq_right h,powerLetters,dite_eq_right (pow_ne_zero k hp.ne_zero)]
    exact (regrade_heq _ _).trans ((heq_of_eq (ht (p^k) x)).trans (regrade_heq _ _))

end IndexGeometry.TOP05.ThomComodule
noncomputable section
namespace IndexGeometry.TOP05.ThomComodule
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open JointGeometry.Spectra.Specs OddPowerSpec SmashSpec OrdinarySpec ThomComoduleSpec
open P202Specs.SingularChains P202Specs.CupProduct ProductSpec UniversalHomologySpec
open scoped DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open P202Specs.CohomologyPairs
variable {p n m : ℕ} {Y : BasedSpace.{0}}
private def matchesClass (a : HStar ℤ Y.space) (x : Coh p (pt Y) n) : Prop :=
  ∃ (s : (ordinaryCochains ℤ ℤ Y.space).cycles (n : ℤ))
    (t : (RC (pt Y) (ZMod p)).cycles (n : ℤ)),
    DirectSum.of _ n ((ordinaryCochains ℤ ℤ Y.space).homologyπ _ s) = a ∧
    rClass (pt Y) _ n t = x ∧
    rVal (pt Y) _ n t = (modMap p).comp (cocycleValue ℤ Y.space n s)

variable {a b : HStar ℤ Y.space} {x : Coh p (pt Y) n} {y : Coh p (pt Y) m}
  {c : Cups p (pt Y)} (μ : NaturalCohomologyRing.{0,0} ℤ)
private lemma matches_shift (e : n = m) (ha : matchesClass a x) :
    matchesClass a (ProductSpec.regrade e x) := by subst m; exact ha



private lemma matches_mul (hc : IsCup c) (ha : matchesClass a x) (hb : matchesClass b y) :
    letI := (μ.ring Y.space).gradedRing; matchesClass (a*b) (c n m x y) := by
  let := (μ.ring Y.space).gradedRing
  obtain ⟨s,t,rfl,rfl,ht⟩ := ha
  obtain ⟨u,v,rfl,rfl,hv⟩ := hb
  obtain ⟨w,hw,hw'⟩ := (μ.ring Y.space).represents n m s u
  obtain ⟨z,hz,hz'⟩ := hc n m t v
  refine ⟨w,z,?_,hz',?_⟩
  · rw [DirectSum.of_mul_of, (μ.ring Y.space).product_eq,hw']
  rw [hz,ht,hv,hw]
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ
    (P202Specs.SingularChains.Chains ℤ Y.space (n+m))).ext
  intro σ
  rw [Finsupp.coe_basisSingleOne, RelativeLaws.cup_single,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    P202.CupProduct.cup_single,one_mul]
  simp [modMap]

private lemma matches_iter (hc : IsCup c) (ha : matchesClass a x) (k : ℕ) :
    letI := (μ.ring Y.space).gradedRing
    matchesClass (a^(k+1)) (iterateCup c x k) := by
  let := (μ.ring Y.space).gradedRing
  induction k with
  | zero => rw [pow_one,iterateCup]; exact matches_shift _ ha
  | succ k ih =>
    rw [pow_succ,iterateCup]
    exact matches_shift _ (matches_mul μ hc ih ha)

private lemma matches_tower (hp : p.Prime) {l : Letters p (pt Y)} (hl : towerAction l)
    {u : Coh p (pt Y) 2} (ha : matchesClass a u) (k : ℕ) :
    letI := (μ.ring Y.space).gradedRing
    matchesClass (a^(p^k)) (onLine l u (lineWord p k)) := by
  let := (μ.ring Y.space).gradedRing
  obtain ⟨_,d,hd,H⟩ := hl
  induction k with
  | zero =>
    simp only [pow_zero,pow_one]
    rw [show lineWord p 0 = [] by simp [lineWord,MilnorSpec.tower]]
    exact ha
  | succ k ih =>
    obtain ⟨e,he⟩ := (H k).2
    have E : (p-1+1)*(2*p^k) = degree p 2 (lineWord p (k+1)) := by
      rw [(H (k+1)).2.choose,Nat.sub_add_cancel hp.pos,pow_succ]; ring
    have hh := matches_shift E (matches_iter μ hd (matches_shift e ih) (p-1))
    rw [show (a ^ p ^ k) ^ (p-1+1) = a ^ p ^ (k+1) by rw [Nat.sub_add_cancel hp.pos, ← pow_mul, ← pow_succ]] at hh
    have T : ∀ {i j : ℕ} (e : i = j) (v : Coh p (pt Y) i) (w : Coh p (pt Y) j),
        HEq w v → regrade e v = w := by
      intro i j e v w h; subst j; exact (eq_of_heq h).symm
    rwa [T E _ _ (he u)] at hh

open BocksteinSpec (valZ back)
open Bockstein (cl pullZ)
private lemma matches_start (p : ℕ) (Y : BasedSpace.{0}) (u : H ℤ Y.space 2) :
    ∃ v : Coh p (pt Y) 2, matchesClass (DirectSum.of _ 2 u) v := by
  let Q := pt Y
  let K := Chains.integralChains Q
  let π := projection sing Q
  have : Nonempty Q.sub := ⟨⟨Y.point,rfl⟩⟩
  have : Subsingleton Q.sub := ⟨fun a b => Subtype.ext
    ((show a.val = Y.point from a.property).trans (show b.val = Y.point from b.property).symm)⟩
  have h := P202.ComplexProjectiveRing.contractible_ordinaryCohomology_isZero Q.sub 2 (by decide)
  have hs := shortExact_of_degreewise_shortExact _ (Ordinary.pairs Q ℤ).2.choose
  have lift : ∃ w, back π ℤ (2 : ℕ) w = u := by
    apply (ShortComplex.moduleCat_exact_iff _).mp (hs.homology_exact₂ (2 : ℕ)) u
    exact @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero h) _ _
  obtain ⟨w,hw⟩ := lift
  obtain ⟨z,rfl⟩ := Bockstein.reps K ℤ (2 : ℕ) w
  rw [Bockstein.pull_cl] at hw
  obtain ⟨t,ht⟩ := Bockstein.makeZ (K := K) ((modMap p).comp (valZ K ℤ (2 : ℕ) z))
    (by rw [LinearMap.comp_assoc,Bockstein.closed,LinearMap.comp_zero])
  refine ⟨_,pullZ π ℤ _ z,t,congrArg (DirectSum.of _ 2) hw,rfl,?_⟩
  apply LinearMap.ext; intro σ
  let v := (ordinaryNonnegativeIso ℤ ℤ Y.space 2).inv σ
  change valZ K (ZMod p) (2 : ℕ) t (π.f _ v) =
    modMap p (valZ (sing.obj Y.space) ℤ _ (pullZ π ℤ _ z) v)
  rw [ht,Bockstein.pull_val]
  rfl

open ThomHomologySpec P202Specs.UniversalCoefficientsCohomology
private lemma matches_eval (ha : matchesClass a x) (z : HZ Y.space n) :
    lineEval x z = modMap p (ThomHomology.integrate z a) := by
  obtain ⟨s,t,rfl,rfl,ht⟩ := ha
  let K := sing.obj Y.space
  let π := projection sing (pt Y)
  let u := pullZ π (ZMod p) (n : ℤ) t
  have ht' : valZ K (ZMod p) n u = (modMap p).comp (valZ K ℤ n s) := by
    unfold u
    rw [Bockstein.pull_val]
    apply LinearMap.ext
    intro y
    obtain ⟨w,rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (ordinaryNonnegativeIso ℤ ℤ Y.space n).inv).2 y
    exact DFunLike.congr_fun ht w
  obtain ⟨v,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi (K.homologyπ (n : ℤ))) z
  erw [ThomHomology.integrate_of,P202.ComplexProjectiveRing.evaluation_homologyπ]
  change evaluation ℤ (ZMod p) K n
    (back π (ZMod p) n (cl _ _ _ t)) _ = _
  erw [Bockstein.pull_cl]
  let D := dualChain ℤ (ZMod p) K
  let u' := (D.sc n).moduleCatCyclesIso.hom u
  let v' := (K.sc n).moduleCatCyclesIso.hom v
  have hu := P202.UniversalCoefficientsCohomology.cycleClass_eq ℤ D n u'
  have hv := P202.UniversalCoefficientsCohomology.cycleClass_eq ℤ K n v'
  simp only [u',v',Iso.hom_inv_id_apply] at hu hv
  change evaluation ℤ (ZMod p) K n (D.homologyπ n u) (K.homologyπ n v) = _
  rw [← hu,← hv,P202.UniversalCoefficientsCohomology.evaluation_formula]
  have eu : u'.val = D.iCycles n u := congrArg (fun f => f u) (D.sc n).moduleCatCyclesIso_hom_i
  have ev : v'.val = K.iCycles n v := congrArg (fun f => f v) (K.sc n).moduleCatCyclesIso_hom_i
  rw [eu,ev]
  exact DFunLike.congr_fun ht' _

open ThomLevels ComplexProjectiveSpec
private lemma integrate_cast {X : TopCat.{0}} (e : n = m)
    (v : HZ X n) (w : HZ X m) (h : HEq v w) :
    ThomHomology.integrate v = ThomHomology.integrate w := by
  subst m
  rw [eq_of_heq h]

private lemma normalized (A : Utower) (R : ThomRingSpec.Ring A)
    (c : RankOneSpec.Coordinate A R) (x : H ℤ limitSpace 2)
    (b : Tables A) (hb : generators A R c x b) (i : ℕ) (t : ThomHomologySpec.Mono 1 i) :
    letI := (μ.ring (T A 1)).gradedRing
    let f := TopCat.isoOfHomeo (X := limitSpace) (Y := T A 1) c.h
    ThomHomology.integrate (b 1 i (by decide) t)
      ((DirectSum.of _ 2 (hPullback ℤ f.inv 2 x))^(i+1)) = 1 := by
  let := (μ.ring (T A 1)).gradedRing
  let := (μ.ring limitSpace).gradedRing
  let := (μ.ring (T A 1)).algebra
  let := (μ.ring limitSpace).algebra
  let f := TopCat.isoOfHomeo (X := limitSpace) (Y := T A 1) c.h
  obtain ⟨z,⟨v,hv,he⟩,t',_,ht⟩ := hb μ i
  have et : t = t' := (ThomHomology.oneWord_unique _ _).trans
    (ThomHomology.oneWord_unique _ _).symm
  subst t'
  let F := P202Specs.SingularChains.homologyFunctor ℤ ℤ (2*(i+1) : ℕ)
  have eg := integrate_cast (X := T A 1) (n := 2*(i+1)) (m := ThomHomologySpec.deg 1 i)
    (by unfold ThomHomologySpec.deg; omega) (F.map f.hom z) (b 1 i (by decide) t) ht
  change ThomHomology.integrate (b 1 i (by decide) t)
    ((DirectSum.of _ 2 (hPullback ℤ f.inv 2 x))^(i+1)) = 1
  rw [← eg,← μ.pullback_homogeneous,← map_pow,hv,ThomHomology.integrate_pull]
  have ei : F.map f.inv (F.map f.hom z) = z :=
    ConcreteCategory.congr_hom (show F.map f.hom ≫ F.map f.inv = 𝟙 _ by
      rw [← F.map_comp,f.hom_inv_id,F.map_id]) z
  erw [ei,ThomHomology.integrate_of]
  exact he

theorem linePairing : ThomComoduleSpec.linePairing := by
  intro p hp A R c x b hb
  obtain ⟨μ⟩ := Chern.integral.1
  let f := TopCat.isoOfHomeo (X := limitSpace) (Y := T A 1) c.h
  let := (μ.ring (T A 1)).gradedRing
  let a : HStar ℤ (T A 1) := DirectSum.of _ 2 (hPullback ℤ f.inv 2 x)
  obtain ⟨u,hu⟩ := matches_start p (A.level 1) (hPullback ℤ f.inv 2 x)
  refine ⟨u,fun i t => ?_⟩
  have eval (v : Coh p (pt (A.level 1)) (ThomHomologySpec.deg 1 i))
      (h : matchesClass (a^(i+1)) v) : lineEval v (b 1 i (by decide) t) = 1 := by
    rw [matches_eval h,normalized μ A R c x b hb i t]
    simp [modMap]
  constructor
  · intro d hd
    exact eval _ (matches_shift _ (matches_iter μ hd hu i))
  intro l hl w hw e
  constructor
  · intro k hk
    subst w
    have he := (hl.2.choose_spec.2 k).2.choose
    unfold ThomHomologySpec.deg at e
    have ek : i+1 = p^k := by omega
    apply eval
    rw [ek]
    exact matches_shift _ (matches_tower μ hp hl hu k)
  · intro h
    have hz : onLine l u w = 0 := by
      by_contra hne
      obtain ⟨k,hk,_⟩ := hl.1 u w hw hne
      exact h k hk
    have rz : ∀ {r s : ℕ} (e : r = s),
        regrade e (0 : Coh p (pt (A.level 1)) r) = 0 := by
      intro r s e; subst s; rfl
    simp only [hz,rz,lineEval,map_zero,LinearMap.zero_apply]

end IndexGeometry.TOP05.ThomComodule

noncomputable section
namespace IndexGeometry.TOP05.ThomComodule
open OddPowerSpec UniversalHomologySpec ThomHomologySpec ThomLevels SmashSpec ThomComoduleSpec
open MilnorConvolutionSpec OrdinarySpec P202Specs.RelativeSingularChains
open P202Specs.UniversalCoefficientsCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private lemma line_descend {p : ℕ} (hp : p.Prime) (A : Utower) (i : ℕ)
    (hs : Function.Surjective (red p A 1 i)) :
    ∃ ev : Coh p (pt (A.level 1)) (ThomHomologySpec.deg 1 i) →ₗ[ℤ] BP p A 1 i →ₗ[ℤ] ZMod p,
      ∀ v z, ev v (red p A 1 i z) = lineEval v z := by
  let Y := A.level 1
  let n := ThomHomologySpec.deg 1 i
  let f : Coh p (pt Y) n →ₗ[ℤ] B A 1 i →ₗ[ℤ] ZMod p :=
    (evaluation ℤ (ZMod p) (sing.obj Y.space) n).comp
      (BocksteinSpec.back (projection sing (pt Y)) (ZMod p) n).hom
  let q := red p A 1 i
  have hz (z : B A 1 i) : q z = 0 ↔ ∃ y, (p : ℤ) • y = z := by
    have H (d : ℕ) (hd : 0 < d) :
        ∀ z, reduce p Y.space d z = 0 ↔ ∃ y, (p : ℤ) • y = z := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      exact (reduction p hp _ j).1
    exact H n (by unfold n ThomHomologySpec.deg; omega) z
  have le (v) : LinearMap.ker q ≤ LinearMap.ker (f v) := by
    intro z h
    obtain ⟨y,rfl⟩ := (hz z).mp h
    rw [LinearMap.mem_ker,map_zsmul,zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
  let g := fun v => q.liftOfSurjective hs ⟨f v,le v⟩
  have E (v z) : g v (q z) = f v z := by simp [g]
  let G : Coh p (pt Y) n →+ (BP p A 1 i →ₗ[ℤ] ZMod p) := by
    refine ⟨⟨g,?_⟩,?_⟩
    · apply LinearMap.ext
      intro z
      obtain ⟨z,rfl⟩ := hs z
      change g 0 (q z) = 0
      rw [E,map_zero,LinearMap.zero_apply]
    · intro v w
      apply LinearMap.ext
      intro z
      obtain ⟨z,rfl⟩ := hs z
      change g (v+w) (q z) = g v (q z) + g w (q z)
      simp only [LinearMap.add_apply,E,map_add]
  refine ⟨⟨G,?_⟩,E⟩
  intro r v
  have H := @map_intCast_smul _ _ _ _ _ _ _ G ℤ ℤ _ _ (Coh p (pt Y) n).isModule (AddCommGroup.toIntModule _) r v
  simp only [Int.cast_id] at H
  exact H

private lemma tower_coeff {p : ℕ} (hp : p.Prime) (k : ℕ) :
    power p (delta p (MilnorSpec.tower p k)) (if p = 2 then 2 else 1) =
      delta p (lineWord p k) := by
  by_cases h : p = 2
  · subst p
    simpa [lineWord] using MilnorConvolution.frobeniusTower 2 hp k 1
  · simpa [lineWord,h] using MilnorConvolution.frobeniusTower p hp k 0

theorem lineMilnor : ThomComoduleSpec.lineMilnor := by
  intro p hp A R c x b hg hr
  obtain ⟨u,hu⟩ := linePairing p hp A R c x b hg
  choose ev hev using fun i =>
    line_descend hp A i (hr.1 1 i (by decide)).choose_spec.2.2.1
  refine ⟨u,ev,hev,?_⟩
  intro l hl i t w hw e
  dsimp only
  rw [hev]
  have H := (hu i t).2 l hl w hw e
  have E (k : ℕ) (h : w = lineWord p k) : i+1 = p^k := by
    have he := (hl.2.choose_spec.2 k).2.choose
    rw [← h,e] at he
    unfold ThomHomologySpec.deg at he
    omega
  constructor
  · intro k hk
    rw [tower_coeff hp,delta]
    split
    · exact H.1 _ (by assumption)
    · rename_i h
      apply H.2
      intro j hj
      have ej := (pow_right_strictMono₀ hp.one_lt).injective ((E j hj).symm.trans hk)
      exact h (ej ▸ hj)
  · intro h
    exact H.2 (fun k e => h k (E k e))

end IndexGeometry.TOP05.ThomComodule

noncomputable section
namespace IndexGeometry.TOP05.ThomComodule
open ThomComoduleSpec JointGeometry.Spectra.Specs OddPowerSpec SmashSpec ProductSpec
open OddProductTests (toStar forgetClass toStar_cast toStar_cup cupGrading)
open CategoryTheory HomologicalComplex OrdinarySpec P202Specs.RelativeSingularChains
open Finset.HasAntidiagonal
attribute [local instance] cupGrading
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {p : ℕ} {Y : BasedSpace.{0}} (e : ScalarSpec.Comparison.{0,0} (ZMod p))
  {d : Cups p (pt Y)}

private lemma forget_inj (Y : BasedSpace.{0}) (n : ℕ) :
    Function.Injective (forgetClass e (pt Y) n) := by
  obtain ⟨j,hj⟩ := pt_split Y
  let F := (contra (ZMod p)) ⋙ HomologicalComplex.homologyFunctor
    (ModuleCat ℤ) (ComplexShape.up ℤ) (n : ℤ)
  apply (e.abs Y.space).coh n |>.injective.comp
  apply Function.LeftInverse.injective (g := F.map j.op)
  intro v
  exact ConcreteCategory.congr_hom (show F.map (projection sing (pt Y)).op ≫ F.map j.op =
    𝟙 _ by rw [← F.map_comp,← op_comp,hj,op_id,F.map_id]) v

private lemma star_inj (Y : BasedSpace.{0}) (n : ℕ) :
    Function.Injective (toStar e (pt Y) n) :=
  (DirectSum.of_injective (β := P202Specs.CupProduct.H (ZMod p) Y.space) n).comp (forget_inj e Y n)

private lemma star_iter (hd : IsCup d) (u : Coh p (pt Y) 2) (k : ℕ) :
    toStar e (pt Y) _ (iterateCup d u k) = toStar e (pt Y) 2 u ^ (k+1) := by
  induction k with
  | zero => rw [iterateCup,toStar_cast,pow_one]
  | succ k ih => rw [iterateCup,toStar_cast,toStar_cup e hd,ih,pow_succ _ (k+1)]

private lemma two_terms {V : Type} [AddCommMonoid V] (r i : ℕ) (hr : 0 < r)
    (f : ℕ → ℕ → V) (h : ∀ a b, b ≠ 0 → b ≠ r → f a b = 0) :
    ∑ t ∈ antidiagonal (r*(i+1)), f t.1 t.2 =
      f (r*i+r) 0 + f (r*i) r := by
  rw [Nat.mul_succ]
  let s : Finset (ℕ × ℕ) := {(r*i+r,0),(r*i,r)}
  have hs : s ⊆ antidiagonal (r*i+r) := by
    intro t ht
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact mem_antidiagonal.mpr rfl
  rw [← Finset.sum_subset hs]
  · simp [s,hr.ne']
  intro t ht hn
  have H := mem_antidiagonal.mp ht
  rcases t with ⟨a,b⟩
  simp [s] at hn
  dsimp at H
  exact h a b (by omega) (by omega)

private lemma cartan_choose (hd : IsCup d) (u : Coh p (pt Y) 2)
    (r : ℕ) (hr : 0 < r)
    (F : ℕ → ∀ n, Coh p (pt Y) n → OddProductTests.Star p Y.space)
    (h0 : ∀ n v, F 0 n v = toStar e (pt Y) n v)
    (hr' : F r 2 u = toStar e (pt Y) 2 u ^ p)
    (hz : ∀ j, j ≠ 0 → j ≠ r → F j 2 u = 0)
    (hc : ∀ i n v, F i (n+2) (d n 2 v u) =
      ∑ t ∈ antidiagonal i, F t.1 n v * F t.2 2 u)
    (k i : ℕ) (hp : 0 < p) :
    F (r*i) _ (iterateCup d u k) =
      (k+1).choose i • toStar e (pt Y) 2 u ^ (k+i*(p-1)+1) := by
  have H {n m} (h : n = m) (v : Coh p (pt Y) n) (j : ℕ) :
      F j m (regrade h v) = F j n v := by subst m; rfl
  induction k generalizing i with
  | zero =>
    rw [iterateCup,H]
    match i with
    | 0 => simp [h0]
    | 1 => simp [hr',Nat.sub_add_cancel hp]
    | i+2 =>
      rw [hz _ (Nat.mul_pos hr (by omega)).ne' (by exact ne_of_gt (by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < i+2 by omega) hr)),
        Nat.choose_eq_zero_of_lt (by omega),zero_smul]
  | succ k ih =>
    cases i with
    | zero => simp [h0,star_iter e hd]
    | succ i =>
      rw [iterateCup,H,hc,two_terms r i hr
        (fun a b => F a _ (iterateCup d u k) * F b 2 u) (by
          intro a b hb hb'; rw [hz b hb hb',mul_zero])]
      rw [← Nat.mul_succ,ih,ih,h0,hr',smul_mul_assoc,smul_mul_assoc,
        ← pow_succ,← pow_add,Nat.choose_succ_succ (k+1) i,add_smul]
      rw [show k + (i+1)*(p-1) + 1 + 1 = k+1 + (i+1)*(p-1) + 1 by omega,
        show k + i*(p-1) + 1 + p = k+1 + (i+1)*(p-1) + 1 by rw [Nat.succ_mul]; omega]
      exact add_comm _ _

open MilnorProduct.Detection
private lemma sq_cartan (S : SteenrodSpec.Squares) {c : Cups 2 (pt Y)}
    (hc : IsCup c) (u : Coh 2 (pt Y) 2) (i n : ℕ) (v : Coh 2 (pt Y) n) :
    toStar S.M (pt Y) _ (sqRel S (pt Y) i _ (c n 2 v u)) =
      ∑ t ∈ antidiagonal i, toStar S.M (pt Y) _ (sqRel S (pt Y) t.1 n v) *
        toStar S.M (pt Y) _ (sqRel S (pt Y) t.2 2 u) := by
  have eq : sqRel S (pt Y) i _ (c n 2 v u) =
      ∑ t ∈ antidiagonal i, if h : t.1+t.2=i then
        regrade (by omega) (c _ _ (sqRel S (pt Y) t.1 n v) (sqRel S (pt Y) t.2 2 u)) else 0 := by
    apply forget_inj S.M Y _
    rw [sqForget,forgetCup S hc,S.internal,map_sum,← Finset.sum_attach (antidiagonal i)]
    apply Finset.sum_congr rfl
    intro t _
    rw [dite_eq_left (mem_antidiagonal.mp t.property),forgetGrade,forgetCup S hc,sqForget,sqForget]
  rw [eq,map_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [dite_eq_left (mem_antidiagonal.mp ht),toStar_cast,toStar_cup _ hc]

theorem powerAction : ThomComoduleSpec.powerAction := by
  intro A R ha hb hc hd C
  let X := pt (A.level 1)
  have odd (p i n : ℕ) (hn : n = 2*(i+1)+1) : Subsingleton (Coh p X n) := by
    subst n
    exact pt_sub p (A.level 1) _ ((lineSupport A R ha hb hc hd C).1 p i)
  constructor
  · intro S c h u k i
    refine ⟨?_,(odd 2 (k+i) _ (by simp [UniversalHomologySpec.shift]; omega)).elim ..⟩
    let F := fun j n (v : Coh 2 X n) => toStar S.M X _ (sqRel S X j n v)
    have h0 (n) (v : Coh 2 X n) : F 0 n v = toStar S.M X n v := by
      unfold F sqRel
      rw [S.laws.relative_zero]
      exact congrArg (toStar S.M X n) (((S.M.rel X).coh n).symm_apply_apply v)
    have h2 : F 2 2 u = toStar S.M X 2 u ^ 2 := by
      change toStar S.M X _ (UniversalSquareStep.square S 2 2 (A.level 1) u) = _
      rw [UniversalSquareStep.square_top S h,toStar_cup _ h,pow_two]
    have hz (j : ℕ) (hj : j ≠ 0) (hne : j ≠ 2) : F j 2 u = 0 := by
      by_cases e : j = 1
      · subst j
        unfold F
        rw [show sqRel S X 1 2 u = 0 from (odd 2 0 _ rfl).elim ..,map_zero]
      unfold F sqRel
      rw [S.laws.relative_unstable X _ _ (by omega),LinearMap.zero_apply,map_zero,map_zero]
    apply star_inj S.M (A.level 1) _
    rw [map_nsmul,toStar_cast,star_iter _ h]
    have H :=
      cartan_choose S.M h u 2 (by decide) F h0 h2 hz (sq_cartan S h u) k i (by decide)
    simp only [Nat.reduceSub,mul_one] at H
    exact H
  intro p hp P hP c h u k i
  refine ⟨?_,fun B => (odd p k _ (by omega)).elim ..⟩
  obtain ⟨E,_⟩ := ProductsCoefficients.scalarComparison.{0,0} OrdinaryProducts.comparison (ZMod p)
  obtain ⟨d,hd',ht,hc'⟩ := hP.2.2.2.2.2.1 X
  have eq := OddPower.cup_unique hd' h
  subst d
  let F := fun j n (v : Coh p X n) => toStar E X _ (P X j n v)
  have h0 (n) (v : Coh p X n) : F 0 n v = toStar E X n v := by
    unfold F
    exact (toStar_cast E (show deg p 0 n = n by simp [deg]) (P X 0 n v)).symm.trans
      (congrArg (toStar E X n) (hP.2.1 X n v))
  have h1 : F 1 2 u = toStar E X 2 u ^ p := by
    change toStar E X _ (P X 1 (2*1) u) = _
    rw [ht,toStar_cast,star_iter _ h,Nat.sub_add_cancel hp.pos]
  have hz (j : ℕ) (hj : j ≠ 0) (hne : j ≠ 1) : F j 2 u = 0 := by
    unfold F
    rw [hP.2.2.1 X j 2 (by omega),LinearMap.zero_apply,map_zero]
  have mul (i n) (v : Coh p X n) : F i (n+2) (c n 2 v u) =
      ∑ t ∈ antidiagonal i, F t.1 n v * F t.2 2 u := by
    unfold F
    rw [hc',map_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [dite_eq_left (mem_antidiagonal.mp ht),toStar_cast,toStar_cup _ h]
  apply star_inj E (A.level 1) _
  rw [map_nsmul,toStar_cast,star_iter _ h]
  simpa only [one_mul] using cartan_choose E h u 1 (by decide) F h0 h1 hz mul k i hp.pos
end IndexGeometry.TOP05.ThomComodule

noncomputable section
namespace IndexGeometry.TOP05.ThomComodule
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
open ThomComoduleSpec ThomLevels OddPowerSpec UniversalHomologySpec
open MilnorGradedModelSpec EMRepresentSpec MilnorSpec ModOperationsSpec
open TheoriesSpec OrdinarySpectrumSpec ExactSpec IndexGeometry.TOP05.Sequential
open P202Specs.RelativeSingularChains
open MilnorExpansionSpec MilnorDetectionSpec MilnorProductSpec
open Cohomology
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

/-- Use the same operations on pairs and on the universal classes. -/
inductive Operations : ∀ (p : ℕ), (∀ X : Pair.{0}, Letters p X) → (∀ n, Action p n) → Prop where
  | sq (S : SteenrodSpec.Squares) : Operations 2 (squareLetters S) (squares S)
  | odd {p : ℕ} (h : p ≠ 2) (P : Powers.{0} p) (B : Beta.{0} p)
      (hP : Laws P) (hB : IsBeta B) :
      Operations p (powerLetters h P B) (fun n => powers P B n h)

lemma operations_exist (p : ℕ) (hp : p.Prime) :
    ∃ a A, Operations p a A := by
  by_cases h : p = 2
  · subst p; exact ⟨_,_,.sq Steenrod.squares⟩
  have ho := hp.odd_of_ne_two h
  obtain ⟨P,hP⟩ := OddPower.reducedPowers.{0} p hp ho
  obtain ⟨s,hi,hq,B,hB,_⟩ := OddPower.bockstein.{0} p hp ho
  exact ⟨_,_,.odd h P B hP ⟨s,hi,hq,hB⟩⟩

/-- A single polynomial chart for the direct system and for evaluation
on all words. The table comes from the normalized integral generators. -/
def charts {p : ℕ} {N : Model p} (L : Comodule N.toCoalgebra Exp)
    (test : MilnorGradedModelSpec.B p → MilnorConvolutionSpec.Fn p)
    (a : ∀ X : Pair.{0}, Letters p X) : Prop :=
  ∃ x, ThomHomologySpec.Positive x ∧
    ∀ (A : Utower) (R : ThomRingSpec.Ring A),
      A.finiteReduction → A.blocks → ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
      ∀ c : RankOneSpec.Coordinate A R, ∃ t : ThomHomologySpec.Tables A,
        ThomHomologySpec.generators A R c x t ∧ ThomHomologySpec.blocks A R t ∧
        reducedTables p A R c t ∧
        ∀ d, RankOneSpec.Stage A R d → ∃ ι : ThomStableCoactionSpec.Chart p A,
          ThomStableCoactionSpec.stable c t d ι ∧ ThomStableCoactionSpec.detects L test a ι

/-- Both changes of rings and the integral unit map in the same coordinates
as the coaction on the actual Thom tables. -/
def comparisonData {p : ℕ} (N : Model p)
    (test : MilnorGradedModelSpec.B p → MilnorConvolutionSpec.Fn p)
    (a : ∀ X : Pair.{0}, Letters p X) : Prop :=
  MilnorCoextensionSpec.Full N ∧ MilnorCoextensionSpec.First N ∧
  ThomIntegralTargetSpec.comparison N ∧
  ∃ (L : Comodule N.toCoalgebra Exp) (e : Poly p ≃ₐ[ZMod p] Poly p),
    ThomStableCoactionSpec.regular N L ∧ ThomStableCoactionSpec.formula L ∧
    charts L test a ∧ e.toAlgHom = splitHom p ∧
    (∀ i, e (MvPolynomial.X i) - MvPolynomial.X i ∈ augmentation p ^ 2 ∧
      e.symm (MvPolynomial.X i) - MvPolynomial.X i ∈ augmentation p ^ 2) ∧
    (∀ f, invariant p f ↔
      MvPolynomial.aeval (part (fun i => ¬special p i) MvPolynomial.X) (e f) = e f) ∧
    (∀ k f, f ∈ ThomComoduleSpec.homogeneous p k ↔ e f ∈ ThomComoduleSpec.homogeneous p k) ∧
    ThomEdgeComparisonSpec.models N L ∧ ThomEdgeComparisonSpec.unitChain N L ∧
    ThomEdgeComparisonSpec.generators N e

private theorem assemble {p : ℕ} (hp : p.Prime)
    {a : ∀ X : Pair.{0}, Letters p X} {A : ∀ n, Action p n} (op : Operations p a A)
    {N : Model p} (gen : GeneratorLaws N)
    {test : MilnorGradedModelSpec.B p → MilnorConvolutionSpec.Fn p}
    (cmp : ThomStableCoactionSpec.comparison N test a) : comparisonData N test a := by
  obtain ⟨L,reg,form,hchart⟩ := cmp
  obtain ⟨full,first⟩ := MilnorCoextension.cofree p hp N gen
  obtain ⟨e,he,hr,hi,hg⟩ := ThomStableCoaction.coordinates splitting graded residues coinvariants p hp
  obtain ⟨hm,hu,hgen⟩ := ThomEdgeComparison.edge.2.2 comparison residues p hp N gen L reg
  refine ⟨full,first,(ThomIntegralTarget.target p hp N gen).2.1,
    L,e,reg,form,?_,he,hr,hi,hg,hm,hu,hgen e he⟩
  obtain ⟨x,hx,ht⟩ := id modThom
  refine ⟨x,hx,?_⟩
  intro T R hT hb hc hs c
  obtain ⟨t,htg,hbt,redt⟩ := ht T R hT hb hc hs c
  have redp := redt p hp
  refine ⟨t,htg,hbt,redp,?_⟩
  obtain ⟨u,ev,hev,cup,pair,sq,pw⟩ :=
    (ThomWordAction.matrix powerAction linePairing modThom).2.2.2 p hp T R hT hb hc hs c x t htg redp
  apply hchart T R hT hb hc hs c x t htg hbt redp u ev hev cup pair
  cases op with
  | sq S => exact sq rfl S
  | odd h P B hP hB => exact pw h P B hP

/-- Realize the word tests, polynomial coaction, and integral target with
one presentation of the dual Steenrod algebra. -/
def spectral (ι : Family.{0}) {p : ℕ}
    (a : ∀ X : Pair.{0}, Letters p X) (A : ∀ n, Action p n) : Prop :=
  ThomWordActionSpec.natural a A ∧ ThomStableCoactionSpec.matched a ι A ∧
  ∃ (P : TheoriesSpec.Presentation.{0}) (_ : Preadditive Ho.{0})
    (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p))),
    letI := P.derived
    letI := P.braiding
    let R := OrthogonalSpec.restrict (EMSpec.HSp h)
    let F := underlying P R
    let D := fun X : CW.{0} => underlying P (suspensionSpectrumOf (ExactSpec.space X))
    ∃ (U : MonObj F) (_ : IsCommMonObj F) (S : ℤ → Ho.{0})
      (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
      (u : S 0 ≅ 𝟙_ Ho.{0}) (m : Join S) (w : Words F S p)
      (s : ∀ n : ℕ, underlying P (levelShift n R) ≅ S n ⊗ F)
      (e : ∀ (n : ℕ) X, EMRepresentSpec.H (Subtype.val (X : CW.{0})) (field.{0} p) n ≃+ (D X ⟶ S n ⊗ F))
      (t : Join S)
      (ex : Expansion ι A) (c : CoordinatesOnWords w)
      (ξ : ∀ k, HH F S (xiDeg p k)) (τ : ∀ k, HH F S (tauDeg p k))
      (N : Model p) (l : ∀ d, SplitIndex p d ≃ Index p d),
      (∀ d x, (powersOf (l d x).val.1, powersOf (l d x).val.2) = encodePowers p x.val) ∧
      (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) ∧
      derivedProduct P p h U ∧ Duality F S (field.{0} p) ∧
      (∀ n (X : CW.{0}) (f : BasedMap X.val (EMRepresentSpec.K (field.{0} p) n)),
        e n X (ev ι f) = P.comparison.functor.map (extend X n R f) ≫ (s n).hom) ∧
      (∀ n, ∃ hx : IsObject (EMRepresentSpec.K (ZMod p) n),
        let X : CW.{0} := ⟨EMRepresentSpec.K (ZMod p) n,hx⟩
        ∃ x : EMRepresentSpec.H X.val (field.{0} p) n, liftClass (ι (ZMod p) n) x ∧
          ∀ j (v : StableWord p j), ∃ y : EMRepresentSpec.H X.val (field.{0} p) (n+j),
            liftClass (stableValue (A n) (ι (ZMod p) n) v) y ∧
            e (n+j) X y = composeOp F (w j v) (e n X x) ≫ (t n j).inv ▷ F) ∧
      presentation F S u m p w ∧ Normal u m ξ τ ex c ∧ GeneratorLaws N ∧
      Transport u m ξ τ N ∧ ThomIntegralTargetSpec.integral N P h ∧
      comparisonData N (fun i => wordPair ex c (mon u m ξ τ _ (l _ (idx i)))) a

private theorem realize {ι : Family.{0}} {p : ℕ} (hp : p.Prime)
    {a : ∀ X : Pair.{0}, Letters p X} {A : ∀ n, Action p n} (op : Operations p a A)
    (hm : ThomStableCoactionSpec.matched a ι A) : spectral ι a A := by
  refine ⟨?_,hm,?_⟩
  · have ma := ThomWordAction.matrix powerAction linePairing modThom
    cases op with
    | sq S => intro Y n f x; exact ma.1 S f x
    | odd h P B hP hB => intro Y n f x; exact ma.2.1 _ hp h P B hP hB f x
  obtain ⟨P,pre,h,U,V,S,π,u,m,w,s,e,t,nat,der,hd,hev,cmp,pres,ex,c,ξ,τ,hn,N,gen,tr,hc⟩ := hm
  let := P.derived
  let := P.braiding
  choose l hl using milnorIndices p
  exact ⟨P,pre,h,U,V,S,π,u,m,w,s,e,t,ex,c,ξ,τ,N,l,hl,nat,der,hd,hev,cmp,pres,hn,gen,tr,
    (ThomIntegralTarget.target p hp N gen).2.2 P pre h,assemble hp op gen (hc l hl)⟩

/-- Simultaneous calculation for all primes and all the indicated choices of
Steenrod operations. The filtration-one formula is stated on the cobar edge.
The identification of a₀ with p is the extension in the Adams calculation. -/
theorem result :
    ThomRingSpec.complex ∧ RankOneSpec.comparison ∧ ThomComoduleSpec.modThom ∧
    ThomStableCoactionSpec.coordinates ∧ MilnorCoextensionSpec.cofree ∧
    ThomCobarChangeSpec.change ∧ ThomIntegralTargetSpec.target ∧
    ThomEdgeComparisonSpec.calculation ∧
    ∃ ι : Family.{0}, Normalized ι ∧ Represents ι ∧ SuspensionLaw ι ∧ Products ι ∧
      ∀ p : ℕ, p.Prime →
        (∃ a A, Operations p a A) ∧ ∀ a A, Operations p a A → spectral ι a A := by
  obtain ⟨complex,coord,_⟩ := ThomHomology.calculation
  obtain ⟨_,charts',tables,_,_,step⟩ :=
    ThomStableCoaction.decomposition modThom polynomialThom splitting equivariance graded residues coinvariants
  obtain ⟨ι,hn,hr,hs,hc,sq,pw⟩ := MilnorGradedModel.realization milnorIndices atTwo
  refine ⟨complex,coord,tables,charts',MilnorCoextension.cofree,ThomCobarChange.change,
    ThomIntegralTarget.target,ThomEdgeComparison.edge.2.2 comparison residues,
    ι,hn,hr,hs,hc,fun p hp => ⟨operations_exist p hp,?_⟩⟩
  intro a A op
  apply realize hp op
  obtain ⟨sq',pw'⟩ := step ι hn hr hs hc
  cases op with
  | sq S => exact sq' S (sq S)
  | odd h P B hP hB =>
    have ho := hp.odd_of_ne_two h
    exact pw' _ hp ho h P B hP hB (pw _ hp ho h P B hP hB)

/-- The splitting is graded and identifies the invariant generators. -/
theorem coordinates : ThomStableCoactionSpec.coordinates := result.2.2.2.1

/-- Cofreeness for the full exterior quotient and its first primitive. -/
theorem coextension : MilnorCoextensionSpec.cofree := result.2.2.2.2.1

/-- The comparison maps give the bigraded change of rings. -/
theorem changeOfRings : ThomCobarChangeSpec.change := result.2.2.2.2.2.1

/-- Reduction identifies the target of the integral Hurewicz comparison. -/
theorem integralTarget : ThomIntegralTargetSpec.target := result.2.2.2.2.2.2.1

/-- Both edge maps on the same cobar representatives, with the sign
normalized to give the positive generator modulo products. -/
theorem edge : ThomEdgeComparisonSpec.calculation := result.2.2.2.2.2.2.2.1

end IndexGeometry.TOP05.ThomComodule
