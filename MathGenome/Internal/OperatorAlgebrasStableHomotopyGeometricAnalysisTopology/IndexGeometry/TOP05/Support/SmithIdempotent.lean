import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.Fin.Tuple.Sort
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SmithIdempotent
import Mathlib.Data.Nat.Multiplicity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.GroupTheory.Perm.Sign

noncomputable section
namespace IndexGeometry.TOP05.Smith.Action
variable {p d : ℕ} [hp : Fact p.Prime] {g : Fin d → ℤ} (A : Action p g)

theorem topChoose {i : ℕ} (hi : i < A.q) :
    (Nat.choose (A.q - 1) i : ZMod p) ≠ 0 := by
  rcases A.kind with h | ⟨t, _, h, _⟩
  · rw [h.1] at hi ⊢
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp
  rw [h] at hi ⊢
  induction i with
  | zero => simp
  | succ i ih =>
    have hz : (Nat.choose (p^t) (i+1) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff ..).mpr (hp.out.dvd_choose_pow (by omega) hi.ne)
    have eq : p^t - 1 + 1 = p^t := by omega
    have hz' := congrArg (fun k : ℕ => (Nat.choose k (i+1) : ZMod p)) eq
    rw [Nat.choose_succ_succ, Nat.cast_add, hz] at hz'
    intro he
    rw [he, add_zero] at hz'
    exact ih (by omega) hz'

abbrev op (i : ℕ) := Matrix.toLin' (A.D i)

theorem op_mul (i j : ℕ) (x : Fin d → ZMod p) :
    A.op i (A.op j x) = (Nat.choose (i+j) i : ZMod p) • A.op (i+j) x := by
  unfold op
  rw [← Matrix.toLin'_mul_apply, A.mul, map_smul, LinearMap.smul_apply]

theorem op_zero (i : ℕ) (hi : A.q ≤ i) (x : Fin d → ZMod p) : A.op i x = 0 := by
  simp [op, A.trunc i hi]

def orbit (v : Fin d → ZMod p) : (Fin A.q → ZMod p) →ₗ[ZMod p] (Fin d → ZMod p) where
  toFun c := ∑ i : Fin A.q, c i • A.op i v
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum, mul_smul]

def observe (a : Fin d) : (Fin d → ZMod p) →ₗ[ZMod p] (Fin A.q → ZMod p) :=
  LinearMap.pi fun i => (LinearMap.proj a).comp (A.op i)

theorem observe_injective {a : Fin d} {v : Fin d → ZMod p}
    (h : A.op (A.q-1) v a ≠ 0) :
    Function.Injective ((A.observe a).comp (A.orbit v)) := by
  apply (injective_iff_map_eq_zero _).2
  intro c hc
  ext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let k : Fin A.q := ⟨A.q - 1 - i.val, by omega⟩
    have hs := congrFun hc k
    change (A.op k (∑ j : Fin A.q, c j • A.op j v)) a = 0 at hs
    rw [map_sum, Finset.sum_eq_single i] at hs
    · have hk : k.val + i.val = A.q - 1 := by dsimp [k]; omega
      rw [map_smul, op_mul, hk, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hs
      exact (mul_eq_zero.mp hs).resolve_right (mul_ne_zero (A.topChoose k.isLt) h)
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hj | hj
      · rw [ih j hj, Pi.zero_apply, zero_smul, map_zero]
      · rw [map_smul, op_mul, op_zero _ _ (by dsimp [k]; omega), smul_zero, smul_zero]
    · simp

theorem observe_stable (a : Fin d) (k : ℕ) (x : Fin d → ZMod p)
    (hx : x ∈ LinearMap.ker (A.observe a)) :
    A.op k x ∈ LinearMap.ker (A.observe a) := by
  rw [LinearMap.mem_ker] at *
  ext i
  change A.op i (A.op k x) a = 0
  rw [op_mul, Pi.smul_apply]
  by_cases hi : i.val + k < A.q
  · have h : A.op (i.val+k) x a = 0 := congrFun hx ⟨_, hi⟩
    rw [h, smul_zero]
  rw [A.op_zero _ (le_of_not_gt hi), Pi.zero_apply, smul_zero]

theorem orbit_compl {a : Fin d} {v : Fin d → ZMod p}
    (h : A.op (A.q-1) v a ≠ 0) :
    IsCompl (LinearMap.range (A.orbit v)) (LinearMap.ker (A.observe a)) := by
  have hinj := A.observe_injective h
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨c, rfl⟩ hc
    have hc' : ((A.observe a).comp (A.orbit v)) c = 0 := hc
    rw [hinj (hc'.trans (map_zero _).symm), map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨c,hc⟩ := LinearMap.injective_iff_surjective.mp hinj (A.observe a x)
    exact Submodule.mem_sup.mpr ⟨_, ⟨c,rfl⟩, x - A.orbit v c,
      LinearMap.mem_ker.mpr (by rw [map_sub, sub_eq_zero]; exact hc.symm),
      add_sub_cancel ..⟩

theorem orbit_stable (v : Fin d → ZMod p) (k : ℕ) (x : Fin d → ZMod p)
    (hx : x ∈ LinearMap.range (A.orbit v)) :
    A.op k x ∈ LinearMap.range (A.orbit v) := by
  obtain ⟨c,rfl⟩ := hx
  change A.op k (∑ i : Fin A.q, c i • A.op i v) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul, op_mul]
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  by_cases hi : k + i.val < A.q
  · refine ⟨Pi.single (⟨k+i.val,hi⟩ : Fin A.q) 1, ?_⟩
    simp [orbit, Pi.single_apply, ite_smul]
  rw [op_zero _ _ (le_of_not_gt hi)]
  exact Submodule.zero_mem _

def piece (g : Fin d → ℤ) (l : ℤ) (x : Fin d → ZMod p) : Fin d → ZMod p :=
  fun i => if g i = l then x i else 0

theorem piece_op (l : ℤ) (x : Fin d → ZMod p) (i : ℕ) (a : Fin d) :
    A.op i (piece g l x) a = piece g (l + i * A.δ) (A.op i x) a := by
  simp only [op, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, piece]
  split
  · rename_i h
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : A.D i a b = 0
    · simp [hb]
    have he := A.grade i a b hb
    rw [ite_eq_left (show g b = l by omega)]
  · rename_i h
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : A.D i a b = 0
    · simp [hb]
    have he := A.grade i a b hb
    rw [ite_eq_right (show g b ≠ l by omega), mul_zero]

theorem observe_graded (a : Fin d) (l : ℤ) (x : Fin d → ZMod p)
    (hx : x ∈ LinearMap.ker (A.observe a)) :
    piece g l x ∈ LinearMap.ker (A.observe a) := by
  rw [LinearMap.mem_ker] at *
  ext i
  change A.op i (piece g l x) a = 0
  have he : A.op i x a = 0 := congrFun hx i
  rw [piece_op, piece, he, ite_self]

theorem length_pos : 0 < A.q := by
  rcases A.kind with h | ⟨t,_,h,_⟩
  · omega
  rw [h]
  exact pow_pos hp.out.pos _

theorem hasSummand_iff :
    HasSummand A ↔ ∃ (b : Fin d) (K : Submodule (ZMod p) (Fin d → ZMod p)),
      let v : Fin d → ZMod p := Pi.single b 1
      Function.Injective (A.orbit v) ∧ IsCompl (LinearMap.range (A.orbit v)) K ∧
      (∀ k x, x ∈ K → A.op k x ∈ K) ∧ (∀ l x, x ∈ K → piece g l x ∈ K) := by
  constructor
  · intro h
    obtain ⟨a,b,hab⟩ : ∃ a b, A.D (A.q-1) a b ≠ 0 := by
      by_contra! hn
      exact h (Matrix.ext fun i j => hn i j)
    have ha : A.op (A.q-1) (Pi.single b 1) a ≠ 0 := by
      rw [op, Matrix.toLin'_apply, Matrix.mulVec_single_one]
      exact hab
    exact ⟨b, LinearMap.ker (A.observe a), fun _ _ he =>
      A.observe_injective ha (by simp only [LinearMap.comp_apply, he]),
      A.orbit_compl ha, A.observe_stable a, A.observe_graded a⟩
  · rintro ⟨b,K,hinj,_⟩ h
    let t : Fin A.q := ⟨A.q - 1, Nat.sub_lt A.length_pos Nat.one_pos⟩
    have he : A.orbit (Pi.single b 1) (Pi.single t 1) = A.orbit (Pi.single b 1) 0 := by
      simp [orbit, Pi.single_apply, ite_smul, op, t, h]
      rfl
    have he' := congrFun (hinj he) t
    simp at he'

end IndexGeometry.TOP05.Smith.Action

namespace IndexGeometry.TOP05.Smith
variable {p d n : ℕ} [hp : Fact p.Prime] {g : Fin d → ℤ}

theorem local_one : LocalAt p (1 : GroupRing n) := by
  intro σ
  by_cases h : 1 = σ
  · subst σ
    simp [hp.out.ne_one]
  simp [MonoidAlgebra.one_def, h, hp.out.ne_one]

theorem act_one : act p g (1 : GroupRing n) = LinearMap.id := by
  rw [act, ← Matrix.toLin'_one]
  congr 1
  ext y x
  rw [Matrix.of_apply, Finset.sum_eq_single 1]
  · have hn : ∀ i j : Fin n, ¬(i < j ∧ j < i) := fun i j => by omega
    simp [reduce, koszul, Matrix.one_apply, hn]
    rfl
  · intro σ _ h
    simp [MonoidAlgebra.one_def, Ne.symm h, reduce]
  · simp

def singletonWord (i : Fin d) : Word d 1 := fun _ => i

def evalWord : (Word d 1 → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p) where
  toFun v i := v (singletonWord i)
  invFun v x := v (x 0)
  left_inv v := by
    ext x
    exact congrArg v (funext fun i => congrArg x (Subsingleton.elim 0 i))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem diagonal_one (A : Action p g) (k : Fin A.q) (v : Word d 1 → ZMod p) :
    evalWord (diagonal A 1 k v) = A.op k (evalWord v) := by
  ext i
  let e : Fin d ≃ Word d 1 := ⟨singletonWord, fun x => x 0, fun _ => rfl,
    fun x => funext fun j => congrArg x (Subsingleton.elim 0 j)⟩
  change (diagonal A 1 k v) (singletonWord i) = _
  simp only [diagonal, Action.op, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (fun _ => k)]
  · simp
    rfl
  · intro a _ h
    have ha : (a 0).val ≠ k.val := fun he => h (funext fun t =>
      (congrArg a (Subsingleton.elim t 0)).trans (Fin.ext he))
    simp [ha]
  · simp

theorem Action.length_bounds (A : Action p g) (h : HasSummand A) :
    2 ≤ A.q ∧ A.q ≤ d := by
  obtain ⟨b,_,hi,_⟩ := A.hasSummand_iff.mp h
  constructor
  · rcases A.kind with h | ⟨t,ht,he,_⟩
    · omega
    rw [he]
    exact hp.out.two_le.trans (Nat.le_self_pow (by omega) _)
  simpa using LinearMap.finrank_le_finrank_of_injective hi

theorem free_full (A : Action p g) (h : HasSummand A) (hd : A.q = d) :
    FreeImage A (LinearMap.range (act p g (1 : GroupRing 1))) := by
  rw [act_one, LinearMap.range_id]
  obtain ⟨b,K,hi,_⟩ := A.hasSummand_iff.mp h
  let v : Fin d → ZMod p := Pi.single b 1
  let w : Word d 1 → ZMod p := evalWord.symm v
  have hw : evalWord w = v := LinearEquiv.apply_symm_apply _ _
  let f := fun k : Fin A.q => diagonal A 1 k w
  have hf (c : Fin A.q → ZMod p) :
      evalWord (∑ k, c k • f k) = A.orbit v c := by
    simp only [map_sum, map_smul, f, diagonal_one, hw]
    rfl
  have hi' : LinearIndependent (ZMod p) f := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hc' : A.orbit v c = A.orbit v 0 := by rw [← hf, hc, map_zero, map_zero]
    exact congrFun (hi hc') i
  refine ⟨fun _ _ _ _ => Submodule.mem_top, 1, fun _ => w, fun _ =>
    ⟨Submodule.mem_top, g b, ?_⟩, ?_, ?_⟩
  · intro x hx
    change (Pi.single b 1 : Fin d → ZMod p) (x 0) ≠ 0 at hx
    have he : x 0 = b := by
      by_contra hn
      simp [hn] at hx
    simp [he]
  · exact hi'.comp Prod.snd (fun i j he => Prod.ext (Subsingleton.elim ..) he)
  · apply top_unique
    intro x _
    have hs : Function.Surjective (A.orbit v) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hd])).mp hi
    obtain ⟨c,hc⟩ := hs (evalWord x)
    rw [← evalWord.injective ((hf c).trans hc)]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0,i),rfl⟩)

theorem smith_full (he : ∃ i, Even (g i))
    (h : ∀ A : Action p g, HasSummand A → A.q = d) :
    ∃ (n : ℕ) (_ : 0 < n) (e : GroupRing n),
      LocalAt p e ∧ e * e = e ∧ act p g e ≠ 0 ∧
      ∀ A : Action p g, HasSummand A → FreeImage A (LinearMap.range (act p g e)) := by
  refine ⟨1, Nat.one_pos, 1, local_one, one_mul _, ?_, fun A ha => free_full A ha (h A ha)⟩
  obtain ⟨i,_⟩ := he
  rw [act_one]
  intro hzero
  have hc := congrFun (LinearMap.congr_fun hzero (fun _ => 1)) (singletonWord i)
  exact one_ne_zero hc

theorem smith_two (p : ℕ) [Fact p.Prime] (g : Fin 2 → ℤ)
    (he : ∃ i, Even (g i)) (_ho : ∃ i, Odd (g i)) :
    ∃ (n : ℕ) (_ : 0 < n) (e : GroupRing n),
      LocalAt p e ∧ e * e = e ∧ act p g e ≠ 0 ∧
      ∀ A : Action p g, HasSummand A → FreeImage A (LinearMap.range (act p g e)) :=
  smith_full he fun A ha => le_antisymm (A.length_bounds ha).2 (A.length_bounds ha).1

end IndexGeometry.TOP05.Smith

namespace IndexGeometry.TOP05.Smith
variable {p : ℕ} [hp : Fact p.Prime]

private theorem step_pos (p : ℕ) [h : Fact p.Prime] : 0 < p - 1 := by
  have := h.out.two_le
  omega

/-- A p-core with top row of length L. -/
def staircase (p : ℕ) [Fact p.Prime] (L : ℕ) : YoungDiagram where
  cells := (Finset.range L ×ˢ Finset.range L).filter fun c => c.1 * (p-1) + c.2 < L
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨a,b⟩ ⟨hai,hbj⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h ⊢
    exact ⟨⟨lt_of_le_of_lt hai h.1.1, lt_of_le_of_lt hbj h.1.2⟩,
      lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ hai) hbj) h.2⟩

theorem mem_staircase {L i j : ℕ} :
    (i,j) ∈ staircase p L ↔ i * (p-1) + j < L := by
  rw [← YoungDiagram.mem_cells]
  simp only [staircase, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  have := Nat.le_mul_of_pos_right i (step_pos p)
  omega

theorem staircase_row (L i : ℕ) : (staircase p L).rowLen i = L - i * (p-1) := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_staircase]
  omega

theorem staircase_col {L i j : ℕ} (h : (i,j) ∈ staircase p L) :
    (staircase p L).colLen j = (L-1-j)/(p-1) + 1 := by
  rw [mem_staircase] at h
  apply eq_of_forall_lt_iff
  intro a
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_staircase, Nat.lt_succ_iff,
    Nat.le_div_iff_mul_le (step_pos p)]
  omega

def hook (μ : YoungDiagram) (i j : ℕ) :=
  (μ.rowLen i - j - 1) + (μ.colLen j - i - 1) + 1

theorem staircase_core {L i j : ℕ} (h : (i,j) ∈ staircase p L) :
    ¬p ∣ hook (staircase p L) i j := by
  rw [hook, staircase_row, staircase_col h]
  rw [mem_staircase] at h
  let u := L-1-j
  let a := u / (p-1)
  have hi : i ≤ a := (Nat.le_div_iff_mul_le (step_pos p)).mpr (by dsimp [u]; omega)
  have hu : u % (p-1) + (p-1) * a = u := Nat.mod_add_div _ _
  have hm := Nat.mod_lt u (step_pos p)
  have he : L - i * (p-1) - j - 1 + (a + 1 - i - 1) + 1 =
      u % (p-1) + 1 + p * (a-i) := by
    rw [show p * (a-i) = (p-1) * a - i * (p-1) + (a-i) by
      rw [Nat.mul_comm i, ← Nat.mul_sub, ← Nat.succ_mul, show (p-1).succ = p from Nat.succ_pred_eq_of_pos hp.out.pos]]
    have hmuli : i * (p-1) ≤ (p-1) * a := by rw [Nat.mul_comm i]; exact Nat.mul_le_mul_left _ hi
    have hU : u = L-1-j := rfl
    generalize u % (p-1) = r at *
    omega
  rw [he, ← Nat.dvd_add_iff_left (dvd_mul_right p (a-i))]
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (show u % (p-1) + 1 < p by omega)

/-- The staircase fits exactly when the weighted dimension is large enough. -/
theorem staircase_fits (L e o : ℕ) :
    (staircase p L).rowLen e ≤ o ↔ L ≤ e * (p-1) + o := by
  rw [staircase_row]
  omega

theorem staircase_minimal (e o e' o' : ℕ) (he : e' ≤ e) (ho : o' ≤ o) :
    (staircase p (e * (p-1) + o)).rowLen e' ≤ o' ↔ e' = e ∧ o' = o := by
  rw [staircase_fits]
  constructor
  · intro h
    have hle := Nat.mul_le_mul_right (p-1) he
    have heq : e' = e := by
      by_contra hn
      have := Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne he hn) (step_pos p)
      omega
    exact ⟨heq, by omega⟩
  · rintro ⟨rfl,rfl⟩
    exact le_rfl

def hookProduct (μ : YoungDiagram) := ∏ c ∈ μ.cells, hook μ c.1 c.2

theorem staircase_unit (L : ℕ) : ¬p ∣ hookProduct (staircase p L) := by
  rw [hookProduct, hp.out.prime.dvd_finsetProd_iff]
  rintro ⟨⟨i,j⟩,h,hd⟩
  exact staircase_core (p := p) (L := L) (i := i) (j := j) h hd

end IndexGeometry.TOP05.Smith

namespace IndexGeometry.TOP05.Smith
open Equiv
variable {p n : ℕ} [hp : Fact p.Prime]

abbrev IntegralRing (n : ℕ) := MonoidAlgebra ℤ (Perm (Fin n))

def rows (f : Fin n → ℕ × ℕ) : IntegralRing n :=
  ∑ σ : Perm (Fin n), if ∀ i, (f (σ i)).1 = (f i).1 then MonoidAlgebra.single σ 1 else 0

def columns (f : Fin n → ℕ × ℕ) : IntegralRing n :=
  ∑ σ : Perm (Fin n), if ∀ i, (f (σ i)).2 = (f i).2 then
    MonoidAlgebra.single σ (Perm.sign σ : ℤ) else 0

def normalize (m : ℕ) (z : IntegralRing n) : GroupRing n :=
  (m : ℚ)⁻¹ • MonoidAlgebra.mapRingHom _ (Int.castRingHom ℚ) z

omit hp in
theorem normalize_local {m : ℕ} (hm : ¬p ∣ m) (z : IntegralRing n) :
    LocalAt p (normalize m z) := by
  intro σ
  have hd : (Rat.divInt (z.coeff σ) m).den ∣ m := by
    exact_mod_cast Rat.den_dvd (z.coeff σ) (m : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast, div_eq_inv_mul] at hd
  exact fun h => hm (dvd_trans h hd)

theorem normalize_sq {m : ℕ} (hm : m ≠ 0) {z : IntegralRing n}
    (hz : z * z = m • z) : normalize m z * normalize m z = normalize m z := by
  unfold normalize
  rw [smul_mul_assoc, mul_smul_comm, ← map_mul, hz, map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm), mul_one]

def young (μ : YoungDiagram) (f : Fin n ≃ ↥μ.cells) : GroupRing n :=
  let t := fun i => (f i).val
  normalize (hookProduct μ) (rows t * columns t)

theorem young_local (L : ℕ) (f : Fin n ≃ ↥(staircase p L).cells) :
    LocalAt p (young (staircase p L) f) :=
  normalize_local (staircase_unit L) _

theorem staircase_pos (L : ℕ) (h : 0 < L) : 0 < (staircase p L).cells.card :=
  Finset.card_pos.mpr ⟨(0,0), (mem_staircase (p := p) (L := L) (i := 0) (j := 0)).mpr
    (by simpa)⟩

end IndexGeometry.TOP05.Smith

namespace IndexGeometry.TOP05.Smith
variable {p d n m : ℕ} [hp : Fact p.Prime]

theorem reduce_normalize (hm : ¬ p ∣ m) (z : IntegralRing n) (σ : Equiv.Perm (Fin n)) :
    reduce p ((normalize m z).coeff σ) = (m : ZMod p)⁻¹ * (z.coeff σ : ZMod p) := by
  have hm' : ((m : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact hm
  have h := Rat.cast_divInt_of_ne_zero (z.coeff σ) hm'
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, div_eq_inv_mul, div_eq_inv_mul] at h
  exact h

theorem survives {ι : Type} [Fintype ι] (hm : ¬p ∣ m)
    {M : Matrix ι ι ℤ} (hsq : M * M = m • M) (hne : M ≠ 0) :
    ∃ i j, (M i j : ZMod p) ≠ 0 := by
  by_contra! hz
  have h1 : ∀ i j, (p : ℤ) ∣ M i j :=
    fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (hz i j)
  have hk : ∀ k : ℕ, ∀ i j, ((p^k : ℕ) : ℤ) ∣ M i j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro i j
      apply ((hp.out.coprime_iff_not_dvd.mpr hm).pow_left (k+1)).isCoprime.dvd_of_dvd_mul_left
      have he := congrArg (fun N : Matrix ι ι ℤ => N i j) hsq
      simp only [Matrix.smul_apply, nsmul_eq_mul, Matrix.mul_apply] at he
      rw [← he, pow_succ, Nat.cast_mul]
      exact Finset.dvd_sum fun l _ => mul_dvd_mul (ih i l) (h1 l j)
  apply hne
  ext i j
  by_contra h
  change M i j ≠ 0 at h
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr h)
    (Int.natCast_dvd.mp (hk (M i j).natAbs i j))
  exact (Nat.lt_pow_self hp.out.one_lt).not_ge hl

def integralAction (g : Fin d → ℤ) (z : IntegralRing n) : Matrix (Word d n) (Word d n) ℤ :=
  Matrix.of fun y x => ∑ σ : Equiv.Perm (Fin n), if y = x ∘ σ.symm then
    z.coeff σ * (-1) ^ (∑ i, ∑ j, if i < j ∧ σ j < σ i then
      parity (g (x i)) * parity (g (x j)) else 0) else 0

theorem act_normalize (g : Fin d → ℤ) (hm : ¬p ∣ m) (z : IntegralRing n) :
    act p g (normalize m z) = Matrix.toLin'
      ((m : ZMod p)⁻¹ • (integralAction g z).map (Int.cast : ℤ → ZMod p)) := by
  unfold act
  congr 1
  ext y x
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, integralAction, Int.cast_sum,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  split <;> simp [reduce_normalize hm, koszul, mul_assoc]

theorem act_ne_zero (g : Fin d → ℤ) (hm : ¬p ∣ m) (z : IntegralRing n)
    (hsq : integralAction g z * integralAction g z = m • integralAction g z)
    (hne : integralAction g z ≠ 0) : act p g (normalize m z) ≠ 0 := by
  rw [act_normalize g hm]
  intro h
  obtain ⟨i,j,hij⟩ := survives hm hsq hne
  have h0 := Matrix.toLin'.map_eq_zero_iff.mp h
  have he := congrArg (fun M : Matrix (Word d n) (Word d n) (ZMod p) => M i j) h0
  exact mul_ne_zero (inv_ne_zero (mt (ZMod.natCast_eq_zero_iff m p).mp hm)) hij he

end IndexGeometry.TOP05.Smith

namespace IndexGeometry.TOP05.Smith
open Equiv
variable {d n : ℕ}

private theorem triangle (f : Fin n → Fin n → ℕ) (h : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
  have e (i j : Fin n) : (if i < j then f i j + f j i else 0) =
      (if i < j then f i j else 0) + (if i < j then f j i else 0) := by split <;> simp
  simp_rw [e, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i < j then f j i else 0), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with hlt|rfl|hgt
  · simp [hlt, hlt.not_gt]
  · simp [h]
  · simp [hgt, hgt.not_gt]

def invTerm (g : Fin d → ℤ) (σ : Perm (Fin n)) (x : Word d n) (i j : Fin n) :=
  if i < j ∧ σ j < σ i then parity (g (x i)) * parity (g (x j)) else 0

def signInt (g : Fin d → ℤ) (σ : Perm (Fin n)) (x : Word d n) : ℤ :=
  (-1)^ (∑ i, ∑ j, invTerm g σ x i j)

private theorem signPair (g : Fin d → ℤ) (σ τ : Perm (Fin n)) (x : Word d n)
    (i j : Fin n) (hij : i < j) :
    (-1 : ℤ)^invTerm g (σ * τ) x i j =
    (-1 : ℤ)^invTerm g τ x i j *
    (-1 : ℤ)^(invTerm g σ (x ∘ τ.symm) (τ i) (τ j) +
      invTerm g σ (x ∘ τ.symm) (τ j) (τ i)) := by
  have hne := τ.injective.ne hij.ne
  have hne' := σ.injective.ne hne
  rcases lt_or_gt_of_ne hne with ht | ht <;>
    rcases lt_or_gt_of_ne hne' with hs | hs <;>
    simp [invTerm, hij, ht, hs, ht.not_gt, hs.not_gt, Nat.mul_comm]
  rw [← pow_add, ← two_mul, pow_mul]
  simp

theorem signInt_mul (g : Fin d → ℤ) (σ τ : Perm (Fin n)) (x : Word d n) :
    signInt g (σ * τ) x = signInt g τ x * signInt g σ (x ∘ τ.symm) := by
  let f := fun i j => invTerm g σ (x ∘ τ.symm) (τ i) (τ j)
  have hf : (∑ i, ∑ j, invTerm g σ (x ∘ τ.symm) i j) =
      ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
    rw [← triangle f (by simp [f, invTerm])]
    unfold f
    simp_rw [Equiv.sum_comp τ]
    exact (Equiv.sum_comp τ (fun i => ∑ j, invTerm g σ (x ∘ τ.symm) i j)).symm
  unfold signInt
  rw [hf]
  simp only [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  split
  · exact signPair g σ τ x i j ‹_›
  · simp [invTerm, *]

def signedPermutation (g : Fin d → ℤ) :
    Perm (Fin n) →* Matrix (Word d n) (Word d n) ℤ where
  toFun σ := Matrix.of fun y x => if y = x ∘ σ.symm then signInt g σ x else 0
  map_one' := by
    ext y x
    have hn : ∀ i j : Fin n, ¬(i < j ∧ j < i) := fun i j => by omega
    simp [Matrix.one_apply, signInt, invTerm, hn]
    rfl
  map_mul' σ τ := by
    ext y x
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (x ∘ τ.symm)]
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h rfl)), signInt_mul, mul_comm (signInt g τ x)]
      change (if y = (x ∘ τ.symm) ∘ σ.symm then _ else _) = _
      split <;> simp
    · intro z _ h
      simp [h]
    · simp

theorem integralAction_lift (g : Fin d → ℤ) (z : IntegralRing n) :
    integralAction g z = MonoidAlgebra.lift ℤ _ _ (signedPermutation g) z := by
  rw [MonoidAlgebra.lift_apply, z.coeff.sum_fintype (fun a b => b • signedPermutation g a) (by simp)]
  ext y x
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.smul_apply, signedPermutation, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.of_apply, zsmul_eq_mul, signInt, invTerm]
  split <;> simp

theorem integralAction_mul (g : Fin d → ℤ) (z w : IntegralRing n) :
    integralAction g (z*w) = integralAction g z * integralAction g w := by
  simp only [integralAction_lift, map_mul]

theorem normalized_nonzero {p m : ℕ} [Fact p.Prime] (g : Fin d → ℤ) (hm : ¬p ∣ m)
    {z : IntegralRing n} (hsq : z*z = m • z) (hne : integralAction g z ≠ 0) :
    act p g (normalize m z) ≠ 0 := by
  apply act_ne_zero g hm z _ hne
  rw [← integralAction_mul, hsq, integralAction_lift, map_nsmul, ← integralAction_lift]

end IndexGeometry.TOP05.Smith

namespace IndexGeometry.TOP05.Smith
open Equiv
variable {d n : ℕ} {g : Fin d → ℤ} {x : Word d n}

theorem signInt_odd (σ : Perm (Fin n))
    (h : ∀ i j, i < j → σ j < σ i → parity (g (x i)) = 1 ∧ parity (g (x j)) = 1) :
    signInt g σ x = (Perm.sign σ : ℤ) := by
  rw [signInt, Perm.sign_eq_prod_prod_Ioi]
  have hu (s : Finset (Fin n)) (f : Fin n → ℤˣ) : ((∏ i ∈ s, f i : ℤˣ) : ℤ) = ∏ i ∈ s, (f i : ℤ) := map_prod (Units.coeHom ℤ) f s
  simp only [← Finset.prod_pow_eq_pow_sum, hu]
  apply Finset.prod_congr rfl
  intro i _
  rw [show Finset.Ioi i = Finset.univ.filter (fun j => i < j) by ext; simp, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j
  · rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with hs | hs
    · simp [invTerm, hij, hs, hs.not_gt]
    · simp [invTerm, hij, hs, hs.not_gt, (h i j hij hs).1, (h i j hij hs).2]
  simp [invTerm, hij]

/-- A filling by constant even rows followed by odd columns, with all
even positions numbered before all odd positions. -/
structure Filling (g : Fin d → ℤ) (t : Fin n → ℕ × ℕ) (x : Word d n) : Prop where
  inj : Function.Injective t
  sorted : ∀ i j, i < j → parity (g (x i)) ≤ parity (g (x j))
  row : ∀ i j, parity (g (x i)) = 0 → (x i = x j ↔ (t i).1 = (t j).1)
  col : ∀ i j, parity (g (x i)) = 1 → parity (g (x j)) = 1 →
    (x i = x j ↔ (t i).2 = (t j).2)

theorem parity_cases (l : ℤ) : parity l = 0 ∨ parity l = 1 := by
  unfold parity
  omega

variable {t : Fin n → ℕ × ℕ}

theorem Filling.sign (H : Filling g t x) (r c : Perm (Fin n))
    (hr : ∀ i, (t (r i)).1 = (t i).1) (hc : ∀ i, (t (c i)).2 = (t i).2)
    (hx : x = x ∘ (r*c).symm) :
    signInt g (r*c) x = (Perm.sign c : ℤ) := by
  have he (i) : x (r (c i)) = x i := by
    change x ((r*c) i) = x i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun hx ((r*c) i)
  have hfix (i) (hi : parity (g (x i)) = 0) : c i = i := by
    apply H.inj
    exact Prod.ext ((hr (c i)).symm.trans ((H.row i _ hi).mp (he i).symm).symm) (hc i)
  have hpar (i) : parity (g (x (c i))) = parity (g (x i)) := by
    rcases parity_cases (g (x i)) with hi | hi
    · rw [hfix i hi]
    rcases parity_cases (g (x (c i))) with hj | hj
    · rw [c.injective (hfix (c i) hj)]
    exact hj.trans hi.symm
  have hcx (i) : x (c i) = x i := by
    rcases parity_cases (g (x i)) with hi | hi
    · rw [hfix i hi]
    exact (H.col _ _ ((hpar i).trans hi) hi).mpr (hc i)
  have hrx (i) : x (r i) = x i := by
    obtain ⟨j,rfl⟩ := c.surjective i
    exact (he j).trans (hcx j).symm
  have hrf (i) (hi : parity (g (x i)) = 1) : r i = i := by
    apply H.inj
    exact Prod.ext (hr i) ((H.col _ _ (by rw [hrx,hi]) hi).mp (hrx i))
  have hs : signInt g c x = (Perm.sign c : ℤ) := by
    apply signInt_odd
    intro i j hij hji
    have h1 := H.sorted i j hij
    have h2 := H.sorted _ _ hji
    rw [hpar,hpar] at h2
    rcases parity_cases (g (x i)) with hi | hi
    · rw [hfix i hi, hfix j (by omega)] at hji
      omega
    omega
  have hs' : signInt g r x = 1 := by
    have hz (i j) : invTerm g r x i j = 0 := by
      unfold invTerm
      split
      · rename_i hij
        rcases parity_cases (g (x i)) with hi | hi
        · simp [hi]
        have h1 := H.sorted i j hij.1
        have h2 := parity_cases (g (x j))
        rw [hrf i hi, hrf j (by omega)] at hij
        omega
      rfl
    simp [signInt, hz]
  have hh : x ∘ c.symm = x := by
    funext i
    simpa using (hcx (c.symm i)).symm
  rw [signInt_mul, hh, hs', mul_one, hs]


private theorem expandAction (g : Fin d → ℤ) (R C : Perm (Fin n) → IntegralRing n)
    (x : Word d n) :
    integralAction g ((∑ r, R r) * ∑ c, C c) x x =
    ∑ r, ∑ c, integralAction g (R r * C c) x x := by
  simp only [integralAction_lift, Finset.sum_mul, Finset.mul_sum, map_sum, Matrix.sum_apply]
  exact Finset.sum_comm

theorem filling_exists (g : Fin d → ℤ) (μ : YoungDiagram)
    {e o : ℕ} (E : Fin e ↪ Fin d) (O : Fin o ↪ Fin d)
    (hE : ∀ i, parity (g (E i)) = 0) (hO : ∀ i, parity (g (O i)) = 1)
    (hμ : μ.rowLen e ≤ o) :
    ∃ (f : Fin μ.cells.card ≃ ↥μ.cells) (x : Word d μ.cells.card),
      Filling g (fun i => (f i).val) x := by
  let b := (Fintype.equivFinOfCardEq (Fintype.card_coe μ.cells)).symm
  let r := fun i => (b i).val.1
  let f := (Tuple.sort r).trans b
  let t := fun i => (f i).val
  have hm : Monotone (fun i => (t i).1) := Tuple.monotone_sort r
  have bound (i) (hi : ¬ (t i).1 < e) : (t i).2 < o :=
    lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp (show ((t i).1,(t i).2) ∈ μ from (f i).property))
      ((μ.rowLen_anti e _ (le_of_not_gt hi)).trans hμ)
  let x := fun i => if h : (t i).1 < e then E ⟨_,h⟩ else O ⟨_,bound i h⟩
  have hx (i) : parity (g (x i)) = if (t i).1 < e then 0 else 1 := by
    unfold x
    split <;> simp [hE, hO]
  refine ⟨f,x,fun i j he => f.injective (Subtype.ext he), ?_, ?_, ?_⟩
  · intro i j hij
    rw [hx,hx]
    have h := hm hij.le
    dsimp only at h
    split_ifs <;> omega
  · intro i j hi
    change _ ↔ (t i).1 = (t j).1
    rw [hx] at hi
    have h : (t i).1 < e := by split at hi <;> omega
    by_cases hj : (t j).1 < e
    · simp [x,h,hj,E.injective.eq_iff,Fin.ext_iff]
    have hne : x i ≠ x j := fun he => by
      have hh := congrArg (fun z => parity (g z)) he
      change parity (g (x i)) = parity (g (x j)) at hh
      rw [hx,hx,ite_eq_left h,ite_eq_right hj] at hh
      contradiction
    exact iff_of_false hne (by omega)
  · intro i j hi hj
    change _ ↔ (t i).2 = (t j).2
    rw [hx] at hi hj
    have h : ¬(t i).1 < e := by split at hi <;> omega
    have h' : ¬(t j).1 < e := by split at hj <;> omega
    simp [x,h,h',O.injective.eq_iff,Fin.ext_iff]
theorem Filling.nonzero (H : Filling g t x) :
    integralAction g (rows t * columns t) ≠ 0 := by
  let R := fun r : Perm (Fin n) =>
    if ∀ i, (t (r i)).1 = (t i).1 then MonoidAlgebra.single r (1 : ℤ) else 0
  let C := fun c : Perm (Fin n) =>
    if ∀ i, (t (c i)).2 = (t i).2 then MonoidAlgebra.single c (Perm.sign c : ℤ) else 0
  let F := fun r c => integralAction g (R r * C c) x x
  have hF (r c) : 0 ≤ F r c := by
    dsimp only [F, R, C]
    rw [integralAction_lift]
    split
    · rename_i hr
      split
      · rename_i hc
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.lift_single, Matrix.smul_apply,
          zsmul_eq_mul, one_mul]
        change 0 ≤ (Perm.sign c : ℤ) * (if x = x ∘ (r*c).symm then signInt g (r*c) x else 0)
        split
        · rw [H.sign r c hr hc ‹_›]
          exact mul_self_nonneg _
        simp
      simp
    simp
  have h1 : 0 < F 1 1 := by
    dsimp only [F, R, C]
    rw [integralAction_lift]
    simp [← MonoidAlgebra.one_def]
  have hpos : 0 < ∑ r, ∑ c, F r c := by
    exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hF i j)
      ⟨1, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hF 1 j) ⟨1, Finset.mem_univ _, h1⟩⟩
  intro hz
  have hres := expandAction g R C x
  change integralAction g ((∑ r, R r) * ∑ c, C c) = 0 at hz
  rw [hz, Matrix.zero_apply] at hres
  exact hpos.ne hres

end IndexGeometry.TOP05.Smith

namespace IndexGeometry.TOP05.Smith
variable {p d : ℕ} [hp : Fact p.Prime]

def countParity (g : Fin d → ℤ) (a : ℕ) :=
  Fintype.card {i : Fin d // parity (g i) = a}

def width (p : ℕ) (g : Fin d → ℤ) :=
  countParity g 0 * (p-1) + countParity g 1

def symmetrizer (μ : YoungDiagram) {n : ℕ} (f : Fin n ≃ ↥μ.cells) : IntegralRing n :=
  let t := fun i => (f i).val
  rows t * columns t

theorem staircase_witness (g : Fin d → ℤ) (ho : ∃ i, Odd (g i)) :
    let μ := staircase p (width p g)
    0 < μ.cells.card ∧ ¬ p ∣ hookProduct μ ∧
      ∃ f : Fin μ.cells.card ≃ ↥μ.cells,
        integralAction g (symmetrizer μ f) ≠ 0 ∧ LocalAt p (young μ f) := by
  intro μ
  have hpos : 0 < countParity g 1 := by
    obtain ⟨i,k,hk⟩ := ho
    exact Fintype.card_pos_iff.mpr ⟨⟨i, by unfold parity; omega⟩⟩
  refine ⟨staircase_pos _ (by unfold width; omega), staircase_unit _, ?_⟩
  let B (a : ℕ) := (Fintype.equivFin {i : Fin d // parity (g i) = a}).symm
  let E (a : ℕ) : Fin (countParity g a) ↪ Fin d :=
    ⟨fun i => (B a i).val, fun _ _ h => (B a).injective (Subtype.ext h)⟩
  have he (a : ℕ) (i : Fin (countParity g a)) : parity (g (E a i)) = a :=
    (B a i).property
  obtain ⟨f,x,H⟩ := filling_exists g μ (E 0) (E 1) (he 0) (he 1)
    ((staircase_fits ..).mpr le_rfl)
  exact ⟨f,H.nonzero,young_local _ _⟩

theorem young_idempotent_of_square (g : Fin d → ℤ) (μ : YoungDiagram)
    (f : Fin μ.cells.card ≃ ↥μ.cells) (hm : ¬p ∣ hookProduct μ)
    (hne : integralAction g (symmetrizer μ f) ≠ 0)
    (hsq : symmetrizer μ f * symmetrizer μ f = hookProduct μ • symmetrizer μ f) :
    young μ f * young μ f = young μ f ∧ act p g (young μ f) ≠ 0 :=
  ⟨normalize_sq (m := hookProduct μ) (fun h => hm (h.symm ▸ dvd_zero p)) hsq, normalized_nonzero g hm hsq hne⟩

end IndexGeometry.TOP05.Smith

noncomputable section
namespace IndexGeometry.TOP05.Smith
open Equiv
variable {p d n : ℕ} [hp : Fact p.Prime]

omit hp in
private theorem sum_vanish {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (u : H →* G) (hu : Function.Injective u) (f : G → ℤ)
    (h : ∀ a, (p : ℤ) ∣ ∑ b, f (a * u b)) : (p : ℤ) ∣ ∑ a, f a := by
  classical
  let S := u.range
  let := Fintype.ofFinite (G ⧸ S)
  let e : H ≃ S := (MonoidHom.ofInjective hu).toEquiv
  let v : (G ⧸ S) × H → G := fun x => Quotient.out x.1 * u x.2
  have hs : Function.Surjective v := by
    intro g
    let a : G ⧸ S := QuotientGroup.mk g
    have hh : (Quotient.out a)⁻¹ * g ∈ S := QuotientGroup.eq.mp (Quotient.out_eq' a)
    obtain ⟨b,hb⟩ := hh
    exact ⟨(a,b), by simp [v,hb]⟩
  have hcard : Fintype.card ((G ⧸ S) × H) = Fintype.card G :=
    Fintype.card_congr ((Equiv.prodCongr (Equiv.refl _) e).trans
      Subgroup.groupEquivQuotientProdSubgroup.symm)
  let E := Equiv.ofBijective v ((Fintype.bijective_iff_surjective_and_card v).mpr ⟨hs,hcard⟩)
  rw [← E.sum_comp f, Fintype.sum_prod_type]
  exact Finset.dvd_sum fun a _ => h (Quotient.out a)

variable (g : Fin d → ℤ) (x : Word d n)

theorem sign_conj (σ τ : Perm (Fin n)) (h : x ∘ σ.symm = x) :
    signInt g (τ * σ * τ⁻¹) (x ∘ τ.symm) = signInt g σ x := by
  have he : signInt g τ x ≠ 0 := pow_ne_zero _ (by decide)
  apply mul_left_cancel₀ he
  rw [← signInt_mul, mul_assoc, inv_mul_cancel, mul_one, signInt_mul, h, mul_comm]

theorem sign_swap_odd {i j : Fin n} (hij : i ≠ j)
    (he : x i = x j) (hi : parity (g (x i)) = 1) :
    signInt g (swap i j) x = -1 := by
  let b := fun a => parity (g (x a))
  let τ := (Tuple.sort b).symm
  let σ := τ * swap i j * τ⁻¹
  have hx : x ∘ (swap i j).symm = x := by
    funext a
    simp [swap_apply_def]
    split_ifs <;> simp_all
  rw [← sign_conj g x _ τ hx]
  have hm : Monotone (fun a => parity (g ((x ∘ τ.symm) a))) := Tuple.monotone_sort b
  have hf (a) (ha : parity (g ((x ∘ τ.symm) a)) = 0) : σ a = a := by
    have h1 : τ.symm a ≠ i := fun h => by simp [h,hi] at ha
    have h2 : τ.symm a ≠ j := fun h => by simp [h,← he,hi] at ha
    change τ (swap i j (τ.symm a)) = _
    rw [swap_apply_of_ne_of_ne h1 h2, apply_symm_apply]
  rw [signInt_odd]
  · simp [Perm.sign_swap hij]
  intro a c hac hca
  have h1 := hm hac.le
  have h2 := hm (show σ c ≤ σ a from hca.le)
  have ht (k) : (x ∘ τ.symm) (σ k) = (x ∘ τ.symm) k := by
    change x (τ.symm (τ (swap i j (τ.symm k)))) = _
    rw [symm_apply_apply]
    simpa using congrFun hx (τ.symm k)
  dsimp only at h1 h2
  rw [ht,ht] at h2
  rcases parity_cases (g ((x ∘ τ.symm) a)) with ha|ha
  · change σ c < σ a at hca
    rw [hf a ha,hf c (by omega)] at hca
    omega
  omega

variable (t : Fin n → ℕ × ℕ) (y : Word d n)

def rowEntry (r : Perm (Fin n)) : ℤ :=
  if ∀ i, (t (r i)).1 = (t i).1 then
    if y = x ∘ r.symm then signInt g r x else 0
  else 0

theorem row_sum :
    integralAction g (rows t) y x = ∑ r, rowEntry g x t y r := by
  rw [integralAction_lift, rows, map_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  unfold rowEntry
  split
  · rw [MonoidAlgebra.lift_single, one_smul]
    rfl
  simp

theorem rowEntry_mul (r c : Perm (Fin n))
    (hc : ∀ i, (t (c i)).1 = (t i).1) (hx : ∀ i, x (c i) = x i) :
    rowEntry g x t y (r*c) = signInt g c x * rowEntry g x t y r := by
  have ht : (∀ i, (t ((r*c) i)).1 = (t i).1) ↔ ∀ i, (t (r i)).1 = (t i).1 := by
    constructor
    · intro h i
      obtain ⟨a,rfl⟩ := c.surjective i
      exact (h a).trans (hc a).symm
    exact fun h i => (h (c i)).trans (hc i)
  have he : x ∘ c.symm = x := by
    funext i
    simpa using (hx (c.symm i)).symm
  have he' : x ∘ (r*c).symm = x ∘ r.symm := congrArg (fun z => z ∘ r.symm) he
  simp only [rowEntry, ht, he', signInt_mul, he]
  split_ifs <;> simp

theorem row_zero_neg (c : Perm (Fin n))
    (hc : ∀ i, (t (c i)).1 = (t i).1) (hx : ∀ i, x (c i) = x i)
    (hn : signInt g c x = -1) : integralAction g (rows t) y x = 0 := by
  rw [row_sum]
  have he := Equiv.sum_comp (Equiv.mulRight c) (rowEntry g x t y)
  change (∑ r, rowEntry g x t y (r*c)) = ∑ r, rowEntry g x t y r at he
  simp only [rowEntry_mul g x t y _ c hc hx, hn, neg_one_mul,
    Finset.sum_neg_distrib] at he
  omega

theorem row_zero_odd {i j : Fin n} (hij : i ≠ j) (ht : (t i).1 = (t j).1)
    (he : x i = x j) (hi : parity (g (x i)) = 1) :
    integralAction g (rows t) y x = 0 := by
  apply row_zero_neg g x t y _ _ _ (sign_swap_odd g x hij he hi)
  · intro a
    rw [swap_apply_def]
    split_ifs <;> simp_all
  · intro a
    rw [swap_apply_def]
    split_ifs <;> simp_all

theorem row_dvd_many (s : Finset (Fin n)) (hs : p ≤ s.card)
    (ht : ∀ i ∈ s, ∀ j ∈ s, (t i).1 = (t j).1)
    (he : ∀ i ∈ s, ∀ j ∈ s, x i = x j) :
    (p : ℤ) ∣ integralAction g (rows t) y x := by
  let u : Perm (↥s) →* Perm (Fin n) := Perm.ofSubtype
  have hc (c : Perm (↥s)) (i) : (t (u c i)).1 = (t i).1 := by
    by_cases hi : i ∈ s
    · rw [show u c i = (c ⟨i,hi⟩).val from Perm.ofSubtype_apply_of_mem c hi]
      exact ht _ (c ⟨i,hi⟩).property _ hi
    rw [show u c i = i from Perm.ofSubtype_apply_of_not_mem c hi]
  have hx (c : Perm (↥s)) (i) : x (u c i) = x i := by
    by_cases hi : i ∈ s
    · rw [show u c i = (c ⟨i,hi⟩).val from Perm.ofSubtype_apply_of_mem c hi]
      exact he _ (c ⟨i,hi⟩).property _ hi
    rw [show u c i = i from Perm.ofSubtype_apply_of_not_mem c hi]
  by_cases h : ∃ c, signInt g (u c) x = -1
  · obtain ⟨c,h⟩ := h
    rw [row_zero_neg g x t y _ (hc c) (hx c) h]
    exact dvd_zero _
  have h1 (c) : signInt g (u c) x = 1 := by
    exact (neg_one_pow_eq_or ℤ _).resolve_right (fun he => h ⟨c,he⟩)
  rw [row_sum]
  apply sum_vanish u Perm.ofSubtype_injective
  intro r
  simp only [rowEntry_mul g x t y r _ (hc _) (hx _), h1, one_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_coe, nsmul_eq_mul]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.out.pos hs)) _


def capacity (p : ℕ) (g : Fin d → ℤ) (i : Fin d) :=
  if parity (g i) = 0 then p-1 else 1

omit hp in
theorem width_eq_sum : width p g = ∑ i, capacity p g i := by
  have he (i) : capacity p g i = (if parity (g i) = 0 then 1 else 0) * (p-1) +
      (if parity (g i) = 1 then 1 else 0) := by
    rcases parity_cases (g i) with h | h <;> simp [capacity,h]
  simp only [width, countParity, Fintype.card_subtype, he, Finset.sum_add_distrib,
    ← Finset.sum_mul, Finset.sum_boole, Nat.cast_id]

theorem row_bound (hn : ¬(p : ℤ) ∣ integralAction g (rows t) y x)
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, (t i).1 = 0) (a : Fin d) :
    (s.filter fun i => x i = a).card ≤ capacity p g a := by
  unfold capacity
  split
  · by_contra! h
    apply hn
    apply row_dvd_many g x t y _ (show p ≤ (s.filter fun i => x i = a).card by omega)
    · simp only [Finset.mem_filter]
      exact fun i hi j hj => (hs i hi.1).trans (hs j hj.1).symm
    simp only [Finset.mem_filter]
    exact fun i hi j hj => hi.2.trans hj.2.symm
  · rename_i h
    rw [Finset.card_le_one]
    simp only [Finset.mem_filter]
    intro i hi j hj
    by_contra hij
    apply hn
    rw [row_zero_odd g x t y hij ((hs i hi.1).trans (hs j hj.1).symm)
      (hi.2.trans hj.2.symm) (by rw [hi.2]; exact (parity_cases _).resolve_left h)]
    exact dvd_zero _

theorem row_surjective (hn : ¬(p : ℤ) ∣ integralAction g (rows t) y x)
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, (t i).1 = 0) (hw : width p g ≤ s.card) :
    Function.Surjective x := by
  intro a
  by_contra ha
  have hf : (s.filter fun i => x i = a) = ∅ := by
    ext i
    simp [show x i ≠ a from fun he => ha ⟨i,he⟩]
  rw [width_eq_sum] at hw
  have he : s.card = ∑ b, (s.filter fun i => x i = b).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  apply (not_lt_of_ge hw)
  rw [he]
  apply Finset.sum_lt_sum (fun i _ => row_bound g x t y hn s hs i)
  refine ⟨a, Finset.mem_univ _, ?_⟩
  rw [hf, Finset.card_empty, capacity]
  have := hp.out.two_le
  split <;> omega

theorem action_missing (z : IntegralRing n) (hx : ¬ Function.Surjective x)
    (hy : Function.Surjective y) : integralAction g z y x = 0 := by
  unfold integralAction
  rw [Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro σ _
  split
  · rename_i h
    have he := h ▸ hy
    exact (hx (fun a => by obtain ⟨i,hi⟩ := he a; exact ⟨σ.symm i,hi⟩)).elim
  rfl

theorem staircase_missing (f : Fin n ≃ ↥(staircase p (width p g)).cells)
    (hx : ¬ Function.Surjective x) :
    (p : ℤ) ∣ integralAction g (symmetrizer _ f) y x := by
  let μ := staircase p (width p g)
  let t := fun i => (f i).val
  let s := Finset.univ.filter (fun i => (t i).1 = 0)
  have hs : ∀ i ∈ s, (t i).1 = 0 := fun i hi => (Finset.mem_filter.mp hi).2
  have hw : width p g ≤ s.card := by
    have he : μ.rowLen 0 = width p g := by simp [μ,staircase_row]
    rw [← he, YoungDiagram.rowLen_eq_card]
    have sub : μ.row 0 ⊆ s.image t := by
      intro z hz
      have h := Finset.mem_filter.mp hz
      refine Finset.mem_image.mpr ⟨f.symm ⟨z,h.1⟩, ?_, ?_⟩
      · simp [s,t,h.2]
      simp [t]
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  change (p : ℤ) ∣ integralAction g (rows t * columns t) y x
  rw [integralAction_mul, Matrix.mul_apply]
  apply Finset.dvd_sum
  intro w _
  by_cases h : Function.Surjective w
  · rw [action_missing g x w _ hx h, mul_zero]
    exact dvd_zero _
  exact dvd_mul_of_dvd_left (Classical.byContradiction fun hn => h (row_surjective g w t y hn s hs hw)) _

theorem staircase_vanish (f : Fin n ≃ ↥(staircase p (width p g)).cells)
    (hx : ¬Function.Surjective x) :
    act p g (young _ f) (Pi.single x 1) = 0 := by
  change act p g (normalize _ (symmetrizer _ f)) _ = _
  rw [act_normalize g (staircase_unit _), Matrix.toLin'_apply, Matrix.mulVec_single_one]
  ext w
  rw [Matrix.col_apply, Matrix.smul_apply, Matrix.map_apply,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (staircase_missing g x w f hx), smul_zero,
    Pi.zero_apply]

end IndexGeometry.TOP05.Smith

namespace IndexGeometry.TOP05.Smith
open Equiv MonoidAlgebra
variable {n : ℕ} (t : Fin n → ℕ × ℕ)

def Row (r : Perm (Fin n)) : Prop := ∀ i, (t (r i)).1 = (t i).1
def Col (r : Perm (Fin n)) : Prop := ∀ i, (t (r i)).2 = (t i).2

instance (r : Perm (Fin n)) : Decidable (Row t r) := by unfold Row; infer_instance
instance (r : Perm (Fin n)) : Decidable (Col t r) := by unfold Col; infer_instance

theorem rows_coeff (r : Perm (Fin n)) :
    (rows t).coeff r = if Row t r then 1 else 0 := by
  rw [rows, coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single r]
  · split <;> simp_all [Row]
  · intro a _ ha
    split <;> simp [ha]
  · simp

theorem columns_coeff (r : Perm (Fin n)) :
    (columns t).coeff r = if Col t r then (Perm.sign r : ℤ) else 0 := by
  rw [columns, coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single r]
  · split <;> simp_all [Col]
  · intro a _ ha
    split <;> simp [ha]
  · simp

theorem rows_left {r : Perm (Fin n)} (hr : Row t r) :
    single r (1 : ℤ) * rows t = rows t := by
  ext a
  rw [coeff_single_mul_apply, one_mul, rows_coeff, rows_coeff]
  have h (i) : (t ((r⁻¹ * a) i)).1 = (t (a i)).1 := by
    simpa using (hr (r⁻¹ (a i))).symm
  simp only [Row,h]

theorem columns_right {c : Perm (Fin n)} (hc : Col t c) :
    columns t * single c (1 : ℤ) = (Perm.sign c : ℤ) • columns t := by
  ext a
  rw [coeff_mul_single_apply, mul_one, coeff_smul_apply, smul_eq_mul, columns_coeff, columns_coeff]
  have h : Col t (a * c⁻¹) ↔ Col t a := by
    constructor
    · intro h i
      simpa using (h (c i)).trans (hc i)
    · intro h i
      exact (h (c⁻¹ i)).trans (by simpa using (hc (c⁻¹ i)).symm)
  simp only [h,Perm.sign_mul,Perm.sign_inv,Units.val_mul]
  split <;> simp [mul_comm]

def sandwich (z : IntegralRing n) := rows t * z * columns t

theorem sandwich_coeff (z : IntegralRing n) (r c a : Perm (Fin n))
    (hr : Row t r) (hc : Col t c) :
    (sandwich t z).coeff (r * a * c) = (Perm.sign c : ℤ) * (sandwich t z).coeff a := by
  have h : single r⁻¹ (1 : ℤ) * sandwich t z * single c⁻¹ 1 =
      (Perm.sign c : ℤ) • sandwich t z := by
    have hi : Col t c⁻¹ := fun i => by simpa using (hc (c⁻¹ i)).symm
    have hj : Row t r⁻¹ := fun i => by simpa using (hr (r⁻¹ i)).symm
    rw [sandwich, ← mul_assoc, ← mul_assoc, rows_left t hj, mul_assoc, columns_right t hi,
      Perm.sign_inv, mul_smul_comm]
  have he := congrArg (fun w : IntegralRing n => w.coeff a) h
  simpa only [coeff_mul_single_apply, inv_inv, coeff_single_mul_apply, one_mul, mul_one,
    coeff_smul_apply, smul_eq_mul, mul_assoc] using he

def crossCell (a : Perm (Fin n)) (i : Fin n) := ((t (a i)).1,(t i).2)

theorem sandwich_collision (z : IntegralRing n) (a : Perm (Fin n))
    (h : ¬Function.Injective (crossCell t a)) : (sandwich t z).coeff a = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,he,hij⟩ := h
  have hr : Row t (swap (a i) (a j)) := by
    have hh : (t (a i)).1 = (t (a j)).1 := Prod.mk.inj he |>.1
    intro k
    rw [swap_apply_def]
    split_ifs <;> simp_all
  have hc : Col t (swap i j) := by
    have hh : (t i).2 = (t j).2 := Prod.mk.inj he |>.2
    intro k
    rw [swap_apply_def]
    split_ifs <;> simp_all
  have hz := sandwich_coeff t z _ _ a hr hc
  have hh : swap (a i) (a j) * a * swap i j = a := by
    ext k
    simp [swap_apply_def,a.injective.eq_iff]
    split_ifs <;> simp_all
  rw [hh, Perm.sign_swap hij] at hz
  simp at hz
  omega

variable {p L : ℕ} [hp : Fact p.Prime]
theorem cross_mem (f : Fin n ≃ ↥(staircase p L).cells)
    (a : Perm (Fin n)) (hi : Function.Injective (crossCell (fun i => (f i).val) a)) (i : Fin n) :
    crossCell (fun i => (f i).val) a i ∈ staircase p L := by
  let t := fun i => (f i).val
  let b := crossCell t a
  let w := fun z : ℕ × ℕ => z.1 * (p-1) + z.2
  have he : ∑ k, w (b k) = ∑ k, w (t k) := by
    simp only [b, crossCell, w, Finset.sum_add_distrib]
    rw [Equiv.sum_comp a (fun i => (t i).1 * (p-1))]
  let s := Finset.univ.filter (fun k => b k ∈ (staircase p L).cells)
  have hw (z : ℕ × ℕ) : z ∈ (staircase p L).cells ↔ w z < L := mem_staircase
  have hs : s.image b ⊆ (staircase p L).cells := by
    rintro _ hz
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hk).2
  have heq : ∑ k ∈ s, (L - w (b k)) = ∑ k, (L - w (b k)) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k hk h
    have hh : ¬ b k ∈ (staircase p L).cells := fun hh => h (Finset.mem_filter.mpr ⟨hk,hh⟩)
    exact Nat.sub_eq_zero_of_le (le_of_not_gt (mt (hw _).mpr hh))
  have hle : ∑ k, (L - w (t k)) ≤ ∑ k, (L - w (b k)) := by
    have h1 : ∑ k, (L - w (t k)) + ∑ k, w (t k) = ∑ _ : Fin n, L := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel ((hw _).mp (f k).property).le
    have h2 : ∑ _ : Fin n, L ≤ ∑ k, (L - w (b k)) + ∑ k, w (b k) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => by omega
    omega
  by_contra h
  have hlt : s.image b ⊂ (staircase p L).cells := by
    refine ⟨hs,fun hsub => ?_⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hi, ← Fintype.card_coe, ← Fintype.card_congr f] at hc
    exact (Finset.card_lt_card (show s ⊂ Finset.univ from ⟨Finset.subset_univ _,
      fun H => h (Finset.mem_filter.mp (H (Finset.mem_univ i))).2⟩)).not_ge (by simpa using hc)
  have hh : ∑ z ∈ s.image b, (L - w z) < ∑ z ∈ (staircase p L).cells, (L - w z) := by
    rw [← Finset.sum_sdiff hs]
    apply lt_add_of_pos_left
    exact Finset.sum_pos (fun z hz => Nat.sub_pos_of_lt ((hw _).mp (Finset.mem_sdiff.mp hz).1))
      (Finset.sdiff_nonempty.mpr hlt.2)
  rw [Finset.sum_image hi.injOn, heq] at hh
  have hh' : ∑ k, (L - w (t k)) = ∑ z ∈ (staircase p L).cells, (L - w z) := by
    rw [← Finset.sum_attach (staircase p L).cells]
    exact f.sum_comp (fun z => L - w z.val)
  omega

theorem cross_factor (f : Fin n ≃ ↥(staircase p L).cells)
    (a : Perm (Fin n)) (hi : Function.Injective (crossCell (fun i => (f i).val) a)) :
    ∃ r c, Row (fun i => (f i).val) r ∧ Col (fun i => (f i).val) c ∧ a = r * c := by
  let t := fun i => (f i).val
  let b := fun i => f.symm ⟨crossCell t a i, cross_mem f a hi i⟩
  have hb : Function.Injective b := fun i j h =>
    hi (congrArg Subtype.val (f.symm.injective h))
  let c := Equiv.ofBijective b (Finite.injective_iff_bijective.mp hb)
  have h (i) : t (c i) = crossCell t a i := by simp [t,c,b]
  refine ⟨a*c⁻¹,c,?_,fun i => by change (t (c i)).2 = _; rw [h]; rfl, by simp⟩
  intro i
  obtain ⟨j,rfl⟩ := c.surjective i
  change (t (a (c⁻¹ (c j)))).1 = (t (c j)).1
  rw [show c⁻¹ (c j) = j from c.symm_apply_apply j,h]
  rfl

theorem sandwich_one : sandwich t 1 = rows t * columns t := by simp [sandwich]

theorem rc_identity (ht : Function.Injective t) :
    (rows t * columns t).coeff 1 = 1 := by
  rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp), Finset.sum_eq_single 1]
  · simp [rows_coeff,columns_coeff,Row,Col]
  · intro a _ ha
    rw [rows_coeff, columns_coeff]
    split
    · rename_i h
      split
      · rename_i hc
        exfalso
        apply ha
        apply Equiv.ext
        intro i
        exact ht (Prod.ext (h i) (by simpa using (hc (a i)).symm))
      simp
    simp
  simp

theorem staircase_sandwich (f : Fin n ≃ ↥(staircase p L).cells) (z : IntegralRing n) :
    let t := fun i => (f i).val
    sandwich t z = (sandwich t z).coeff 1 • symmetrizer _ f := by
  intro t
  ext a
  change (sandwich t z).coeff a = (_ • (rows t * columns t) : IntegralRing n).coeff a
  rw [coeff_smul_apply, smul_eq_mul, ← sandwich_one]
  by_cases h : Function.Injective (crossCell t a)
  · obtain ⟨r,c,hr,hc,rfl⟩ := cross_factor f a h
    have ht : Function.Injective t := fun _ _ h => f.injective (Subtype.ext h)
    have hh (w : IntegralRing n) : (sandwich t w).coeff (r*c) =
        (Perm.sign c : ℤ) * (sandwich t w).coeff 1 := by
      simpa using sandwich_coeff t w r c 1 hr hc
    rw [hh, hh 1, sandwich_one, rc_identity _ ht, mul_one, mul_comm]
  rw [sandwich_collision _ _ _ h,sandwich_collision _ _ _ h,mul_zero]

def squareCoeff (μ : YoungDiagram) (f : Fin n ≃ ↥μ.cells) : ℤ :=
  (symmetrizer μ f * symmetrizer μ f).coeff 1

theorem staircase_square (f : Fin n ≃ ↥(staircase p L).cells) :
    symmetrizer _ f * symmetrizer _ f = squareCoeff _ f • symmetrizer _ f := by
  let t := fun i => (f i).val
  have he : symmetrizer _ f * symmetrizer _ f = sandwich t (columns t * rows t) := by
    change rows t * columns t * (rows t * columns t) = _
    simp only [sandwich,mul_assoc]
  rw [squareCoeff,he]
  exact staircase_sandwich f _

end IndexGeometry.TOP05.Smith

noncomputable section
namespace IndexGeometry.TOP05.Smith
open Equiv MonoidAlgebra
variable {n p L : ℕ} [hp : Fact p.Prime]
abbrev Numbering (p L n : ℕ) [Fact p.Prime] := Fin n ≃ ↥(staircase p L).cells
variable (f : Numbering p L n)
def tab (i : Fin n) := (f i).val
def topRow (p L j : ℕ) := (L-1-j)/(p-1)

theorem row_le_top (i : Fin n) : (tab f i).1 ≤ topRow p L (tab f i).2 := by
  have h : (tab f i).1 * (p-1) + (tab f i).2 < L :=
    (mem_staircase (p := p)).mp (f i).property
  have := hp.out.two_le
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

theorem top_bounds (i : Fin n) :
    topRow p L (tab f i).2 * (p-1) + (tab f i).2 < L ∧
    L ≤ (topRow p L (tab f i).2+1) * (p-1) + (tab f i).2 := by
  have h : (tab f i).1 * (p-1) + (tab f i).2 < L :=
    (mem_staircase (p := p)).mp (f i).property
  have := hp.out.two_le
  unfold topRow
  have h1 := Nat.div_mul_le_self (L-1-(tab f i).2) (p-1)
  have h2 := Nat.lt_mul_div_succ (L-1-(tab f i).2) (show 0 < p-1 by omega)
  rw [Nat.mul_comm (p-1)] at h2
  omega

def flipIndex (i : Fin n) : Fin n :=
  f.symm ⟨(topRow p L (tab f i).2 - (tab f i).1, (tab f i).2),
    mem_staircase.mpr (lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _) (top_bounds f i).1)⟩

theorem tab_flip (i : Fin n) :
    tab f (flipIndex f i) = (topRow p L (tab f i).2 - (tab f i).1, (tab f i).2) :=
  congrArg Subtype.val (f.apply_symm_apply _)

theorem tab_inj : Function.Injective (tab f) := fun _ _ h => f.injective (Subtype.ext h)

theorem flip_twice (i : Fin n) : flipIndex f (flipIndex f i) = i := by
  apply tab_inj f
  rw [tab_flip,tab_flip]
  simp [Nat.sub_sub_self (row_le_top f i)]

def reverseCols : Perm (Fin n) := ⟨flipIndex f,flipIndex f,flip_twice f,flip_twice f⟩

def traffic (t : Fin n → ℕ × ℕ) (c : Perm (Fin n)) (i : Fin n) := ((t i).1,(t (c i)).1)

def Small (p : ℕ) (t : Fin n → ℕ × ℕ) (c : Perm (Fin n)) : Prop :=
  ∀ a b : ℕ, (Finset.univ.filter fun i => traffic t c i = (a,b)).card < p

theorem reverse_Col : Col (tab f) (reverseCols f) := by
  intro i
  change (tab f (flipIndex f i)).2 = _
  rw [tab_flip]

theorem reverse_small : Small p (tab f) (reverseCols f) := by
  intro a b
  let s := Finset.univ.filter fun i => traffic (tab f) (reverseCols f) i = (a,b)
  have h (i) (hi : i ∈ s) : (tab f i).1 = a ∧ topRow p L (tab f i).2 = a+b := by
    have he := (Finset.mem_filter.mp hi).2
    change ((tab f i).1,(tab f (flipIndex f i)).1) = (a,b) at he
    rw [tab_flip, Prod.mk.injEq] at he
    have := row_le_top f i
    dsimp only at he
    omega
  let v := fun i => L - 1 - (tab f i).2 - (a+b)*(p-1)
  have hv (i) (hi : i ∈ s) :
      v i < p-1 ∧ v i + (tab f i).2 + (a+b)*(p-1) = L-1 := by
    have hh := top_bounds f i
    rw [(h i hi).2,Nat.succ_mul] at hh
    unfold v
    omega
  have hl : s.card ≤ (Finset.range (p-1)).card := by
    apply Finset.card_le_card_of_injOn v
    · exact fun i hi => Finset.mem_range.mpr (hv i hi).1
    intro i hi j hj he
    apply tab_inj f
    apply Prod.ext ((h i hi).1.trans (h j hj).1.symm)
    have h1 := (hv i hi).2
    have h2 := (hv j hj).2
    omega
  rw [Finset.card_range] at hl
  exact lt_of_le_of_lt hl (Nat.sub_lt hp.out.pos Nat.one_pos)

theorem col_small_eq (c : Perm (Fin n)) (hc : Col (tab f) c)
    (hs : Small p (tab f) c) : c = reverseCols f := by
  suffices h : ∀ a m i, (tab f i).1 = a → topRow p L (tab f i).2 = m →
      (tab f (c i)).1 = m-a by
    apply Equiv.ext
    intro i
    apply tab_inj f
    change _ = tab f (flipIndex f i)
    rw [tab_flip]
    exact Prod.ext (h _ _ i rfl rfl) (hc i)
  intro a
  induction a using Nat.strong_induction_on with
  | h a ha =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m hm =>
      intro i hi ht
      let b := (tab f (c i)).1
      have hbi : b ≤ m := by
        have h := row_le_top f (c i)
        rw [hc i,ht] at h
        exact h
      have ham : a ≤ m := by simpa [hi,ht] using row_le_top f i
      change b = _
      rcases lt_trichotomy b (m-a) with hl|he|hg
      · have hL : (a+b+1)*(p-1) ≤ L := by
          have h := top_bounds f i
          rw [ht] at h
          have := Nat.mul_le_mul_right (p-1) (show a+b+1 ≤ m by omega)
          omega
        let j := fun k : Fin (p-1) => L-1-(a+b)*(p-1)-k.val
        have hj (k) : (a+b)*(p-1)+j k < L ∧ L ≤ (a+b+1)*(p-1)+j k := by
          unfold j
          rw [Nat.succ_mul] at hL ⊢
          omega
        have hmem (k) : (a,j k) ∈ (staircase p L).cells :=
          mem_staircase.mpr (lt_of_le_of_lt
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_right a b)) _) (hj k).1)
        let u := fun k => f.symm ⟨(a,j k),hmem k⟩
        have hu (k) : tab f (u k) = (a,j k) := congrArg Subtype.val (f.apply_symm_apply _)
        have hu' (k) : topRow p L (tab f (u k)).2 = a+b := by
          have h := top_bounds f (u k)
          rw [hu k] at h ⊢
          dsimp only at h ⊢
          have h1 := hj k
          have h2 := hp.out.two_le
          apply le_antisymm
          · by_contra! hz
            have := Nat.mul_le_mul_right (p-1) hz
            rw [Nat.succ_eq_add_one] at this
            omega
          · by_contra! hz
            have := Nat.mul_le_mul_right (p-1) hz
            rw [Nat.succ_eq_add_one] at this
            omega
        let s := Finset.univ.filter fun z => traffic (tab f) c z = (a,b)
        have hcard : (Finset.univ.image u).card = p-1 := by
          rw [Finset.card_image_of_injective, Finset.card_univ,Fintype.card_fin]
          intro k l h
          have hh := (hu k).symm.trans ((congrArg (tab f) h).trans (hu l))
          have he := (Prod.mk.inj hh).2
          unfold j at he
          rw [Nat.succ_mul] at hL
          exact Fin.ext (by omega)
        have hlt : Finset.univ.image u ⊂ s := by
          constructor
          · intro r hr
            obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hr
            have h := hm (a+b) (by omega) (u k) (by rw [hu]) (hu' k)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Prod.ext (by simp [traffic,hu])
              (h.trans (Nat.add_sub_cancel_left a b))⟩
          intro hh
          obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (hh (show i ∈ s from
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,Prod.ext hi rfl⟩))
          have h := hu' k
          rw [hk,ht] at h
          omega
        have h := Finset.card_lt_card hlt
        have hh : s.card < p := hs a b
        omega
      · exact he
      · let k := flipIndex f (c i)
        have hk : tab f k = (m-b,(tab f i).2) := by
          unfold k
          rw [tab_flip,hc i,ht]
        have h := ha (m-b) (by omega) m k (by rw [hk]) (by rw [hk]; exact ht)
        have hki : k = i := by
          apply c.injective
          apply tab_inj f
          apply Prod.ext
          · change _ = b
            omega
          rw [hc k,hc i,hk]
        rw [hki] at hk
        have := congrArg Prod.fst hk
        dsimp only at this
        omega

def keep (u : Fin n → ℕ × ℕ) : Subgroup (Perm (Fin n)) where
  carrier := {r | ∀ i, u (r i) = u i}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb i => (ha (b i)).trans (hb i)
  inv_mem' := fun {a} ha i => by simpa using (ha (a⁻¹ i)).symm

variable {t : Fin n → ℕ × ℕ} {c : Perm (Fin n)}
theorem small_iff : Small p t c ↔ ¬ p ∣ Nat.card (keep (traffic t c)) := by
  classical
  let u := traffic t c
  constructor
  · intro h hd
    obtain ⟨r,hr⟩ := exists_prime_orderOf_dvd_card' p hd
    have hneq : r.val ≠ 1 := by
      intro he
      have := Subgroup.orderOf_coe r
      rw [he,orderOf_one,hr] at this
      exact hp.out.ne_one this.symm
    obtain ⟨i,hi⟩ : ∃ i, r.val i ≠ i := by
      by_contra! hn
      exact hneq (Equiv.ext hn)
    let P := fun j => u j = u i
    have hP (j) : P (r.val j) ↔ P j := by unfold P; rw [show u (r.val j) = u j from r.property j]
    let v := r.val.subtypePerm hP
    have hv : v ^ p = 1 := by
      have he : r.val ^ p = 1 := by rw [← hr, ← Subgroup.orderOf_coe]; exact pow_orderOf_eq_one _
      unfold v
      rw [Perm.subtypePerm_pow]
      apply Equiv.ext
      intro a
      apply Subtype.ext
      change (r.val ^ p) a.val = a.val
      rw [he]; rfl
    have hv' : v ≠ 1 := fun he => hi (congrArg Subtype.val (Equiv.congr_fun he ⟨i,rfl⟩))
    have hh : p ∣ Fintype.card (Perm (Subtype P)) :=
      (orderOf_eq_prime hv hv') ▸ orderOf_dvd_card (x := v)
    rw [Fintype.card_perm,hp.out.dvd_factorial,Fintype.card_subtype] at hh
    exact (h (u i).1 (u i).2).not_ge hh
  · intro h a b
    by_contra! hn
    let P := fun i => u i = (a,b)
    have ht : p ≤ Fintype.card (Subtype P) := by rw [Fintype.card_subtype]; exact hn
    have hm (σ : Perm (Subtype P)) : Perm.ofSubtype σ ∈ keep u := by
      intro i
      by_cases hi : P i
      · rw [Perm.ofSubtype_apply_of_mem σ hi]
        exact (show u (σ ⟨i,hi⟩).val = (a,b) from (σ ⟨i,hi⟩).property).trans
          (show u i = (a,b) from hi).symm
      rw [Perm.ofSubtype_apply_of_not_mem σ hi]
    let v := Perm.ofSubtype.codRestrict (keep u) hm
    have hv : Function.Injective v := fun _ _ he => Perm.ofSubtype_injective (congrArg Subtype.val he)
    apply h
    apply dvd_trans _ (Subgroup.card_dvd_of_injective v hv)
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    exact Nat.dvd_factorial hp.out.pos ht

def matchSet (t : Fin n → ℕ × ℕ) (c d : Perm (Fin n)) :=
  Finset.univ.filter (fun r : Perm (Fin n) => Row t r ∧ Row t (c*r*d))

theorem mem_matches {d r : Perm (Fin n)} :
    r ∈ matchSet t c d ↔ ∀ i, traffic t c (r i) = traffic t d⁻¹ i := by
  rw [matchSet, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨hr,h⟩ i
    exact Prod.ext (hr i) (by simpa [traffic] using h (d⁻¹ i))
  · intro h
    exact ⟨fun i => (Prod.mk.inj (h i)).1,fun i => by
      simpa [traffic] using congrArg Prod.snd (h (d i))⟩

theorem matches_card {d : Perm (Fin n)} (h : (matchSet t c d).Nonempty) :
    (matchSet t c d).card = Nat.card (keep (traffic t c)) := by
  classical
  obtain ⟨r,hr⟩ := h
  rw [mem_matches] at hr
  let s := keep (traffic t c)
  have he : (matchSet t c d).card = (Finset.univ.filter fun a : Perm (Fin n) => a ∈ s).card := by
    apply Finset.card_equiv (Equiv.mulRight r⁻¹)
    intro a
    rw [mem_matches,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    change _ ↔ ∀ i, traffic t c (a (r⁻¹ i)) = traffic t c i
    constructor
    · intro ha i
      rw [ha,← hr]; simp
    intro ha i
    simpa [hr] using ha (r i)
  rw [he, Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (fun a => a ∈ s)).symm

theorem matches_swap (t : Fin n → ℕ × ℕ) (c d : Perm (Fin n)) :
    (matchSet t c d).card = (matchSet t d⁻¹ c⁻¹).card := by
  apply Finset.card_equiv (Equiv.inv _)
  intro a
  rw [mem_matches,mem_matches,inv_inv]
  constructor
  · intro h i
    simpa using (h (a⁻¹ i)).symm
  intro h i
  simpa using (h (a i)).symm

def weight (t : Fin n → ℕ × ℕ) (c d : Perm (Fin n)) : ℤ :=
  if Col t c ∧ Col t d then
    (Perm.sign c : ℤ) * (Perm.sign d : ℤ) * ((matchSet t c d).card : ℤ) else 0

theorem weight_sum (t : Fin n → ℕ × ℕ) :
    (rows t * columns t * (rows t * columns t)).coeff 1 = ∑ c, ∑ d, weight t c d := by
  rw [show rows t * columns t * (rows t * columns t) =
    ∑ c : Perm (Fin n), ∑ d : Perm (Fin n),
      rows t * (if Col t c then single c (Perm.sign c : ℤ) else 0) * rows t *
        (if Col t d then single d (Perm.sign d : ℤ) else 0) from by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]; rfl]
  rw [coeff_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [coeff_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hc : Col t c
  · by_cases hd : Col t d
    · rw [ite_eq_left hc, ite_eq_left hd]
      rw [show rows t * single c (Perm.sign c : ℤ) * rows t * single d (Perm.sign d : ℤ) =
        ∑ r : Perm (Fin n), rows t * single c (Perm.sign c : ℤ) *
          (if Row t r then single r (1 : ℤ) else 0) * single d (Perm.sign d : ℤ) by
            rw [← Finset.sum_mul,← Finset.mul_sum]; rfl]
      rw [coeff_sum,Finsupp.finsetSum_apply,weight,ite_eq_left ⟨hc,hd⟩,matchSet,
        ← Finset.sum_boole,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : Row t r
      · rw [ite_eq_left hr, mul_assoc (rows t), single_mul_single, mul_assoc, single_mul_single,
          coeff_mul_single_apply, one_mul, rows_coeff]
        have he : Row t (c*r*d)⁻¹ ↔ Row t (c*r*d) := by
          constructor
          · intro h i
            simpa using (h ((c*r*d) i)).symm
          · intro h i
            simpa using (h ((c*r*d)⁻¹ i)).symm
        simp only [he]
        by_cases h : Row t (c*r*d) <;> simp [hr,h]
      simp [hr]
    simp [weight,hd]
  simp [weight,hc]

theorem match_dvd (c d : Perm (Fin n)) (hc : Col (tab f) c)
    (h : c ≠ reverseCols f) : p ∣ (matchSet (tab f) c d).card := by
  by_cases hs : (matchSet (tab f) c d).Nonempty
  · rw [matches_card hs]
    by_contra hn
    exact h (col_small_eq f c hc (small_iff.mpr hn))
  rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty]
  exact dvd_zero _

theorem squareCoeff_unit : ¬ (p : ℤ) ∣ squareCoeff _ f := by
  let t := tab f
  let b := reverseCols f
  have hz (c d) (h : c ≠ b ∨ d ≠ b⁻¹) : (weight t c d : ZMod p) = 0 := by
    unfold weight
    split
    · rename_i hc
      have hd : p ∣ (matchSet t c d).card := by
        rcases h with h | h
        · exact match_dvd f c d hc.1 h
        rw [matches_swap]
        exact match_dvd f _ _ (fun i => by simpa using (hc.2 (d⁻¹ i)).symm)
          (fun he => h (inv_eq_iff_eq_inv.mp he))
      simp [(ZMod.natCast_eq_zero_iff ..).mpr hd]
    simp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (((rows t * columns t * (rows t * columns t)).coeff 1 : ℤ) : ZMod p) ≠ 0
  rw [weight_sum, Int.cast_sum, Finset.sum_eq_single b]
  · rw [Int.cast_sum, Finset.sum_eq_single b⁻¹]
    · have hc : Col t b := reverse_Col f
      have hi : Col t b⁻¹ := fun i => by simpa using (hc (b⁻¹ i)).symm
      have hs : (matchSet t b b⁻¹).Nonempty :=
        ⟨1,mem_matches.mpr (by simp)⟩
      have hh : (Perm.sign b : ℤ) * (Perm.sign b⁻¹ : ℤ) = 1 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]; rfl
      rw [weight, ite_eq_left ⟨hc,hi⟩,hh,one_mul,matches_card hs,Int.cast_natCast,
        Ne,ZMod.natCast_eq_zero_iff]
      exact small_iff.mp (reverse_small f)
    · exact fun a _ ha => hz b a (.inr ha)
    simp
  · intro c _ hc
    rw [Int.cast_sum]
    exact Finset.sum_eq_zero fun d _ => hz c d (.inl hc)
  simp

def signedYoung (μ : YoungDiagram) (f : Fin n ≃ ↥μ.cells) :=
  (squareCoeff μ f).sign • symmetrizer μ f

theorem signed_square : signedYoung _ f * signedYoung _ f =
    (squareCoeff _ f).natAbs • signedYoung _ f := by
  rw [signedYoung,smul_mul_assoc,mul_smul_comm,staircase_square,← mul_smul,← mul_smul]
  rw [← natCast_zsmul, ← mul_smul]
  congr 1
  rw [mul_assoc, Int.sign_mul_self, mul_comm]

theorem signed_nonzero {d : ℕ} (g : Fin d → ℤ) (h : integralAction g (symmetrizer _ f) ≠ 0) :
    integralAction g (signedYoung _ f) ≠ 0 := by
  have he : squareCoeff _ f ≠ 0 := fun he => squareCoeff_unit f (by rw [he]; simp)
  rw [signedYoung,integralAction_lift,map_zsmul,← integralAction_lift]
  rcases lt_or_gt_of_ne he with hn|hn
  · simpa [Int.sign_eq_neg_one_of_neg hn] using h
  simpa [Int.sign_eq_one_of_pos hn] using h

theorem signed_unit : ¬p ∣ (squareCoeff _ f).natAbs :=
  mt Int.natCast_dvd.mpr (squareCoeff_unit f)

def projector := normalize (squareCoeff _ f).natAbs (signedYoung _ f)

theorem projector_missing {d : ℕ} (g : Fin d → ℤ)
    (B : Numbering p (width p g) n) (x : Word d n) (hx : ¬Function.Surjective x) :
    act p g (projector B) (Pi.single x 1) = 0 := by
  rw [projector,act_normalize g (signed_unit _),Matrix.toLin'_apply,Matrix.mulVec_single_one]
  ext w
  rw [Matrix.col_apply,Matrix.smul_apply,Matrix.map_apply,signedYoung,integralAction_lift,
    map_zsmul,← integralAction_lift,Matrix.smul_apply,zsmul_eq_mul,Int.cast_mul,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (staircase_missing g x w B hx),mul_zero,smul_zero,
    Pi.zero_apply]

theorem projector_properties {d : ℕ} (g : Fin d → ℤ) (ho : ∃ i, Odd (g i)) :
    ∃ (n : ℕ) (_ : 0 < n) (e : GroupRing n),
      LocalAt p e ∧ e * e = e ∧ act p g e ≠ 0 ∧
      (∀ x : Word d n, ¬ Function.Surjective x → act p g e (Pi.single x 1) = 0) ∧
      ∃ (m : ℕ) (z : IntegralRing n), ¬p ∣ m ∧ z*z = m • z ∧ e = normalize m z := by
  obtain ⟨hpos,_,B,hn,_⟩ := staircase_witness (p := p) g ho
  have h0 : (squareCoeff _ B).natAbs ≠ 0 := fun he => signed_unit B (by rw [he]; simp)
  exact ⟨_,hpos,projector B,normalize_local (signed_unit B) _,
    normalize_sq h0 (signed_square B),normalized_nonzero g (signed_unit B)
      (signed_square B) (signed_nonzero B g hn),projector_missing g B,
    _,_,signed_unit B,signed_square B,rfl⟩

end IndexGeometry.TOP05.Smith
noncomputable section
namespace IndexGeometry.TOP05.Smith
open Equiv
variable {p d n : ℕ} [hp : Fact p.Prime] {g : Fin d → ℤ} (A : Action p g)

abbrev TensorSpace (p d n : ℕ) := Word d n → ZMod p

/-- Relations for the operators of indices strictly below q. -/
def DiagonalLaw (n : ℕ) : Prop :=
  diagonal A n 0 = LinearMap.id ∧
  ∀ i j : ℕ, i < A.q → j < A.q → ∀ x,
    diagonal A n i (diagonal A n j x) =
      if i+j < A.q then (Nat.choose (i+j) i : ZMod p) • diagonal A n (i+j) x else 0

variable {A} {S : Submodule (ZMod p) (TensorSpace p d n)}
variable {r : ℕ} (v : Fin r → TensorSpace p d n)

def translates (A : Action p g) (v : Fin r → TensorSpace p d n) (z : Fin r × Fin A.q) :=
  diagonal A n z.2.val (v z.1)

theorem translates_independent (h : DiagonalLaw A n)
    (hv : LinearIndependent (ZMod p) (fun i => diagonal A n (A.q-1) (v i))) :
    LinearIndependent (ZMod p) (translates A v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  suffices ht : ∀ j : Fin A.q, ∀ i, c (i,j) = 0 from fun z => ht z.2 z.1
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    let k := A.q-1-j.val
    have hk : k < A.q := by unfold k; omega
    have eq : k + j.val = A.q-1 := by unfold k; omega
    have hs := congrArg (diagonal A n k) hc
    rw [map_zero,Fintype.sum_prod_type,map_sum] at hs
    have he (i : Fin r) :
        diagonal A n k (∑ a : Fin A.q, c (i,a) • translates A v (i,a)) =
        (c (i,j) * (Nat.choose (A.q-1) k : ZMod p)) • diagonal A n (A.q-1) (v i) := by
      rw [map_sum,Finset.sum_eq_single j]
      · rw [map_smul, translates, h.2 _ _ hk j.isLt, eq,ite_eq_left (by omega), mul_smul]
      · intro a _ ha
        rcases lt_or_gt_of_ne ha with hl|hg
        · rw [ih _ hl,zero_smul,map_zero]
        rw [map_smul,translates,h.2 _ _ hk a.isLt,ite_eq_right (by omega),smul_zero]
      simp
    simp_rw [he] at hs
    intro i
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hv
      (fun a => c (a,j) * (Nat.choose (A.q-1) k : ZMod p)) hs i)).resolve_right
      (A.topChoose hk)

def Invariant (A : Action p g) (x : TensorSpace p d n) :=
  ∀ k : ℕ, 0 < k → k < A.q → diagonal A n k x = 0

theorem translates_span (h : DiagonalLaw A n)
    (hS : ∀ k < A.q, ∀ x, x ∈ S → diagonal A n k x ∈ S)
    (hv : ∀ i, v i ∈ S)
    (ht : ∀ x ∈ S, Invariant A x →
      x ∈ Submodule.span (ZMod p) (Set.range fun i => diagonal A n (A.q-1) (v i))) :
    Submodule.span (ZMod p) (Set.range (translates A v)) = S := by
  let W := Submodule.span (ZMod p) (Set.range (translates A v))
  have hw : W ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact hS _ z.2.isLt _ (hv _)
  apply le_antisymm hw
  suffices H : ∀ k ≤ A.q, ∀ x ∈ S, (∀ j, k ≤ j → j < A.q → diagonal A n j x = 0) → x ∈ W by
    exact fun x hx => H A.q le_rfl x hx (by intros; omega)
  intro k
  induction k with
  | zero =>
    intro _ x _ hx
    have he := hx 0 le_rfl A.length_pos
    rw [h.1,LinearMap.id_apply] at he
    rw [he]
    exact W.zero_mem
  | succ k ih =>
    intro hk x hx hx'
    have hi : Invariant A (diagonal A n k x) := by
      intro j hj hj'
      rw [h.2 _ _ hj' hk]
      split
      · rw [hx' _ (by omega) ‹_›,smul_zero]
      rfl
    have hm := ht _ (hS k hk x hx) hi
    have hl : ∃ y ∈ W, diagonal A n k y = diagonal A n k x ∧
        ∀ j, k < j → j < A.q → diagonal A n j y = 0 := by
      generalize diagonal A n k x = z at hm ⊢
      induction hm using Submodule.span_induction with
      | zero => exact ⟨0,W.zero_mem,map_zero _,fun _ _ _ => map_zero _⟩
      | add u w _ _ hu hw =>
        obtain ⟨a,ha,ha',ha''⟩ := hu
        obtain ⟨b,hb,hb',hb''⟩ := hw
        exact ⟨_,W.add_mem ha hb,by rw [map_add,ha',hb'],fun j hj hj' =>
          by rw [map_add,ha'' j hj hj',hb'' j hj hj',add_zero]⟩
      | smul c y _ hy =>
        obtain ⟨a,ha,ha',ha''⟩ := hy
        exact ⟨_,W.smul_mem c ha,by rw [map_smul,ha'],fun j hj hj' =>
          by rw [map_smul,ha'' j hj hj',smul_zero]⟩
      | mem z hz =>
        obtain ⟨i,rfl⟩ := hz
        let l : Fin A.q := ⟨A.q-1-k,by omega⟩
        have eq : k + l.val = A.q-1 := by dsimp [l]; omega
        refine ⟨_,W.smul_mem (Nat.choose (A.q-1) k : ZMod p)⁻¹
          (Submodule.subset_span (show translates A v (i,l) ∈ Set.range (translates A v) from ⟨_,rfl⟩)), ?_, ?_⟩
        · rw [map_smul,translates,h.2 _ _ hk l.isLt,eq,ite_eq_left (by omega),
            inv_smul_smul₀ (A.topChoose hk)]
        intro j hj hj'
        rw [map_smul,translates,h.2 _ _ hj' l.isLt,ite_eq_right (by omega),smul_zero]
    obtain ⟨y,hy,he,hy'⟩ := hl
    have hs : x-y ∈ W := by
      apply ih (by omega) _ (S.sub_mem hx (hw hy))
      intro j hj hj'
      rw [map_sub]
      rcases hj.eq_or_lt with rfl|hlt
      · rw [he,sub_self]
      rw [hx' j hlt hj',hy' j hlt hj',sub_self]
    simpa using W.add_mem hs hy

theorem act_homogeneous (g : Fin d → ℤ) (e : GroupRing n) (x : Word d n) :
    Homogeneous g (act p g e (Pi.single x 1)) := by
  refine ⟨∑ i, g (x i),fun y h => ?_⟩
  rw [act,Matrix.toLin'_apply, Matrix.mulVec_single_one,Matrix.col_apply, Matrix.of_apply] at h
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro σ _
  split
  · rename_i he
    exact (hn (by rw [he]; exact Equiv.sum_comp σ.symm (fun i => g (x i)))).elim
  rfl

theorem free_of_invariants (h : DiagonalLaw A n)
    (e : GroupRing n) (hS : ∀ k < A.q, ∀ x, x ∈ LinearMap.range (act p g e) →
        diagonal A n k x ∈ LinearMap.range (act p g e))
    (ht : ∀ x ∈ LinearMap.range (act p g e), Invariant A x →
      ∃ y ∈ LinearMap.range (act p g e), diagonal A n (A.q-1) y = x) :
    FreeImage A (LinearMap.range (act p g e)) := by
  classical
  let E := act p g e
  let D := diagonal A n (A.q-1)
  let f := fun x => D (E (Pi.single x 1))
  obtain ⟨b,hb,hspan,hi⟩ := exists_linearIndependent (ZMod p) (Set.range f)
  let F := (Fintype.equivFin (↥b)).symm
  choose u hu using fun i => hb (F i).property
  let w := fun i => E (Pi.single (u i) 1)
  have he : (fun i => D (w i)) = Subtype.val ∘ F := funext hu
  have hw (i) : w i ∈ LinearMap.range E := ⟨_,rfl⟩
  refine ⟨hS,_,w,fun i => ⟨hw i, act_homogeneous g e _⟩,
    translates_independent w h ?_, translates_span w h hS hw ?_⟩
  · rw [show (fun i => diagonal A n (A.q-1) (w i)) = _ from he]
    exact hi.comp _ F.injective
  intro x hx hin
  obtain ⟨_,⟨y,rfl⟩,rfl⟩ := ht x hx hin
  change D (E y) ∈ Submodule.span _ (Set.range fun i => D (w i))
  rw [he,Set.range_comp,F.surjective.range_eq,Set.image_univ,Subtype.range_coe,hspan]
  have hy : y = ∑ j, y j • (Pi.single j 1 : TensorSpace p d n) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hy,map_sum,map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul,map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
end IndexGeometry.TOP05.Smith
noncomputable section
namespace IndexGeometry.TOP05.Smith
open Equiv
variable {p d n : ℕ} [hp : Fact p.Prime] {g : Fin d → ℤ} (A : Action p g)

theorem parity_cast (l : ℤ) : (parity l : ZMod 2) = (l : ZMod 2) := by
  rw [parity, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  simpa using ZMod.intCast_mod l 2

def crossSignTerm (x : Word d n) (a : Fin n → Fin A.q) (i j : Fin n) :=
  if i < j then parity (g (x i)) * parity A.δ * (a j).val else 0

def crossSign (x : Word d n) (a : Fin n → Fin A.q) : ZMod p :=
  (-1) ^ (∑ i, ∑ j, crossSignTerm A x a i j)

theorem crossSign_pair (x y : Word d n) (a : Fin n → Fin A.q)
    (ha : (∑ i, (a i).val) < A.q)
    (hy : ∀ i, g (y i) = g (x i) + (a i).val * A.δ)
    (σ : Perm (Fin n)) (i j : Fin n) (hij : i < j) :
    (-1 : ZMod p)^invTerm g σ x i j *
      (-1 : ZMod p)^(crossSignTerm A (x ∘ σ.symm) (a ∘ σ.symm) (σ i) (σ j) +
        crossSignTerm A (x ∘ σ.symm) (a ∘ σ.symm) (σ j) (σ i)) =
      (-1 : ZMod p)^invTerm g σ y i j * (-1 : ZMod p)^crossSignTerm A x a i j := by
  rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h|h
  · simp [crossSignTerm,invTerm,h,h.not_gt,hij]
  simp only [crossSignTerm,invTerm,h,h.not_gt,hij,and_self,ite_true,ite_false,
    Function.comp_apply,Equiv.symm_apply_apply,zero_add,← pow_add]
  by_cases hp2 : p = 2
  · subst p
    simp [show (-1 : ZMod 2) = 1 by decide +revert]
  have he : ((a i).val : ZMod 2) * (a j).val * (A.δ : ZMod 2)^2 = 0 := by
    rcases A.kind with hq|⟨_,_,_,hδ⟩
    · have hle : (a i).val + (a j).val ≤ ∑ k, (a k).val := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        exact Nat.add_le_add_left (Finset.single_le_sum (f := fun k => (a k).val) (fun k _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hij.ne',Finset.mem_univ _⟩)) _
      rcases show (a i).val = 0 ∨ (a j).val = 0 by omega with hi|hj <;> simp [*]
    obtain ⟨z,hz⟩ := hδ.resolve_left hp2
    have hh : (A.δ : ZMod 2) = 0 := by
      rw [hz, Int.cast_add, ← two_mul,show (2 : ZMod 2) = 0 by decide,zero_mul]
    simp [hh]
  suffices H : ∀ u v : ℕ, (u : ZMod 2) = (v : ZMod 2) → (-1 : ZMod p)^u = (-1)^v by
    apply H
    simp only [Nat.cast_add,Nat.cast_mul,parity_cast,hy,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    have htwo : (2 : ZMod 2) = 0 := by decide
    linear_combination -he - ((g (x i) : ZMod 2) * (a j).val * (A.δ : ZMod 2)) * htwo
  intro u v huv
  rw [neg_one_pow_eq_pow_mod_two u,neg_one_pow_eq_pow_mod_two v,
    show u % 2 = v % 2 from (ZMod.natCast_eq_natCast_iff ..).mp huv]

theorem crossSign_perm (x y : Word d n) (a : Fin n → Fin A.q)
    (ha : (∑ i, (a i).val) < A.q)
    (hy : ∀ i, g (y i) = g (x i) + (a i).val * A.δ)
    (σ : Perm (Fin n)) :
    koszul p g σ x * crossSign A (x ∘ σ.symm) (a ∘ σ.symm) =
    koszul p g σ y * crossSign A x a := by
  let f := fun i j => crossSignTerm A (x ∘ σ.symm) (a ∘ σ.symm) (σ i) (σ j)
  have hf : (∑ i, ∑ j, crossSignTerm A (x ∘ σ.symm) (a ∘ σ.symm) i j) =
      ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
    rw [← triangle f (by simp [f,crossSignTerm])]
    unfold f
    simp_rw [Equiv.sum_comp σ]
    exact (Equiv.sum_comp σ (fun i => ∑ j, crossSignTerm A (x ∘ σ.symm) (a ∘ σ.symm) i j)).symm
  unfold crossSign koszul
  rw [hf]
  simp only [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j
  · rw [ite_eq_left hij]
    exact crossSign_pair A x y a ha hy σ i j hij
  · simp [crossSignTerm,hij]

def diagMatrix (n k : ℕ) : Matrix (Word d n) (Word d n) (ZMod p) :=
  Matrix.of fun y x =>
    ∑ a : Fin n → Fin A.q, if (∑ i, (a i).val) = k then
      crossSign A x a * ∏ i, A.D (a i).val (y i) (x i) else 0

theorem diagMatrix_perm (k : ℕ) (hk : k < A.q) (x y : Word d n) (σ : Perm (Fin n)) :
    koszul p g σ x * diagMatrix A n k (y ∘ σ.symm) (x ∘ σ.symm) =
    koszul p g σ y * diagMatrix A n k y x := by
  rw [diagMatrix,Matrix.of_apply,Matrix.of_apply,← Equiv.sum_comp
    (σ.arrowCongr (Equiv.refl (Fin A.q))),Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change koszul p g σ x * (if (∑ i, (a (σ.symm i)).val) = k then
    crossSign A (x ∘ σ.symm) (a ∘ σ.symm) *
      ∏ i, A.D (a (σ.symm i)).val (y (σ.symm i)) (x (σ.symm i)) else 0) = _
  rw [Equiv.sum_comp σ.symm (fun i => (a i).val),
      Equiv.prod_comp σ.symm (fun i => A.D (a i).val (y i) (x i))]
  split
  · rename_i ha
    by_cases hz : ∏ i, A.D (a i).val (y i) (x i) = 0
    · simp [hz]
    rw [← mul_assoc,← mul_assoc,crossSign_perm A x y a (by omega) (fun i =>
      A.grade _ _ _ ((Finset.prod_ne_zero_iff.mp hz) i (Finset.mem_univ i)))]
  simp

def signedMatrix (p : ℕ) (g : Fin d → ℤ) (σ : Perm (Fin n)) :
    Matrix (Word d n) (Word d n) (ZMod p) :=
  Matrix.of fun y x => if y = x ∘ σ.symm then koszul p g σ x else 0

theorem signedMatrix_comm (M : Matrix (Word d n) (Word d n) (ZMod p)) (σ : Perm (Fin n))
    (h : ∀ x y, koszul p g σ x * M (y ∘ σ.symm) (x ∘ σ.symm) =
      koszul p g σ y * M y x) :
    M * signedMatrix p g σ = signedMatrix p g σ * M := by
  ext y x
  let z := y ∘ σ
  have hz : z ∘ σ.symm = y := by funext i; simp [z]
  simp only [Matrix.mul_apply,signedMatrix,Matrix.of_apply]
  rw [Finset.sum_eq_single (x ∘ σ.symm), Finset.sum_eq_single z]
  · have he := h x z
    rw [hz] at he
    simpa [hz,mul_comm] using he
  · intro w _ hw
    have hh : y ≠ w ∘ σ.symm := fun he => hw (by funext i; simp [z,he])
    simp [hh]
  · simp
  · intro w _ hw
    simp [hw]
  simp

theorem act_comm (M : Matrix (Word d n) (Word d n) (ZMod p))
    (h : ∀ (σ : Perm (Fin n)) x y, koszul p g σ x * M (y ∘ σ.symm) (x ∘ σ.symm) =
      koszul p g σ y * M y x) (e : GroupRing n) (x : TensorSpace p d n) :
    Matrix.toLin' M (act p g e x) = act p g e (Matrix.toLin' M x) := by
  have he : act p g e = Matrix.toLin' (∑ σ, reduce p (e.coeff σ) • signedMatrix p g σ) := by
    unfold act
    congr 1
    ext i j
    simp only [Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,signedMatrix,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro σ _
    split <;> simp
  rw [he, ← Matrix.toLin'_mul_apply,← Matrix.toLin'_mul_apply, Finset.sum_mul,Finset.mul_sum]
  simp_rw [mul_smul_comm,smul_mul_assoc,fun σ => signedMatrix_comm M σ (h σ)]

theorem diagonal_comm (e : GroupRing n) (k) (hk : k < A.q) (x : TensorSpace p d n) :
    diagonal A n k (act p g e x) = act p g e (diagonal A n k x) :=
  act_comm (diagMatrix A n k) (fun σ x y => diagMatrix_perm A k hk x y σ) e x

theorem diagonal_stable (e : GroupRing n) (k) (hk : k < A.q) (x : TensorSpace p d n)
    (hx : x ∈ LinearMap.range (act p g e)) : diagonal A n k x ∈ LinearMap.range (act p g e) := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_,(diagonal_comm A e k hk y).symm⟩

theorem act_idem {m : ℕ} (hm : ¬p ∣ m) (z : IntegralRing n) (hz : z*z=m • z)
    (x : TensorSpace p d n) :
    act p g (normalize m z) (act p g (normalize m z) x) = act p g (normalize m z) x := by
  have hm' : (m : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp hm
  let M := integralAction g z
  have hsq : M * M = m • M := by
    unfold M
    rw [← integralAction_mul, hz,integralAction_lift,map_nsmul,← integralAction_lift]
  have he : M.map (Int.cast : ℤ → ZMod p) * M.map (Int.cast : ℤ → ZMod p) =
      (m : ZMod p) • M.map (Int.cast : ℤ → ZMod p) := by
    ext i j
    have h := congrArg (fun B : Matrix _ _ ℤ => (B i j : ZMod p)) hsq
    simpa [Matrix.mul_apply, Matrix.map_apply, nsmul_eq_mul] using h
  rw [act_normalize g hm,← Matrix.toLin'_mul_apply,smul_mul_assoc,mul_smul_comm,
    he,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ hm',mul_one]

def box (M : Fin n → Matrix (Fin d) (Fin d) (ZMod p)) :
    Matrix (Word d n) (Word d n) (ZMod p) := Matrix.of fun y x => ∏ i, M i (y i) (x i)

theorem box_mul (M N : Fin n → Matrix (Fin d) (Fin d) (ZMod p)) :
    box M * box N = box (fun i => M i * N i) := by
  ext y x
  simp only [Matrix.mul_apply,box,Matrix.of_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem box_natural (Q : Matrix (Fin d) (Fin d) (ZMod p))
    (hq : ∀ i j, Q i j ≠ 0 → g i = g j)
    (e : GroupRing n) (x : TensorSpace p d n) :
    Matrix.toLin' (box fun _ => Q) (act p g e x) =
    act p g e (Matrix.toLin' (box fun _ => Q) x) := by
  apply act_comm
  intro σ a b
  simp only [box,Matrix.of_apply,Function.comp_apply]
  rw [Equiv.prod_comp σ.symm (fun i => Q (b i) (a i))]
  by_cases he : ∏ i, Q (b i) (a i) = 0
  · simp [he]
  have hh (i) := hq (b i) (a i) (Finset.prod_ne_zero_iff.mp he i (Finset.mem_univ _))
  simp only [koszul,hh]

theorem box_kills (Q : Matrix (Fin d) (Fin d) (ZMod p))
    (hq : ∀ i j, Q i j ≠ 0 → g i = g j)
    (b : Fin d) (hb : ∀ j, Q j b = 0)
    (e : GroupRing n) (he : ∀ x : Word d n, ¬ Function.Surjective x → act p g e (Pi.single x 1) = 0)
    (x : TensorSpace p d n) (hx : x ∈ LinearMap.range (act p g e)) :
    Matrix.toLin' (box fun _ => Q) x = 0 := by
  obtain ⟨y,rfl⟩ := hx
  have hy : y = ∑ j, y j • (Pi.single j 1 : TensorSpace p d n) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hy,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro w _
  rw [map_smul,map_smul]
  by_cases hw : Function.Surjective w
  · obtain ⟨i,hi⟩ := hw b
    have hz : Matrix.toLin' (box (n := n) fun _ => Q) (Pi.single w 1) = 0 := by
      rw [Matrix.toLin'_apply,Matrix.mulVec_single_one]
      ext z
      rw [Matrix.col_apply,box,Matrix.of_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi,hb])
    rw [box_natural Q hq, hz,map_zero,smul_zero]
  rw [he w hw,map_zero,smul_zero]
end IndexGeometry.TOP05.Smith
noncomputable section
namespace IndexGeometry.TOP05.Smith
open Equiv Polynomial
variable {p d n : ℕ} [hp : Fact p.Prime] {g : Fin d → ℤ} (A : Action p g)

def Ordinary : Prop := p = 2 ∨ Even A.δ

theorem crossSign_one (h : Ordinary A) (x : Word d n) (a : Fin n → Fin A.q) :
    crossSign A x a = 1 := by
  rcases h with rfl|⟨k,hk⟩
  · simp [crossSign,show (-1 : ZMod 2) = 1 by decide +revert]
  have hh : parity A.δ = 0 := by unfold parity; omega
  simp [crossSign,crossSignTerm,hh]

variable {R : Type} [CommRing R]
def seriesMatrix (φ : ZMod p →+* R) (u : R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun y x => ∑ i ∈ Finset.range A.q, φ (A.D i y x) * u^i

theorem seriesMatrix_mul (φ : ZMod p →+* R) (u v : R) :
    seriesMatrix A φ u * seriesMatrix A φ v = seriesMatrix A φ (u+v) := by
  ext y x
  simp only [Matrix.mul_apply, seriesMatrix,Matrix.of_apply,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (i j) : (∑ z, φ (A.D i y z) * u^i * (φ (A.D j z x) * v^j)) =
      φ (A.D (i+j) y x) * (u^i * v^j * Nat.choose (i+j) i) := by
    calc
      _ = φ ((A.D i * A.D j) y x) * (u^i * v^j) := by
        simp only [Matrix.mul_apply,map_sum,map_mul,Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by rw [A.mul,Matrix.smul_apply,smul_eq_mul,map_mul,map_natCast]; ring
  simp_rw [show ∀ i, (∑ z, ∑ j ∈ Finset.range A.q, φ (A.D i y z) * u^i *
      (φ (A.D j z x) * v^j)) = ∑ j ∈ Finset.range A.q,
        φ (A.D (i+j) y x) * (u^i * v^j * Nat.choose (i+j) i) from
    fun i => by rw [Finset.sum_comm]; simp_rw [he]]
  let F := fun i k : ℕ => φ (A.D k y x) * (u^i * v^(k-i) * Nat.choose k i)
  have hF (i : ℕ) : (∑ j ∈ Finset.range A.q, F i (i+j)) = ∑ k ∈ Finset.range A.q, F i k := by
    have hs := Finset.sum_range_add (F i) i A.q
    have hz : ∑ k ∈ Finset.range i, F i k = 0 := Finset.sum_eq_zero fun k hk => by
      simp [F,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
    rw [hz,zero_add] at hs
    rw [← hs]
    exact (Finset.sum_subset (Finset.range_mono (Nat.le_add_left ..)) (fun k _ h =>
      by simp [F,A.trunc k (le_of_not_gt (mt Finset.mem_range.mpr h))])).symm
  calc
    _ = ∑ i ∈ Finset.range A.q, ∑ k ∈ Finset.range A.q, F i k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hF]
      simp [F]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [add_pow,Finset.mul_sum]
      exact (Finset.sum_subset (Finset.range_mono (Finset.mem_range.mp hk)) (fun i _ hi =>
        by simp [F,Nat.choose_eq_zero_of_lt (by simp at hi; omega : k < i)])).symm

def tensorSeries (φ : ZMod p →+* R) (u : R) (n : ℕ) :
    Matrix (Word d n) (Word d n) R :=
  Matrix.of fun y x => ∏ i, seriesMatrix A φ u (y i) (x i)

theorem tensorSeries_mul (φ : ZMod p →+* R) (u v : R) (n : ℕ) :
    tensorSeries A φ u n * tensorSeries A φ v n = tensorSeries A φ (u+v) n := by
  ext y x
  simp only [tensorSeries,Matrix.of_apply,Matrix.mul_apply,← seriesMatrix_mul,
    Fintype.prod_sum, Finset.prod_mul_distrib]

def amp (A : Action p g) (y x : Word d n) (a : Fin n → Fin A.q) :=
  ∏ i, A.D (a i) (y i) (x i)
def wt {q : ℕ} (a : Fin n → Fin q) := ∑ i, (a i).val

theorem tensorSeries_apply (φ : ZMod p →+* R) (u : R) (y x : Word d n) :
    tensorSeries A φ u n y x = ∑ a, φ (amp A y x a) * u^(wt a) := by
  have he (i j) : seriesMatrix A φ u i j = ∑ k : Fin A.q, φ (A.D k i j) * u^k.val :=
    (Fin.sum_univ_eq_sum_range (fun k => φ (A.D k i j) * u^k) _).symm
  simp only [tensorSeries,Matrix.of_apply,he,Fintype.prod_sum,Finset.prod_mul_distrib,
    amp,wt,map_prod,Finset.prod_pow_eq_pow_sum]

abbrev doubleC (p : ℕ) : ZMod p →+* (ZMod p)[X][X] := C.comp C

theorem diagMatrix_apply (ho : Ordinary A) (y x : Word d n) (k : ℕ) :
    diagMatrix A n k y x = ∑ a, if wt a = k then amp A y x a else 0 := by
  simp [diagMatrix, crossSign_one A ho, wt,amp]
  rfl

theorem ordinary_mul (ho : Ordinary A) (i j : ℕ) :
    diagMatrix A n i * diagMatrix A n j =
    (Nat.choose (i+j) i : ZMod p) • diagMatrix A n (i+j) := by
  have l (a b : ZMod p) (k m : ℕ) :
      (((doubleC p a * X^k) * (doubleC p b * (C X)^m)).coeff i).coeff j =
        (if k = i then a else 0) * (if m = j then b else 0) := by
    rw [show doubleC p a * X^k * (doubleC p b * (C X)^m) =
      C (C (a*b) * X^m) * X^k from by simp [doubleC]; ring,coeff_C_mul_X_pow]
    by_cases h : k = i
    · rw [ite_eq_left h.symm,coeff_C_mul_X_pow]; simp [h,eq_comm]
    simp [h,Ne.symm h]
  have r (a : ZMod p) (k : ℕ) :
      ((doubleC p a * (X+C X)^k).coeff i).coeff j =
      (Nat.choose (i+j) i : ZMod p) * (if k = i+j then a else 0) := by
    rw [doubleC,RingHom.comp_apply, coeff_C_mul, coeff_X_add_C_pow,
      ← map_natCast C,mul_comm (X^_),← mul_assoc,← map_mul,coeff_C_mul_X_pow]
    by_cases h : i ≤ k
    · by_cases hh : k = i+j
      · simp [hh,mul_comm]
      simp [hh,show j ≠ k-i by omega]
    simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h),show k ≠ i+j by omega]
  ext y x
  have h := congrArg (fun M : Matrix (Word d n) (Word d n) (ZMod p)[X][X] =>
    ((M y x).coeff i).coeff j) (tensorSeries_mul A (doubleC p) X (C X) n)
  simp only [Matrix.mul_apply, tensorSeries_apply,Finset.sum_mul,Finset.mul_sum,finsetSum_coeff,l,r] at h
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,diagMatrix_apply A ho,
    Finset.sum_mul,Finset.mul_sum]
  exact h

theorem choose_zero (ho : Ordinary A) (i j : ℕ) (hi : i < A.q) (hj : j < A.q) (hs : A.q ≤ i+j) :
    (Nat.choose (i+j) i : ZMod p) = 0 := by
  obtain ⟨t,ht⟩ : ∃ t : ℕ, A.q = p^t := by
    rcases A.kind with h | ⟨t,_,h,_⟩
    · rcases ho with hp|he
      · exact ⟨1,by rw [pow_one,h.1,hp]⟩
      obtain ⟨m,hm⟩ := he
      obtain ⟨k,hk⟩ := h.2
      omega
    exact ⟨t,h⟩
  let k := i+j-A.q
  have hq : (X+1 : (ZMod p)[X])^A.q = X^A.q + 1 := by
    rw [ht,add_pow_char_pow,one_pow]
  have he : (X+1 : (ZMod p)[X])^(i+j) = (X^A.q+1) * (X+1)^k := by
    rw [← hq,← pow_add,show A.q+k=i+j by unfold k; omega]
  rw [← coeff_X_add_one_pow,he,add_mul,one_mul,coeff_add,coeff_X_pow_mul',
    ite_eq_right hi.not_ge, coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt (show k < i by unfold k; omega)]
  simp

theorem diag_zero : diagMatrix A n 0 = 1 := by
  let a : Fin n → Fin A.q := fun _ => ⟨0,A.length_pos⟩
  ext y x
  rw [diagMatrix,Matrix.of_apply,Finset.sum_eq_single a]
  · by_cases he : y = x
    · subst y
      simp [crossSign,crossSignTerm,a,A.unit]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    have hz : ∏ j, A.D (a j) (y j) (x j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [a,A.unit,hi])
    simp [hz,he]
  · intro b _ hb
    have hh : (∑ i, (b i).val) ≠ 0 := by
      intro h
      apply hb
      funext i
      exact Fin.ext (Nat.eq_zero_of_le_zero (h ▸ Finset.single_le_sum
        (f := fun i => (b i).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
    rw [ite_eq_right hh]
  simp

theorem ordinary_law (ho : Ordinary A) : DiagonalLaw A n := by
  constructor
  · change Matrix.toLin' (diagMatrix A n 0) = _
    rw [diag_zero,Matrix.toLin'_one]
  intro i j hi hj x
  change Matrix.toLin' (diagMatrix A n i) (Matrix.toLin' (diagMatrix A n j) x) = _
  rw [← Matrix.toLin'_mul_apply,ordinary_mul A ho,map_smul,LinearMap.smul_apply]
  split
  · rfl
  · rw [choose_zero A ho i j hi hj (by omega),zero_smul]


/-- Replace one tensor slot by a linear operator. -/
def slot {R : Type} [CommRing R] (i : Fin n) (M : Matrix (Fin d) (Fin d) R) :
    Matrix (Word d n) (Word d n) R := Matrix.of fun y x =>
  ∏ j, (if j = i then M else 1 : Matrix (Fin d) (Fin d) R) (y j) (x j)

theorem slot_apply {R : Type} [CommRing R] (i : Fin n) (M : Matrix (Fin d) (Fin d) R)
    (y x : Word d n) :
    slot i M y x = if ∀ j, j ≠ i → y j = x j then M (y i) (x i) else 0 := by
  rw [slot,Matrix.of_apply]
  by_cases h : ∀ j, j ≠ i → y j = x j
  · rw [ite_eq_left h]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      rw [ite_eq_right hj,h j hj,Matrix.one_apply_eq]
    simp
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨j,hj,he⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj,he])

theorem slot_sub (i : Fin n) (Q : Matrix (Fin d) (Fin d) (ZMod p)) :
    slot i (1-Q) = 1 - slot i Q := by
  ext y x
  rw [Matrix.sub_apply,slot_apply,slot_apply,Matrix.sub_apply,Matrix.one_apply,Matrix.one_apply]
  by_cases h : ∀ j, j ≠ i → y j = x j
  · simp only [ite_eq_left h]
    have hh : y i = x i ↔ y = x :=
      ⟨fun he => funext fun j => by by_cases hj : j = i; subst j; exact he; exact h j hj,
        fun he => he ▸ rfl⟩
    simp [hh]
  have hh : y ≠ x := fun he => h (fun _ _ => by rw [he])
  simp [hh,h]

def atDegree {ι : Type} (k : ℕ) (M : Matrix ι ι (ZMod p)[X]) : Matrix ι ι (ZMod p) :=
  Matrix.of fun y x => (M y x).coeff k

theorem degree_mul {ι : Type} [Fintype ι] (k : ℕ) (M N : Matrix ι ι (ZMod p)[X]) :
    atDegree k (M*N) = ∑ ij ∈ Finset.antidiagonal k, atDegree ij.1 M * atDegree ij.2 N := by
  ext y x
  simp only [Matrix.sum_apply,atDegree, Matrix.of_apply,Matrix.mul_apply,finsetSum_coeff,coeff_mul]
  exact Finset.sum_comm

theorem degree_const_mul {ι : Type} [Fintype ι] (k : ℕ) (M : Matrix ι ι (ZMod p))
    (N : Matrix ι ι (ZMod p)[X]) : atDegree k (M.map C * N) = M * atDegree k N := by
  ext y x
  simp only [atDegree, Matrix.of_apply,Matrix.mul_apply,Matrix.map_apply,finsetSum_coeff,coeff_C_mul]

theorem degree_series (k : ℕ) (s : ZMod p) :
    atDegree k (seriesMatrix A C (C s * X)) = s^k • A.D k := by
  ext y x
  simp only [atDegree,seriesMatrix,Matrix.of_apply,finsetSum_coeff,mul_pow,← map_pow,← mul_assoc,
    ← map_mul,coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range,Matrix.smul_apply,smul_eq_mul]
  split
  · exact mul_comm .. 
  · rename_i h
    simp [A.trunc k (le_of_not_gt h)]

theorem degree_tensor (ho : Ordinary A) (k : ℕ) (s : ZMod p) :
    atDegree k (tensorSeries A C (C s * X) n) = s^k • diagMatrix A n k := by
  ext y x
  simp only [atDegree,Matrix.of_apply,tensorSeries_apply,mul_pow,← map_pow,← mul_assoc,
    ← map_mul,finsetSum_coeff,coeff_C_mul_X_pow, Matrix.smul_apply,smul_eq_mul,diagMatrix_apply A ho,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : wt a = k
  · simp [h,mul_comm]
  simp [h,Ne.symm h]

theorem series_zero (φ : ZMod p →+* R) : seriesMatrix A φ 0 = 1 := by
  ext y x
  rw [seriesMatrix,Matrix.of_apply, Finset.sum_eq_single 0]
  · by_cases h : y = x
    · subst y; simp [A.unit]
    simp [A.unit,h]
  · intro i _ hi
    simp [zero_pow hi]
  simp [A.length_pos]

def tensorMat {R : Type} [CommRing R] (M : Fin n → Matrix (Fin d) (Fin d) R) :
    Matrix (Word d n) (Word d n) R := Matrix.of fun y x => ∏ i, M i (y i) (x i)

theorem tensorMat_mul (M N : Fin n → Matrix (Fin d) (Fin d) R) :
    tensorMat M * tensorMat N = tensorMat (fun i => M i * N i) := by
  ext y x
  simp only [Matrix.mul_apply,tensorMat,Matrix.of_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

theorem slot_map (i : Fin n) (M : Matrix (Fin d) (Fin d) (ZMod p)) :
    (slot i M).map C = slot i (M.map C) := by
  ext y x
  rw [Matrix.map_apply,slot_apply,slot_apply]
  split <;> simp

theorem conj_slot (i : Fin n) (M : Matrix (Fin d) (Fin d) (ZMod p)) (t : (ZMod p)[X]) :
    tensorSeries A C (-t) n * ((slot i M).map C * tensorSeries A C t n) =
    slot i (seriesMatrix A C (-t) * (M.map C * seriesMatrix A C t)) := by
  rw [slot_map]
  change tensorMat (fun _ => seriesMatrix A C (-t)) *
    (tensorMat (fun j => if j = i then M.map C else 1) * tensorMat (fun _ => seriesMatrix A C t)) =
    tensorMat (fun j => if j = i then _ else 1)
  rw [tensorMat_mul,tensorMat_mul]
  congr 1
  funext j
  by_cases h : j = i
  · simp [h]
  simp [h, seriesMatrix_mul, series_zero]

theorem degree_slot (i : Fin n) (k : ℕ) (M : Matrix (Fin d) (Fin d) (ZMod p)[X]) :
    atDegree k (slot i M) = slot i (atDegree k M) := by
  ext y x
  rw [atDegree,Matrix.of_apply,slot_apply,slot_apply]
  split <;> simp [atDegree]

def transfer {ι : Type} [Fintype ι] (k : ℕ) (D : ℕ → Matrix ι ι (ZMod p))
    (H : Matrix ι ι (ZMod p)) :=
  ∑ a ∈ Finset.antidiagonal k, ((-1 : ZMod p)^a.1 • D a.1) * (H * D a.2)

theorem transfer_slot (ho : Ordinary A) (i : Fin n) (k : ℕ)
    (H : Matrix (Fin d) (Fin d) (ZMod p)) :
    transfer k (diagMatrix A n) (slot i H) = slot i (transfer k A.D H) := by
  have h := congrArg (atDegree k) (conj_slot A i H X)
  rw [degree_slot,degree_mul, degree_mul] at h
  have h1 (j) : atDegree j (seriesMatrix A C (-X)) = (-1 : ZMod p)^j • A.D j :=
    by simpa using degree_series A j (-1)
  have h2 (j) : atDegree j (seriesMatrix A C X) = A.D j :=
    by simpa using degree_series A j 1
  have h3 (j) : atDegree j (tensorSeries A C (-X) n) = (-1 : ZMod p)^j • diagMatrix A n j :=
    by simpa using degree_tensor (n := n) A ho j (-1)
  have h4 (j) : atDegree j (tensorSeries A C X n) = diagMatrix A n j :=
    by simpa using degree_tensor (n := n) A ho j 1
  simp only [degree_const_mul,h1,h2,h3,h4] at h
  exact h

def Lowering (b : Fin d) (H : Matrix (Fin d) (Fin d) (ZMod p)) : Prop :=
  (∀ y x, H y x ≠ 0 → g x = g y + (A.q-1 : ℕ) * A.δ) ∧
  ∀ k < A.q, ∀ i, (H * A.D k) i b = if k = A.q-1 ∧ i = b then 1 else 0

theorem lowering_exists (ha : HasSummand A) :
    ∃ b H, Lowering A b H := by
  obtain ⟨b,K,hi,_⟩ := A.hasSummand_iff.mp ha
  let v : Fin d → ZMod p := Pi.single b 1
  obtain ⟨l,hl⟩ := (A.orbit v).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let m : Fin A.q := ⟨A.q-1,Nat.sub_lt A.length_pos Nat.one_pos⟩
  let L := LinearMap.toMatrix' l
  let H := Matrix.of fun y x : Fin d => if y = b ∧ g x = g b + m.val * A.δ then L m x else 0
  refine ⟨b,H,?_,?_⟩
  · intro y x h
    simp only [H,Matrix.of_apply] at h
    split at h
    · rename_i h'
      rw [h'.1]
      exact h'.2
    contradiction
  intro k hk i
  have hk' : A.orbit v (Pi.single (⟨k,hk⟩ : Fin A.q) 1) = (A.D k).col b := by
    simp [Action.orbit, Action.op, Pi.single_apply,ite_smul,v,Matrix.toLin'_apply]
  have htop : (L * A.D k) m b = if k = A.q-1 then 1 else 0 := by
    have he := LinearMap.congr_fun hl (Pi.single (⟨k,hk⟩ : Fin A.q) 1)
    rw [LinearMap.comp_apply,hk',LinearMap.id_apply] at he
    have hz : Matrix.toLin' L = l := Matrix.toLin'_toMatrix' l
    change Matrix.toLin' L ((A.D k).col b) m = _
    rw [hz,he,Pi.single_apply]
    simp [m,Fin.ext_iff,eq_comm]
  by_cases hib : i = b
  · subst i
    by_cases he : g b + k * A.δ = g b + m.val * A.δ
    · rw [show (H * A.D k) b b = (L * A.D k) m b by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : A.D k j b = 0
        · simp [hj]
        simp [H,A.grade k j b hj,he]]
      simp [htop]
    have hne : k ≠ A.q-1 := fun h => he (by rw [h])
    rw [ite_eq_right (by simp [hne]),Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : A.D k j b = 0
    · simp [hj]
    simp [H,A.grade k j b hj,he]
  simp [Matrix.mul_apply,H,hib]

theorem transfer_lowering {b H} (hl : Lowering A b H) :
    let P := transfer (A.q-1) A.D H
    (∀ i j, P i j ≠ 0 → g i = g j) ∧ (∀ i, P i b = (1 : Matrix (Fin d) (Fin d) (ZMod p)) i b) := by
  intro P
  constructor
  · intro i j h
    by_contra hne
    apply h
    unfold P transfer
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro a ha
    rw [smul_mul_assoc,Matrix.smul_apply,Matrix.mul_apply]
    suffices he : ∀ k, A.D a.1 i k * (H * A.D a.2) k j = 0 by simp [he]
    intro k
    by_cases hk : A.D a.1 i k = 0
    · simp [hk]
    refine mul_eq_zero_of_right _ ?_
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hh : H k l = 0
    · simp [hh]
    by_cases hd : A.D a.2 l j = 0
    · simp [hd]
    have ht := Finset.mem_antidiagonal.mp ha
    have hsum : ((A.q-1 : ℕ) : ℤ)*A.δ = a.1*A.δ + a.2*A.δ := by
      rw [← ht,Nat.cast_add,add_mul]
    exact (hne (by have := A.grade _ _ _ hk; have := hl.1 _ _ hh; have := A.grade _ _ _ hd; omega)).elim
  intro i
  change (transfer _ _ _) i b = _
  rw [transfer, Matrix.sum_apply,Finset.sum_eq_single (0,A.q-1)]
  · simp only [pow_zero,one_smul,A.unit,one_mul]
    rw [hl.2 _ (Nat.sub_lt A.length_pos Nat.one_pos)]
    simp [Matrix.one_apply]
  · intro a ha hne
    have ht := Finset.mem_antidiagonal.mp ha
    have hne' : a.2 ≠ A.q-1 := fun he => hne (Prod.ext (by omega) he)
    have hp := A.length_pos
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [hl.2 a.2 (by omega),ite_eq_right (by simp [hne']),mul_zero]
  simp

theorem transfer_invariant (H : Matrix (Word d n) (Word d n) (ZMod p))
    (x : TensorSpace p d n) (hx : Invariant A x) :
    Matrix.toLin' (transfer (A.q-1) (diagMatrix A n) H) x ∈
      LinearMap.range (diagonal A n (A.q-1)) := by
  rw [transfer,map_sum,LinearMap.sum_apply,Finset.sum_eq_single (A.q-1,0)]
  · rw [diag_zero, mul_one,smul_mul_assoc, map_smul,LinearMap.smul_apply,
      Matrix.toLin'_mul_apply]
    exact ⟨(-1 : ZMod p)^(A.q-1) • Matrix.toLin' H x, map_smul _ _ _⟩
  · intro a ha hne
    have ht := Finset.mem_antidiagonal.mp ha
    have hp := A.length_pos
    have hpos : 0 < a.2 := by
      by_contra! h
      exact hne (Prod.ext (by omega) (by omega))
    have he : Matrix.toLin' (diagMatrix A n a.2) x = 0 := hx a.2 hpos (by omega)
    rw [Matrix.toLin'_mul_apply,Matrix.toLin'_mul_apply,he,map_zero,map_zero]
  simp

def TraceProperty (n : ℕ) : Prop :=
  ∃ (b : Fin d) (P : Matrix (Fin d) (Fin d) (ZMod p)),
    (∀ i j, P i j ≠ 0 → g i = g j) ∧
    (∀ i, P i b = (1 : Matrix (Fin d) (Fin d) (ZMod p)) i b) ∧
    ∀ (i : Fin n) (x : TensorSpace p d n), Invariant A x →
      Matrix.toLin' (slot i P) x ∈ LinearMap.range (diagonal A n (A.q-1))

theorem ordinary_trace (ho : Ordinary A) (ha : HasSummand A) : TraceProperty A n := by
  obtain ⟨b,H,hl⟩ := lowering_exists A ha
  obtain ⟨hg,hb⟩ := transfer_lowering A hl
  refine ⟨b,_,hg,hb,fun i x hx => ?_⟩
  rw [← transfer_slot A ho]
  exact transfer_invariant A _ x hx

theorem invariant_top (h : DiagonalLaw A n) {x : TensorSpace p d n}
    (hx : x ∈ LinearMap.range (diagonal A n (A.q-1))) : Invariant A x := by
  obtain ⟨y,rfl⟩ := hx
  intro k hk hk'
  rw [h.2 k _ hk' (Nat.sub_lt A.length_pos Nat.one_pos),ite_eq_right (by omega)]

theorem slot_all (Q : Matrix (Fin d) (Fin d) (ZMod p)) (s : Finset (Fin n)) :
    let M := fun i => if i ∈ s then Q else 1
    ∀ i ∉ s, slot i Q * box M = box (fun j => if j ∈ insert i s then Q else 1) := by
  intro M i hi
  change box (fun j => if j = i then Q else 1) * box M = _
  rw [box_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; simp [M,hi]
  simp [M,h]

theorem invariant_lift (h : DiagonalLaw A n) (ht : TraceProperty A n)
    (e : GroupRing n) (he : ∀ x : Word d n, ¬ Function.Surjective x → act p g e (Pi.single x 1) = 0)
    (x : TensorSpace p d n) (hx : x ∈ LinearMap.range (act p g e)) (hi : Invariant A x) :
    x ∈ LinearMap.range (diagonal A n (A.q-1)) := by
  obtain ⟨b,P,hg,hb,hl⟩ := ht
  let Q := 1-P
  let R := LinearMap.range (diagonal A n (A.q-1))
  have hq (i j) (hne : Q i j ≠ 0) : g i = g j := by
    by_contra hij
    apply hne
    have hne' : i ≠ j := fun he => hij (he ▸ rfl)
    have hz : P i j = 0 := Classical.byContradiction fun h => hij (hg i j h)
    simp [Q,hne',hz]
  have hqb (j) : Q j b = 0 := by rw [show Q = 1-P from rfl, Matrix.sub_apply, hb,sub_self]
  let B := fun s : Finset (Fin n) => box (fun j => if j ∈ s then Q else 1)
  have hs (s : Finset (Fin n)) : x - Matrix.toLin' (B s) x ∈ R := by
    induction s using Finset.induction_on with
    | empty =>
      have he' : B ∅ = 1 := by
        ext y w
        by_cases hy : y = w
        · subst y; simp [B,box]
        obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
        simp only [B,box,Matrix.of_apply,Finset.notMem_empty,ite_false, Matrix.one_apply]
        rw [ite_eq_right hy]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [he',Matrix.toLin'_one,LinearMap.id_apply,sub_self]
      exact R.zero_mem
    | @insert i s hni ih =>
      let y := Matrix.toLin' (B s) x
      have hy : Invariant A y := by
        have hn := invariant_top A h ih
        intro k hk hk'
        have he' := hn k hk hk'
        rw [map_sub,hi k hk hk',zero_sub,neg_eq_zero] at he'
        exact he'
      have hh := hl i y hy
      have he' : B (insert i s) = slot i Q * B s := (slot_all Q s i hni).symm
      rw [he',Matrix.toLin'_mul_apply]
      change x - Matrix.toLin' (slot i (1-P)) y ∈ R
      rw [slot_sub,map_sub,LinearMap.sub_apply,Matrix.toLin'_one,LinearMap.id_apply,
        sub_sub_eq_add_sub,add_sub_right_comm]
      exact R.add_mem ih hh
  have hend := hs Finset.univ
  have he' : B Finset.univ = box (n := n) (fun _ => Q) := by simp [B]
  rw [he', box_kills Q hq b hqb e he x hx,sub_zero] at hend
  exact hend

theorem image_free (h : DiagonalLaw A n) (ht : TraceProperty A n)
    (e : GroupRing n) (he : ∀ x : Word d n, ¬ Function.Surjective x → act p g e (Pi.single x 1) = 0)
    (hid : ∀ x, act p g e (act p g e x) = act p g e x) :
    FreeImage A (LinearMap.range (act p g e)) := by
  apply free_of_invariants h e (diagonal_stable A e)
  intro x hx hi
  obtain ⟨y,hy⟩ := invariant_lift A h ht e he x hx hi
  refine ⟨act p g e y,⟨y,rfl⟩,?_⟩
  rw [diagonal_comm A e _ (Nat.sub_lt A.length_pos Nat.one_pos),hy]
  obtain ⟨z,rfl⟩ := hx
  exact hid z
end IndexGeometry.TOP05.Smith

noncomputable section
namespace IndexGeometry.TOP05.Smith
open Equiv
variable {p d n : ℕ} [hp : Fact p.Prime] {g : Fin d → ℤ} (A : Action p g)

def grading (p : ℕ) (g : Fin d → ℤ) : Matrix (Fin d) (Fin d) (ZMod p) :=
  Matrix.diagonal fun i => (-1 : ZMod p)^parity (g i)

theorem grading_mul : grading p g * grading p g = 1 := by
  rw [grading,Matrix.diagonal_mul_diagonal]
  have h (i) : (-1 : ZMod p)^parity (g i) * (-1)^parity (g i) = 1 := by
    rcases parity_cases (g i) with he|he <;> simp [he]
  simp [h]

def Reverses (g : Fin d → ℤ) (M : Matrix (Fin d) (Fin d) (ZMod p)) : Prop :=
  ∀ i j, M i j ≠ 0 → parity (g i) ≠ parity (g j)

theorem grading_anti {M : Matrix (Fin d) (Fin d) (ZMod p)} (h : Reverses g M) :
    M * grading p g = -(grading p g * M) := by
  ext i j
  rw [grading,Matrix.mul_diagonal,Matrix.neg_apply, Matrix.diagonal_mul]
  by_cases he : M i j = 0
  · simp [he]
  have := h i j he
  rcases parity_cases (g i) with hi|hi <;>
    rcases parity_cases (g j) with hj|hj <;> simp_all

def strand (g : Fin d → ℤ) (i : Fin n) (M : Matrix (Fin d) (Fin d) (ZMod p)) (j : Fin n) :=
  if j < i then grading p g else if j = i then M else 1

def superSlot (g : Fin d → ℤ) (i : Fin n) (M : Matrix (Fin d) (Fin d) (ZMod p)) :=
  box (strand g i M)

theorem superSlot_mul (g : Fin d → ℤ) (i : Fin n) (M N : Matrix (Fin d) (Fin d) (ZMod p)) :
    superSlot g i M * superSlot g i N = slot i (M*N) := by
  unfold superSlot
  rw [box_mul]
  change _ = box (fun j => if j = i then M*N else 1)
  congr 1
  funext j
  rcases lt_trichotomy j i with h|rfl|h
  · simp [strand,h,h.ne,grading_mul]
  · simp [strand]
  simp [strand,h.not_gt,h.ne']

theorem superSlot_anti_lt {i j : Fin n} (hij : i < j)
    {M N : Matrix (Fin d) (Fin d) (ZMod p)} (h : Reverses g M) :
    superSlot g i M * superSlot g j N = -(superSlot g j N * superSlot g i M) := by
  unfold superSlot
  rw [box_mul,box_mul]
  ext y x
  rw [Matrix.neg_apply,box,box,Matrix.of_apply,Matrix.of_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have he : strand g i M i * strand g j N i = -(strand g j N i * strand g i M i) := by
    simp [strand,hij,grading_anti h]
  rw [he, Matrix.neg_apply,neg_mul]
  congr 2
  apply Finset.prod_congr rfl
  intro k hk
  have hki := (Finset.mem_erase.mp hk).1
  have hh : strand g i M k * strand g j N k = strand g j N k * strand g i M k := by
    rcases lt_or_gt_of_ne hki with hl|hg
    · simp [strand,hl,hl.trans hij]
    simp [strand,hki,hg.not_gt]
  rw [hh]

theorem superSlot_anti {i j : Fin n} (hij : i ≠ j)
    {M N : Matrix (Fin d) (Fin d) (ZMod p)} (h : Reverses g M) (h' : Reverses g N) :
    superSlot g i M * superSlot g j N = -(superSlot g j N * superSlot g i M) := by
  rcases lt_or_gt_of_ne hij with hl|hg
  · exact superSlot_anti_lt hl h
  rw [superSlot_anti_lt hg h',neg_neg]

theorem odd_reverses (h : Odd A.δ) : Reverses g (A.D 1) := by
  obtain ⟨r,hr⟩ := h
  intro i j hij
  have he := A.grade _ _ _ hij
  simp only [Nat.cast_one,one_mul] at he
  unfold parity
  omega

def singletonDegree (hq : A.q = 2) (i j : Fin n) : Fin A.q :=
  if j = i then ⟨1,by omega⟩ else ⟨0,by omega⟩

omit hp in
theorem singleton_zero (hq : A.q = 2) (i j : Fin n) (h : j ≠ i) :
    (singletonDegree A hq i j).val = 0 := by simp [singletonDegree,h]

omit hp in
theorem singleton_val (hq : A.q = 2) (i : Fin n) :
    (singletonDegree A hq i i).val = 1 := by simp [singletonDegree]

theorem exterior_term (hq : A.q = 2) (ho : Odd A.δ) (i : Fin n) (y x : Word d n) :
    crossSign A x (singletonDegree A hq i) * amp A y x (singletonDegree A hq i) =
      superSlot g i (A.D 1) y x := by
  have hd : parity A.δ = 1 := by obtain ⟨m,hm⟩ := ho; unfold parity; omega
  have hh (j) : ∑ k, crossSignTerm A x (singletonDegree A hq i) j k =
      if j < i then parity (g (x j)) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [crossSignTerm,singleton_val,hd]
    · intro k _ hk
      simp [crossSignTerm,singleton_zero A hq i k hk]
    simp
  unfold crossSign amp superSlot box
  simp_rw [hh]
  rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib,Matrix.of_apply]
  apply Finset.prod_congr rfl
  intro j _
  rcases lt_trichotomy j i with h|rfl|h
  · rw [singleton_zero A hq i j h.ne,A.unit]
    by_cases hy : y j = x j
    · rw [hy, Matrix.one_apply_eq]; simp [strand,grading,h]
    simp [strand,grading,h,hy]
  · simp [strand,singleton_val]
  simp [strand,h.ne',h.not_gt,singleton_zero A hq i j h.ne',A.unit]

theorem exterior_one (hq : A.q = 2) (ho : Odd A.δ) :
    diagMatrix A n 1 = ∑ i, superSlot g i (A.D 1) := by
  ext y x
  rw [diagMatrix,Matrix.of_apply,← Finset.sum_filter,Matrix.sum_apply]
  symm
  apply Finset.sum_bij (fun i _ => singletonDegree A hq i)
  · intro i _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.sum_eq_single i]
    · exact singleton_val A hq i
    · exact fun j _ h => singleton_zero A hq i j h
    simp
  · intro i _ j _ h
    by_contra hne
    have he := congrArg (fun a : Fin n → Fin A.q => (a i).val) h
    simp only [singleton_val,singleton_zero A hq j i hne] at he
    contradiction
  · intro a ha
    have he := (Finset.mem_filter.mp ha).2
    obtain ⟨i,hi⟩ : ∃ i, (a i).val ≠ 0 := by
      by_contra! hz
      simp [hz] at he
    refine ⟨i,Finset.mem_univ _,?_⟩
    funext j
    apply Fin.ext
    by_cases hj : j = i
    · subst j
      rw [singleton_val]
      omega
    rw [singleton_zero A hq i j hj]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he
    have hle := Finset.single_le_sum (f := fun k => (a k).val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
    omega
  exact fun i _ => (exterior_term A hq ho i y x).symm

theorem slot_zero (i : Fin n) :
    slot i (0 : Matrix (Fin d) (Fin d) (ZMod p)) = 0 := by
  ext y x
  simp [slot_apply]

theorem slot_add (i : Fin n) (M N : Matrix (Fin d) (Fin d) (ZMod p)) :
    slot i (M+N) = slot i M + slot i N := by
  ext y x
  rw [Matrix.add_apply,slot_apply,slot_apply,slot_apply]
  split <;> simp

theorem exterior_sq (hq : A.q = 2) (ho : Odd A.δ) :
    diagMatrix A n 1 * diagMatrix A n 1 = 0 := by
  rw [exterior_one A hq ho]
  let S := fun i : Fin n => superSlot g i (A.D 1)
  suffices he : ∀ s : Finset (Fin n), (∑ i ∈ s, S i) * (∑ i ∈ s, S i) = 0 from he _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hz : S i * S i = 0 := by
      unfold S
      rw [superSlot_mul,A.mul,A.trunc _ (by omega),smul_zero,slot_zero]
    have he : S i * ∑ j ∈ s, S j = -((∑ j ∈ s, S j) * S i) := by
      rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj =>
        superSlot_anti (by rintro rfl; contradiction) (odd_reverses A ho) (odd_reverses A ho)
    rw [Finset.sum_insert hi, add_mul,mul_add,mul_add,ih,hz,he,zero_add,add_zero,neg_add_cancel]

theorem exterior_law (hq : A.q = 2) (ho : Odd A.δ) : DiagonalLaw A n := by
  have h0 : diagonal A n 0 = LinearMap.id := by
    change Matrix.toLin' (diagMatrix A n 0) = _
    rw [diag_zero,Matrix.toLin'_one]
  refine ⟨h0,?_⟩
  intro i j hi hj x
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · simp [h0,hj]
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · simp [h0,hi]
  rw [ite_eq_right (by omega)]
  change Matrix.toLin' (diagMatrix A n 1) (Matrix.toLin' (diagMatrix A n 1) x) = _
  rw [← Matrix.toLin'_mul_apply,exterior_sq A hq ho,map_zero,LinearMap.zero_apply]

theorem exterior_transfer (hq : A.q = 2) (ho : Odd A.δ)
    (i : Fin n) {H : Matrix (Fin d) (Fin d) (ZMod p)} (h : Reverses g H) :
    diagMatrix A n 1 * superSlot g i H + superSlot g i H * diagMatrix A n 1 =
    slot i (A.D 1 * H + H * A.D 1) := by
  rw [exterior_one A hq ho, Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
    Finset.sum_eq_single i]
  · rw [superSlot_mul, superSlot_mul,slot_add]
  · intro j _ hj
    rw [superSlot_anti hj (odd_reverses A ho) h,neg_add_cancel]
  simp

theorem exterior_trace (hq : A.q = 2) (ho : Odd A.δ) (ha : HasSummand A) :
    TraceProperty A n := by
  obtain ⟨b,H,hg,hl⟩ := lowering_exists A ha
  have hrev : Reverses g H := by
    intro i j h
    obtain ⟨m,hm⟩ := ho
    have he := hg i j h
    rw [hq] at he
    norm_num at he
    unfold parity
    omega
  have hg' (i j) (h : H i j ≠ 0) : g j = g i + A.δ := by
    simpa [hq] using hg i j h
  have hd (i j) (h : A.D 1 i j ≠ 0) : g i = g j + A.δ := by
    simpa using A.grade 1 i j h
  refine ⟨b,A.D 1 * H + H * A.D 1,?_,?_,?_⟩
  · intro i j h
    by_contra hn
    apply h
    rw [Matrix.add_apply,Matrix.mul_apply, Matrix.mul_apply]
    refine (congrArg₂ (· + ·) (show _ = (0 : ZMod p) from ?_) (show _ = (0 : ZMod p) from ?_)).trans (zero_add _)
    · apply Finset.sum_eq_zero
      intro k _
      by_cases hk : H k j = 0
      · simp [hk]
      have hz : A.D 1 i k = 0 := Classical.byContradiction fun he =>
        hn ((hd i k he).trans (hg' k j hk).symm)
      simp [hz]
    · apply Finset.sum_eq_zero
      intro k _
      by_cases hk : H i k = 0
      · simp [hk]
      have hz : A.D 1 k j = 0 := Classical.byContradiction fun he =>
        hn (by have := hd k j he; have := hg' i k hk; omega)
      simp [hz]
  · intro i
    have hz (j) : H j b = 0 := by
      simpa [A.unit,hq] using hl 0 (by omega) j
    rw [Matrix.add_apply,hl 1 (by omega),Matrix.mul_apply]
    simp [hz,hq,Matrix.one_apply]
  intro i x hx
  have hh : A.q-1 = 1 := by omega
  rw [hh,← exterior_transfer A hq ho i hrev,map_add,LinearMap.add_apply,
    Matrix.toLin'_mul_apply, Matrix.toLin'_mul_apply]
  have hz : Matrix.toLin' (diagMatrix A n 1) x = 0 := hx 1 Nat.one_pos (by omega)
  rw [hz,map_zero,add_zero]
  exact ⟨_,rfl⟩

theorem projector_free (e : GroupRing n)
    (he : ∀ x : Word d n, ¬ Function.Surjective x → act p g e (Pi.single x 1) = 0)
    (hid : ∀ x, act p g e (act p g e x) = act p g e x) (ha : HasSummand A) :
    FreeImage A (LinearMap.range (act p g e)) := by
  rcases A.kind with ⟨hq,ho⟩ | ⟨_,_,_,ho⟩
  · exact image_free A (exterior_law A hq ho) (exterior_trace A hq ho ha) e he hid
  · exact image_free A (ordinary_law A ho) (ordinary_trace A ho ha) e he hid

theorem smithIdempotent : Statement := by
  intro p hp d g _ ho
  obtain ⟨n,hn,e,he,hi,hne,hw,m,z,hm,hz,rfl⟩ := projector_properties (p := p) g ho
  exact ⟨n,hn,_,he,hi,hne,fun A => projector_free A _ hw (act_idem hm z hz)⟩

end IndexGeometry.TOP05.Smith
