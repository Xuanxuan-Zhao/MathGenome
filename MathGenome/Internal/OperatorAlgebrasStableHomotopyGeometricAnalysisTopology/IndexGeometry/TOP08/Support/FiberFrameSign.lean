import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FiberFrameSign
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct

noncomputable section
open IndexGeometry.TOP05.BordismSpec Matrix
open scoped Matrix
namespace IndexGeometry.TOP08.FiberFrameSign
open NormalSpec NormalMapSpec
set_option maxHeartbeats 1200000

variable {d n k : ℕ}

private theorem rotate_val (i : Fin d) (r : ℕ) :
    ((finRotate d ^ r) i).val = (i.val + r) % d := by
  cases d with
  | zero => exact i.elim0
  | succ d =>
    induction r with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate]
      simp only [Fin.ext_iff, Fin.val_last, ih]
      conv_rhs => rw [
        ← Nat.add_assoc, ← Nat.mod_add_mod]
      have := Nat.mod_lt (i.val + r) (Nat.succ_pos d)
      split
      · rename_i h
        rw [h, Nat.mod_self]
      · conv_rhs => rw [Nat.mod_eq_of_lt (by omega)]

private theorem reorder (s : d = n+k) (h : d = k+n) (a : V n) (w : V k) :
    (fun j : Fin d => Fin.append w a (Fin.cast h j)) ∘ (finRotate d ^ k) =
      fun j => Fin.append a w (Fin.cast s j) := by
  subst d
  funext j
  simp only [Function.comp_apply, Fin.cast_refl, id_eq]
  induction j using Fin.addCases with
  | left i =>
    have e : Fin.cast h ((finRotate (n+k) ^ k) (Fin.castAdd k i)) = Fin.natAdd k i := by
      apply Fin.ext
      simp only [Fin.val_cast, rotate_val, Fin.val_castAdd, Fin.val_natAdd]
      rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    rw [e, Fin.append_right, Fin.append_left]
  | right i =>
    have e : Fin.cast h ((finRotate (n+k) ^ k) (Fin.natAdd n i)) = Fin.castAdd n i := by
      apply Fin.ext
      simp only [Fin.val_cast, rotate_val, Fin.val_natAdd, Fin.val_castAdd]
      rw [show n + i.val + k = i.val + (n+k) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [e, Fin.append_left, Fin.append_right]

private theorem transform (s : d = n+k) (h : d = k+n) (ev : Even k)
    (ρ : ℝ) (pos : 0 < ρ) (F : Matrix (Fin d) (Fin d) ℝ) (hf : F.det ≠ 0) :
    ∃ M : Matrix (Fin d) (Fin d) ℝ, M.det ≠ 0 ∧ (0 < M.det ↔ 0 < F.det) ∧
      ∀ (w : V k) (a : V n),
        F *ᵥ (fun j => Fin.append (ρ • a) w (Fin.cast s j)) =
        M *ᵥ (fun j => Fin.append w a (Fin.cast h j)) := by
  let p := finRotate d ^ k
  let t : V d := fun j => if j.val < n then ρ else 1
  have ht : 0 < (diagonal t).det := by
    rw [det_diagonal]
    apply Finset.prod_pos
    intro j _
    unfold t
    split <;> positivity
  have hp : Equiv.Perm.sign p⁻¹ = 1 := by
    rw [Equiv.Perm.sign_inv]
    unfold p
    obtain ⟨l, rfl⟩ := ev
    rw [map_pow, pow_add, ← sq, Int.units_sq]
  refine ⟨(F * diagonal t).submatrix id (⇑(p⁻¹ : Equiv.Perm (Fin d))), ?_, ?_, ?_⟩
  · rw [det_permute', hp, det_mul]
    simpa using mul_ne_zero hf ht.ne'
  · rw [det_permute', hp, det_mul]
    simpa only [Units.val_one, Int.cast_one, one_mul] using (mul_pos_iff_of_pos_right ht (a := F.det))
  · intro w a
    rw [submatrix_mulVec_equiv]
    change _ = (F * diagonal t) *ᵥ ((fun j => Fin.append w a (Fin.cast h j)) ∘ p)
    rw [reorder s h, ← mulVec_mulVec]
    congr 1
    subst d
    funext j
    rw [mulVec_diagonal]
    induction j using Fin.addCases with
    | left i => simp [t, i.isLt]
    | right i => simp [t]

variable {E : Type} [AddCommGroup E] [Module ℝ E]

private theorem frame_action (D : E →ₗ[ℝ] V d) (b : Module.Basis (Fin n) ℝ E)
    (c : Module.Basis (Fin k) ℝ (perp (LinearMap.range D))) (s : d = n+k) :
    let cols := Fin.append (fun i => D (b i)) (fun j => (c j).val)
    let F : Matrix (Fin d) (Fin d) ℝ := fun i j => cols (Fin.cast s j) i
    ∀ (a : V n) (w : V k), F *ᵥ (fun j => Fin.append a w (Fin.cast s j)) =
      D (b.equivFun.symm a) + (c.equivFun.symm w).val := by
  subst d
  intro cols F a w
  funext i
  simp only [mulVec, dotProduct, F, cols, Fin.cast_refl, id_eq, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, Module.Basis.equivFun_symm_apply, map_sum,
    map_smul, Submodule.coe_sum, Submodule.coe_smul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem frame_regular (D : E →ₗ[ℝ] V d) (inj : Function.Injective D)
    (b : Module.Basis (Fin n) ℝ E)
    (c : Module.Basis (Fin k) ℝ (perp (LinearMap.range D))) (s : d = n+k) :
    let cols := Fin.append (fun i => D (b i)) (fun j => (c j).val)
    let F : Matrix (Fin d) (Fin d) ℝ := fun i j => cols (Fin.cast s j) i
    F.det ≠ 0 := by
  subst d
  intro cols F hz
  obtain ⟨v, hn, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let a : V n := v ∘ Fin.castAdd k
  let w : V k := v ∘ Fin.natAdd n
  have he : Fin.append a w = v := Fin.append_castAdd_natAdd
  have eq := frame_action D b c rfl a w
  change F *ᵥ Fin.append a w = _ at eq
  rw [he, hv] at eq
  let z := c.equivFun.symm w
  have neg : (z : V (n+k)) = -D (b.equivFun.symm a) :=
    eq_neg_of_add_eq_zero_right eq.symm
  have ort := z.property z.val (by rw [neg]; exact Submodule.neg_mem _ ⟨_, rfl⟩)
  have zv : z.val = 0 := by
    apply dotProduct_self_eq_zero.mp
    simpa only [JointTopology.Bundles.Frames.pairing, star_trivial, dotProduct] using ort
  have zw : w = 0 := c.equivFun.symm.injective (by
    rw [map_zero]; exact Subtype.ext zv)
  have za : a = 0 := b.equivFun.symm.injective (inj (by
    rw [map_zero, map_zero]
    exact neg_eq_zero.mp (neg.symm.trans zv)))
  apply hn
  rw [← he, za, zw]
  funext i
  induction i using Fin.addCases <;> simp

private theorem normal_coordinates {U W : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] {r j : ℕ}
    (B : Module.Basis (Fin r ⊕ Fin j) ℝ U) (L : U ≃ₗ[ℝ] W) (hk : r+j = k) (w : V k) :
    L ((B.reindex (finSumFinEquiv.trans (finCongr hk))).equivFun.symm w) =
      ((B.map L).reindex finSumFinEquiv).equivFun.symm (fun i => w (Fin.cast hk i)) := by
  subst k
  simp only [Module.Basis.equivFun_symm_apply, map_sum, map_smul,
    Module.Basis.reindex_apply, Module.Basis.map_apply]
  rfl

private theorem append_cast {r m : ℕ} (hk : r = k) (hn : m = n)
    (s : d = r+m) (h : d = k+n) (w : V k) (a : V n) :
    (fun j => Fin.append (fun i => w (Fin.cast hk i)) (fun i => a (Fin.cast hn i))
      (Fin.cast s j)) = fun j => Fin.append w a (Fin.cast h j) := by
  subst k n
  rfl

theorem frame_sign : FiberFrameSignSpec.frameSignType := by
  intro X A n k R ev h x b ρ pos hk B c cols F
  let D := derivative R.M R.b.emb x
  have inj : Function.Injective D := R.b.regular.2.2 x
  have hf : F.det ≠ 0 := frame_regular D inj b c (R.b.size x)
  have s := (R.b.size x).trans (Nat.add_comm _ _)
  obtain ⟨M, hm, hs, act⟩ := transform (R.b.size x) s (hk.symm ▸ ev) ρ pos F hf
  refine ⟨M, hm, hs, ?_⟩
  intro w a
  let u := fun i => a (Fin.cast R.dim i)
  let v := fun i => w (Fin.cast hk i)
  have he := act v u
  rw [append_cast hk R.dim s h w a] at he
  refine Eq.trans ?_ he
  have ha := frame_action D b c (R.b.size x) (ρ • u) v
  refine Eq.trans ?_ ha.symm
  rw [map_smul, map_smul]
  exact congrArg (fun z : normal R.M R.b.emb x => ρ • D (b.equivFun.symm u) + z.val)
    (normal_coordinates B (R.b.iso x).symm hk w)

end IndexGeometry.TOP08.FiberFrameSign
