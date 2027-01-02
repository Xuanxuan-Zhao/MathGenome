import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalSpinForms
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureWordModel
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

noncomputable section
namespace IndexGeometry.GEO12.SignatureWordModel
open Spin LocalSpinForms exteriorPower
open scoped Matrix
set_option maxHeartbeats 800000
variable {n p : ℕ}

lemma coeff_eq (u : Total n) (J : Finset (Fin n)) (h : J.card = p) :
    coeff u J = u p (e ∘ J.orderEmbOfFin h) := by subst p; rfl

def coord : Total n →ₗ[ℂ] (Finset (Fin n) → ℂ) where
  toFun := coeff
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma coord_bij : Function.Bijective (coord (n:=n)) := by
  let b := Pi.basisFun ℝ (Fin n)
  have eb : ⇑b = e := by funext i; simp [b,e]
  constructor
  · intro u v h
    funext q
    apply alternatingMapLinearEquiv.injective
    apply (b.exteriorPower q).ext
    intro J
    rw [basis_apply, ιMulti_family, alternatingMapLinearEquiv_apply_ιMulti,
      alternatingMapLinearEquiv_apply_ιMulti]
    have hh : coeff u J.val = coeff v J.val := congrFun h J.val
    rw [coeff_eq _ _ J.property, coeff_eq v _ J.property] at hh
    rw [eb]
    exact hh
  · intro f
    let u : Total n := fun q => alternatingMapLinearEquiv.symm
      ((b.exteriorPower q).constr ℝ (fun J => f J.val))
    refine ⟨u, ?_⟩
    funext J
    let K : Set.powersetCard (Fin n) J.card := ⟨J,rfl⟩
    have hh := Module.Basis.constr_basis (b.exteriorPower J.card) ℝ (fun s => f s.val) K
    rw [basis_apply, ιMulti_family] at hh
    change coeff u J = _
    unfold coeff u
    rw [alternatingMapLinearEquiv_symm_apply, LinearMap.compAlternatingMap_apply]
    rw [eb] at hh
    exact hh

lemma scale_ne (n : ℕ) : scale n ≠ 0 := by
  have hp : 0 < Fintype.card (Word n) := Fintype.card_pos
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hp)).ne')

lemma equiv_exists (B : Module.Basis (Finset (Fin n)) ℂ (Mat n))
    (hB : ∀ J, B J = word J) :
    ∃ L : Total n ≃ₗ[ℂ] Mat n, ∀ u, L u = transform u := by
  refine ⟨((LinearEquiv.ofBijective coord coord_bij).trans B.equivFun.symm).trans
    (LinearEquiv.smulOfNeZero ℂ _ (scale n) (scale_ne n)), fun u => ?_⟩
  change scale n • (B.equivFun.symm (coeff u)) = _
  simp [Module.Basis.equivFun_symm_apply,hB,transform]

def tuple (q : ℕ) (z : Set.powersetCard (Fin n) q × Equiv.Perm (Fin q)) :=
  (z.1.val.orderEmbOfFin z.1.prop) ∘ z.2

lemma tuple_inj (q : ℕ) : Function.Injective (tuple (n:=n) q) := by
  have rng (z : Set.powersetCard (Fin n) q × Equiv.Perm (Fin q)) :
      Set.range (tuple q z) = ↑z.1.val := by
    rw [tuple,Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
    exact Finset.range_orderEmbOfFin _ z.1.prop
  rintro ⟨J,a⟩ ⟨K,b⟩ h
  have jk : J = K := Subtype.ext (Finset.coe_injective
    ((rng (J,a)).symm.trans ((congrArg Set.range h).trans (rng (K,b)))))
  subst K
  exact Prod.ext rfl (Equiv.ext fun i => (J.val.orderEmbOfFin J.prop).injective (congrFun h i))

lemma tuple_surj (t : Fin p → Fin n) (ht : Function.Injective t) :
    t ∈ Set.range (tuple (n:=n) p) := by
  let J := Finset.univ.image t
  have hj : J.card = p := by simp [J, Finset.card_image_of_injective _ ht]
  let a := J.orderIsoOfFin hj
  let f := fun i => a.symm ⟨t i, by simp [J]⟩
  have hf : Function.Injective f := fun i j h => ht (congrArg Subtype.val (a.symm.injective h))
  refine ⟨(⟨J,hj⟩,Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)),?_⟩
  funext i
  exact congrArg Subtype.val (a.apply_symm_apply ⟨t i, by simp [J]⟩)

lemma degree_pair (u v : Total n) (q : ℕ) :
    (q.factorial : ℂ)⁻¹ * ∑ t : Fin q → Fin n, u q (e ∘ t) * star (v q (e ∘ t)) =
      ∑ J : Set.powersetCard (Fin n) q, coeff u J.val * star (coeff v J.val) := by
  let F := fun t : Fin q → Fin n => u q (e ∘ t) * star (v q (e ∘ t))
  let G := fun J : Set.powersetCard (Fin n) q => coeff u J.val * star (coeff v J.val)
  have H : (∑ z : Set.powersetCard (Fin n) q × Equiv.Perm (Fin q), G z.1) = ∑ t, F t := by
    apply Fintype.sum_of_injective (tuple (n:=n) q) (tuple_inj q)
    · intro t ht
      unfold F
      rw [(u q).map_eq_zero_of_not_injective _ (fun h => ht (tuple_surj t h.of_comp)),zero_mul]
    · rintro ⟨J,a⟩
      simp only [F,G,tuple,coeff_eq _ J.val J.prop,← Function.comp_assoc,AlternatingMap.map_perm]
      rcases Int.units_eq_one_or (Equiv.Perm.sign a) with h|h <;> simp [h]
  change _ * ∑ t, F t = ∑ J, G J
  rw [← H, Fintype.sum_prod_type]
  simp [Fintype.card_perm,← Finset.mul_sum, inv_mul_cancel_left₀
    (by exact_mod_cast (Nat.factorial_pos q).ne' : (q.factorial : ℂ) ≠ 0)]

lemma pairing_coeff (u v : Total n) :
    pairing u v = ∑ J, coeff u J * star (coeff v J) := by
  let d := fun J : Finset (Fin n) => (⟨J.card, by
    have := Finset.card_le_univ J
    simp at this
    omega⟩ : Fin (n+1))
  unfold pairing
  rw [← Finset.sum_fiberwise Finset.univ d]
  apply Finset.sum_congr rfl
  intro q _
  rw [degree_pair]
  symm
  exact Finset.sum_subtype (p := fun J => J ∈ Set.powersetCard (Fin n) q.val) _
    (fun J => by simp [d,Fin.ext_iff,Set.powersetCard]) (fun J => coeff u J * star (coeff v J))

lemma matrixPair_trace (T S : Mat n) : matrixPair T S = Matrix.trace (Sᴴ * T) := by
  simp only [matrixPair,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simp [mul_comm]

lemma scale_sq (n : ℕ) :
    star (scale n) * scale n * (Fintype.card (Word n) : ℂ) = 1 := by
  have hp : 0 < Fintype.card (Word n) := Fintype.card_pos
  rw [scale,star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast,inv_mul_cancel₀ (by exact_mod_cast hp.ne')]

def down (i : Fin n) (u : Total n) : Total n := fun p => (u (p+1)).curryLeft (e i)
def up (i : Fin n) (u : Total n) : Total n
  | 0 => 0
  | p+1 => AlternatingMap.alternatizeUncurryFin
    ((LinearMap.proj i : X n →ₗ[ℝ] ℝ).smulRight (u p))

lemma up_eval (i : Fin n) (u : Total n) (t : Fin (p+1) → X n) :
    up i u (p+1) t = ∑ j : Fin (p+1), ((-1:ℂ)^j.val * (t j i : ℂ)) *
      u p (t ∘ j.succAbove) := by
  rw [up,AlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.real_smul,Function.comp_def,mul_assoc]
  exact Or.inl rfl

lemma action_iff (i : Fin n) (u v : Total n) :
    Action i u v ↔ v = up i u - down i u := by
  constructor
  · rintro ⟨a,b⟩
    funext q
    cases q with
    | zero => simpa only [Pi.sub_apply,up,zero_sub,down] using a
    | succ p =>
      ext t
      rw [b, Pi.sub_apply,sub_apply,up_eval]
      rfl
  · rintro rfl
    constructor
    · simp [up,down]
    · intro p t
      rw [Pi.sub_apply,sub_apply,up_eval]
      rfl

lemma sign_rank (J : Finset (Fin n)) (h : J.card = p) (j : Fin p) :
    sign (J.orderEmbOfFin h j) J = (-1 : ℂ)^j.val := by
  let f := J.orderEmbOfFin h
  have H : J.filter (· < f j) = (Finset.Iio j).image f := by
    have hr : Finset.univ.image f = J := J.image_orderEmbOfFin_univ h
    calc
      _ = (Finset.univ.image f).filter (· < f j) := by rw [hr]
      _ = _ := by
        rw [Finset.filter_image]
        congr 1
        ext x
        simp [f.lt_iff_lt]
  change (-1 : ℂ)^(J.filter (· < f j)).card = _
  rw [H, Finset.card_image_of_injective _ f.injective,Fin.card_Iio]

lemma erase_tuple (J : Finset (Fin n)) (h : J.card = p+1) (j : Fin (p+1))
    (u : Total n) :
    coeff u (J.erase (J.orderEmbOfFin h j)) =
    u p ((e ∘ J.orderEmbOfFin h) ∘ j.succAbove) := by
  let f := J.orderEmbOfFin h
  have hm (l) : f l ∈ J := J.orderEmbOfFin_mem h l
  have hc : (J.erase (f j)).card = p := by rw [Finset.card_erase_of_mem (hm j),h]; rfl
  have ht : f ∘ j.succAbove = (J.erase (f j)).orderEmbOfFin hc :=
    Finset.orderEmbOfFin_unique hc (fun l => Finset.mem_erase.mpr
      ⟨f.injective.ne (j.succAbove_ne l),hm _⟩) (f.strictMono.comp (Fin.strictMono_succAbove j))
  rw [coeff_eq _ _ hc,← ht]
  rfl

lemma coeff_up (i : Fin n) (J : Finset (Fin n)) (u : Total n) :
    coeff (up i u) J = if i ∈ J then sign i J * coeff u (J.erase i) else 0 := by
  generalize h : J.card = q
  cases q with
  | zero =>
    have a := Finset.card_eq_zero.mp h
    subst J
    rw [coeff_eq _ _ h]; rfl
  | succ p =>
    rw [coeff_eq _ _ h, up_eval]
    by_cases hi : i ∈ J
    · rw [ite_eq_left hi]
      obtain ⟨j,rfl⟩ := (show i ∈ Set.range (J.orderEmbOfFin h) by
        rw [Finset.range_orderEmbOfFin]; exact hi)
      rw [sign_rank,erase_tuple,Finset.sum_eq_single j]
      · simp [e]
      · intro l _ hl
        simp [e,
          (J.orderEmbOfFin h).injective.ne (Ne.symm hl)]
      · simp
    · rw [ite_eq_right hi]
      apply Finset.sum_eq_zero
      intro j _
      have a : i ≠ J.orderEmbOfFin h j := fun he => hi (he ▸ J.orderEmbOfFin_mem h j)
      simp [e,a]

lemma coeff_down (i : Fin n) (J : Finset (Fin n)) (u : Total n) :
    coeff (down i u) J = if i ∈ J then 0 else sign i J * coeff u (insert i J) := by
  by_cases hi : i ∈ J
  · rw [ite_eq_left hi]
    obtain ⟨j,hj⟩ := (show i ∈ Set.range (J.orderEmbOfFin rfl) by
      rw [Finset.range_orderEmbOfFin]; exact hi)
    apply (u (J.card+1)).map_eq_zero_of_eq (Matrix.vecCons (e i) (e ∘ J.orderEmbOfFin rfl))
      (i:=0) (j:=j.succ) _ (Fin.succ_ne_zero j |>.symm)
    simp [hj]
  rw [ite_eq_right hi]
  let K := insert i J
  have h : K.card = J.card+1 := Finset.card_insert_of_notMem hi
  obtain ⟨j,hj⟩ := (show i ∈ Set.range (K.orderEmbOfFin h) by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self _ _)
  have hs := sign_rank K h j
  rw [hj] at hs
  have hs' : sign i J = (-1:ℂ)^j.val := by simpa [sign,K,Finset.filter_insert] using hs
  have ht := (u (J.card+1)).neg_one_pow_smul_map_insertNth j (e i)
    (j.removeNth (e ∘ K.orderEmbOfFin h))
  rw [Fin.insertNth_removeNth,show e i = (e ∘ K.orderEmbOfFin h) j by simp [hj],
    Function.update_eq_self] at ht
  have he : (j.removeNth (e ∘ K.orderEmbOfFin h)) = e ∘ J.orderEmbOfFin rfl := by
    have hc : (K.erase (K.orderEmbOfFin h j)) = J := by rw [hj]; exact Finset.erase_insert hi
    have hm (l) : K.orderEmbOfFin h l ∈ K := K.orderEmbOfFin_mem h l
    have H : (K.orderEmbOfFin h) ∘ j.succAbove = J.orderEmbOfFin rfl :=
      Finset.orderEmbOfFin_unique rfl (fun l => by
        apply (show K.erase (K.orderEmbOfFin h j) ⊆ J from hc.le)
        exact Finset.mem_erase.mpr ⟨(K.orderEmbOfFin h).injective.ne (j.succAbove_ne l),hm _⟩)
        ((K.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove j))
    rw [← H]; rfl
  rw [he,Function.comp_apply,hj] at ht
  rw [hs',coeff_eq u _ h]
  simpa only [coeff,down,AlternatingMap.curryLeft_apply_apply,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using ht.symm

lemma sign_insert (i : Fin n) (J : Finset (Fin n)) : sign i (insert i J) = sign i J := by
  simp [sign,Finset.filter_insert]

lemma sign_erase (i : Fin n) (J : Finset (Fin n)) : sign i (J.erase i) = sign i J := by
  simp [sign,Finset.filter_erase,Finset.erase_eq_of_notMem]

def flip (i : Fin n) : Equiv.Perm (Finset (Fin n)) :=
  Function.Involutive.toPerm (toggle i) (by
    intro J
    by_cases h : i ∈ J
    · simp [toggle,h,Finset.insert_erase h]
    · simp [toggle,h])

lemma transform_up_sum (i : Fin n) (u : Total n) :
    transform (up i u) = scale n • ∑ J : Finset (Fin n),
      coeff u J • (if i ∈ J then 0 else sign i J • word (insert i J)) := by
  unfold transform
  congr 1
  symm
  apply Fintype.sum_equiv (flip i)
  intro J
  change _ = coeff (up i u) (toggle i J) • word (toggle i J)
  rw [coeff_up]
  by_cases h : i ∈ J <;> simp [toggle,h,sign_insert,smul_smul,mul_comm]

lemma transform_action_sum (i : Fin n) (u : Total n) :
    transform (up i u - down i u) = scale n • ∑ J : Finset (Fin n),
      coeff u J • (((if i ∈ J then -1 else 1 : ℂ) * sign i J) • word (toggle i J)) := by
  unfold transform
  congr 1
  symm
  apply Fintype.sum_equiv (flip i)
  intro J
  change _ = (coeff (up i u) (toggle i J) - coeff (down i u) (toggle i J)) • word (toggle i J)
  rw [coeff_up,coeff_down]
  by_cases h : i ∈ J
  · simp [toggle,h,sign_erase,Finset.insert_erase h,smul_smul,mul_comm]
  · simp [toggle,h,sign_insert,smul_smul,mul_comm]

def c (i : Fin n) (u : Total n) := up i u - down i u

lemma c_absent (i : Fin n) (u : Total n) (t : Fin p → Fin n) (ht : ∀ j, t j ≠ i) :
    c i u p (e ∘ t) = - u (p+1) (Fin.cons (e i) (e ∘ t)) := by
  have h : up i u p (e ∘ t) = 0 := by
    cases p with
    | zero => rfl
    | succ p =>
      rw [up_eval]
      exact Finset.sum_eq_zero fun j _ => by simp [e, (ht j).symm]
  rw [c,Pi.sub_apply,sub_apply,h,zero_sub]
  rfl

lemma c_present (i : Fin n) (u : Total n) (t : Fin p → Fin n) (ht : ∀ j, t j ≠ i) :
    c i u (p+1) (Fin.cons (e i) (e ∘ t)) = u p (e ∘ t) := by
  have a := ((action_iff i u (c i u)).mpr rfl).2 p (Fin.cons (e i) (e ∘ t))
  rw [a, Finset.sum_eq_single (0 : Fin (p+1)),
    (u (p+2)).map_eq_zero_of_eq _ (i:=0) (j:=Fin.succ 0) (by simp) (by simp),sub_zero]
  · simp [e,Function.comp_def]
  · intro j _ hj
    cases j using Fin.cases with
    | zero => contradiction
    | succ l => simp [e,(ht l).symm]
  · simp

lemma phase_step (p : ℕ) :
    SignatureTrace.phase (p+1) = SignatureTrace.phase p * (-1:ℂ)^p := by
  unfold SignatureTrace.phase
  rw [← pow_add]
  cases p with
  | zero => rfl
  | succ p =>
    congr 1
    simp only [Nat.add_sub_cancel]
    have h : (p+1+1)*(p+1) = (p+1)*p + 2*(p+1) := by ring
    rw [h,Nat.add_mul_div_left _ _ (by decide)]

def pre {q : ℕ} (h : p+q=n) (σ : Equiv.Perm (Fin n)) (i : Fin p) :=
  σ (Fin.cast h (Fin.castAdd q i))
def post {q : ℕ} (h : p+q=n) (σ : Equiv.Perm (Fin n)) (j : Fin q) :=
  σ (Fin.cast h (Fin.natAdd p j))

lemma cons_last_eval (u : Total n) (t : Fin (p+1) → X n) :
    u (p+1) (Fin.cons (t (Fin.last p)) (t ∘ Fin.castSucc)) =
      (-1:ℂ)^p * u (p+1) t := by
  have h := (u (p+1)).neg_one_pow_smul_map_insertNth (Fin.last p)
    (t (Fin.last p)) ((Fin.last p).removeNth t)
  rw [Fin.insertNth_removeNth,Function.update_eq_self] at h
  have ht : (Fin.last p).removeNth t = t ∘ Fin.castSucc := by
    funext i
    change t ((Fin.last p).succAbove i) = _
    simp
  rw [ht] at h
  simpa only [Fin.val_last,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Matrix.vecCons]
    using h.symm

lemma chirality_of_top {k : ℕ} (L : Total n ≃ₗ[ℂ] Mat n)
    (top : ∀ u v : Total n, L v = volumeMatrix n * L u →
      coeff v Finset.univ = Complex.I^(2*k) * coeff u ∅)
    (odd : ∀ u v : Total n, L v = volumeMatrix n * L u →
      ∀ i, L (-(c i v)) = volumeMatrix n * L (c i u))
    (u v : Total n) (hv : L v = volumeMatrix n * L u) :
    Chirality k u v := by
  intro p q h σ
  change v q (e ∘ post h σ) = _ * u p (e ∘ pre h σ)
  induction p generalizing q u v with
  | zero =>
    have hq : q = n := by omega
    subst q
    have po : post h σ = σ := by
      funext j; unfold post; congr 1; ext; simp
    have ep : pre h σ = (∅ : Finset (Fin n)).orderEmbOfFin rfl := by
      funext i; exact Fin.elim0 i
    have en : (id : Fin n → Fin n) = Finset.univ.orderEmbOfFin (Finset.card_fin n) :=
      Finset.orderEmbOfFin_unique _ (fun _ => Finset.mem_univ _) strictMono_id
    have ht := top u v hv
    rw [coeff_eq v _ (Finset.card_fin n),← en,Function.comp_id] at ht
    rw [po,ep,AlternatingMap.map_perm,ht]
    change _ = _ * coeff u ∅
    simp [SignatureTrace.phase,Units.smul_def,mul_assoc,mul_left_comm,mul_comm]
  | succ p ih =>
    let i := pre h σ (Fin.last p)
    have h' : p+(q+1)=n := by omega
    have hi (j) : pre h' σ j ≠ i := by
      unfold i pre
      intro he
      have := congrArg Fin.val (σ.injective he)
      simp at this
      omega
    have hj (j) : post h σ j ≠ i := by
      unfold i post pre
      intro he
      have := congrArg Fin.val (σ.injective he)
      simp at this
      omega
    have ep : e ∘ pre h' σ = (e ∘ pre h σ) ∘ Fin.castSucc := by
      funext j; rfl
    have eq : e ∘ post h' σ = Fin.cons (e i) (e ∘ post h σ) := by
      funext j
      cases j using Fin.cases with
      | zero => simp [post,pre,i]; rfl
      | succ j =>
        rw [Fin.cons_succ,Function.comp_apply,Function.comp_apply]
        unfold post
        congr 2
        ext
        simp
        omega
    have a := ih (c i u) (-(c i v)) (odd u v hv i) (q+1) h'
    rw [Pi.neg_apply,neg_apply,eq,c_present _ _ _ hj,c_absent _ _ _ hi,
      ep,show e i = (e ∘ pre h σ) (Fin.last p) from rfl,cons_last_eval] at a
    rw [phase_step]
    linear_combination -a

lemma chirality_unique {k : ℕ} (u v w : Total n) (hv : Chirality k u v)
    (hw : Chirality k u w) : v = w := by
  funext q
  let b := Pi.basisFun ℝ (Fin n)
  have eb : ⇑b = e := by funext i; simp [b,e]
  apply b.ext_alternating
  intro t ht
  have hq := Fintype.card_le_of_injective _ ht
  simp only [Fintype.card_fin] at hq
  have h : n-q+q=n := by omega
  let R := fun j : Fin q => Fin.cast h (Fin.natAdd (n-q) j)
  have hr : Function.Injective R := fun i j he =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val he : n-q+i.val = n-q+j.val))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair R t hr ht
  have H : v q (e ∘ σ ∘ R) = w q (e ∘ σ ∘ R) :=
    (hv _ _ h σ).trans (hw _ _ h σ).symm
  rw [show (σ ∘ R) = t from funext hσ] at H
  simpa only [eb,Function.comp_def] using H

def infinit (A : Rotation n) (u : Total n) : Total n
  | 0 => 0
  | q+1 => -AlternatingMap.alternatizeUncurryFin ((u (q+1)).curryLeft.comp A.mulVecLin)

lemma infinit_eval (A : Rotation n) (u : Total n) : Infinitesimal A u (infinit A u) := by
  intro q t
  cases q with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero]; rfl
  | succ q =>
    rw [infinit, neg_apply,AlternatingMap.alternatizeUncurryFin_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [LinearMap.comp_apply,Matrix.mulVecLin_apply,AlternatingMap.curryLeft_apply_apply,
      ← AlternatingMap.map_insertNth,Fin.insertNth_removeNth]

lemma infinit_down (A : Rotation n) (u : Total n) (i : Fin n) :
    down i (infinit A u) = infinit A (down i u) -
      ∑ j, complexify A j i • down j u := by
  funext q
  ext t
  have he : A.mulVec (e i) = ∑ j, A j i • e j := by
    ext j
    simp [e,Finset.sum_apply,Pi.single_apply]
  change infinit A u (q+1) (Fin.cons (e i) t) = _
  rw [infinit_eval,Fin.sum_univ_succ,Fin.cons_zero,Fin.update_cons_zero,he,
    Pi.sub_apply,sub_apply,infinit_eval]
  simp only [Fin.cons_succ,← Fin.cons_update]
  have hf : u (q+1) (Fin.cons (∑ j, A j i • e j) t) =
      (∑ j, complexify A j i • down j u : Total n) q t := by
    change ((u (q+1)).curryLeft (∑ j, A j i • e j)) t = _
    rw [map_sum]
    simp [complexify,down,Finset.sum_apply,Complex.real_smul]
  rw [hf,neg_add_rev,sub_eq_add_neg]
  rfl

lemma infinit_rec (A : Rotation n) (D : Total n → Total n)
    (hz : ∀ u, coeff (D u) ∅ = 0)
    (hd : ∀ i u, down i (D u) = D (down i u) - ∑ j, complexify A j i • down j u) :
    ∀ u, D u = infinit A u := by
  intro u
  funext q
  induction q generalizing u with
  | zero =>
    ext t
    have h := hz u
    unfold coeff at h
    rw [Subsingleton.elim t (e ∘ (∅ : Finset (Fin n)).orderEmbOfFin rfl)]
    exact h
  | succ q ih =>
    let b := Pi.basisFun ℝ (Fin n)
    have eb : ⇑b = e := by funext i; simp [b,e]
    apply b.ext_alternating
    intro t _
    rw [eb]
    have h : down (t 0) (D u) q = down (t 0) (infinit A u) q := by
      rw [hd,infinit_down,Pi.sub_apply,Pi.sub_apply,ih]
    have H := DFunLike.congr_fun h (fun i => e (t i.succ))
    have he : Fin.cons (e (t 0)) (fun i : Fin q => e (t i.succ)) = (fun i => e (t i)) := by
      funext i; cases i using Fin.cases <;> simp
    simpa only [down,AlternatingMap.curryLeft_apply_apply,Matrix.vecCons,he] using H

section Pair
variable (hp : ∀ J K : Finset (Fin n), Matrix.trace ((word J)ᴴ * word K) =
    if J = K then (Fintype.card (Word n) : ℂ) else 0)
include hp

lemma trace_coeff (u : Total n) (J : Finset (Fin n)) :
    Matrix.trace ((word J)ᴴ * transform u) =
      scale n * (coeff u J * (Fintype.card (Word n) : ℂ)) := by
  simp only [transform, mul_smul_comm,Matrix.trace_smul,Finset.mul_sum,Matrix.trace_sum,
    hp,smul_eq_mul]
  simp

lemma isometry (u v : Total n) :
    matrixPair (transform u) (transform v) = pairing u v := by
  rw [matrixPair_trace, pairing_coeff]
  conv_lhs => arg 1; lhs; rw [transform,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul,smul_mul_assoc,Finset.sum_mul,Matrix.trace_smul,
    Matrix.trace_sum,trace_coeff hp,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  linear_combination (coeff u J * star (coeff v J)) * scale_sq n

lemma trace_empty (u : Total n) : Matrix.trace (transform u) =
    scale n * (coeff u ∅ * (Fintype.card (Word n) : ℂ)) := by
  have h := trace_coeff hp u ∅
  rw [show word (∅ : Finset (Fin n)) = 1 by simp [word],
    Matrix.conjTranspose_one,one_mul] at h
  exact h

lemma top_value  {k : ℕ} (hu : (word (Finset.univ : Finset (Fin n)))ᴴ * word (Finset.univ : Finset (Fin n)) = 1) (hv : volumeMatrix n =
    Complex.I^(2*k) • word (Finset.univ : Finset (Fin n))) (u v : Total n)
    (h : transform v = volumeMatrix n * transform u) :
    coeff v Finset.univ = Complex.I^(2*k) * coeff u ∅ := by
  have H := trace_coeff hp v Finset.univ
  rw [h,hv,smul_mul_assoc,mul_smul_comm,← Matrix.mul_assoc] at H
  rw [hu,one_mul,Matrix.trace_smul,smul_eq_mul, trace_empty hp] at H
  have hn : (Fintype.card (Word n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  apply mul_right_cancel₀ hn
  apply mul_left_cancel₀ (scale_ne n)
  rw [← H]; ring
end Pair

lemma transform_c (model : moduleModel) (he : Even n) (i : Fin n) (u : Total n) :
    transform (c i u) = generator n i * transform u := by
  rw [c,transform_action_sum,transform,mul_smul_comm,Finset.mul_sum]
  simp only [mul_smul_comm,(model n he).2.1]

lemma vol_word {k : ℕ} (hk : n = 2*(2*k)) (model : moduleModel) (he : Even n) :
    volumeMatrix n = Complex.I^(2*k) • word (Finset.univ : Finset (Fin n)) := by
  rw [(model n he).2.2.2,show Complex.I^(n/2) = Complex.I^(2*k) by congr 1; omega,word]
  have h : (id : Fin n → Fin n) = Finset.univ.orderEmbOfFin (Finset.card_fin n) :=
    Finset.orderEmbOfFin_unique _ (fun _ => Finset.mem_univ _) strictMono_id
  rw [← Finset.listMap_orderEmbOfFin_finRange _ (Finset.card_fin n),← h,List.map_id_fun]; rfl

section Model
variable (L : Total n ≃ₗ[ℂ] Mat n)
  (hf : ∀ u, L u = transform u)
  (hc : ∀ i u, L (c i u) = generator n i * L u)

include hc in
lemma model_action (i : Fin n) (u v : Total n) :
    Action i u v ↔ L v = generator n i * L u := by
  rw [action_iff,← hc,L.injective.eq_iff]; rfl

include hc in
lemma model_chirality {k : ℕ}
    (ht : ∀ u v, L v = volumeMatrix n * L u →
      coeff v Finset.univ = Complex.I^(2*k) * coeff u ∅)
    (ha : ∀ i, volumeMatrix n * generator n i = -(generator n i * volumeMatrix n))
    (u v : Total n) : Chirality k u v ↔ L v = volumeMatrix n * L u := by
  have dir (w : Total n) (hw : L w = volumeMatrix n * L u) : Chirality k u w := by
    refine chirality_of_top L ht ?_ u w hw
    intro a b h i
    rw [map_neg,hc,hc,h,← Matrix.mul_assoc,← Matrix.mul_assoc,ha,neg_mul]
  refine ⟨fun h => ?_,dir v⟩
  obtain ⟨w,hw⟩ := L.surjective (volumeMatrix n * L u)
  rw [chirality_unique u v w h (dir w hw),hw]

def bracket (B T : Mat n) := B*T - T*B

lemma bracket_sub (B T S : Mat n) : bracket B (T-S) = bracket B T - bracket B S := by
  simp only [bracket,mul_sub,sub_mul]
  abel

lemma bracket_mul (B T S : Mat n) : bracket B (T*S) = bracket B T * S + T * bracket B S := by
  simp only [bracket,sub_mul,mul_sub,Matrix.mul_assoc,sub_add_sub_cancel]

include hc in
lemma bracket_down (A : Rotation n) (B : Mat n)
    (hg : ∀ i, bracket B (generator n i) = ∑ j, complexify A j i • generator n j)
    (hw : ∀ i u, bracket B (L (up i u)) =
      (∑ j, complexify A j i • L (up j u)) + L (up i (L.symm (bracket B (L u)))))
    (i : Fin n) (u : Total n) :
    down i (L.symm (bracket B (L u))) = L.symm (bracket B (L (down i u))) -
      ∑ j, complexify A j i • down j u := by
  have hd (j : Fin n) (v : Total n) :
      L (down j v) = L (up j v) - generator n j * L v := by
    rw [← hc,c,map_sub,sub_sub_cancel]
  apply L.injective
  rw [hd, L.apply_symm_apply, map_sub, L.apply_symm_apply, map_sum,hd,
    bracket_sub,hw,bracket_mul,hg,Finset.sum_mul]
  simp only [map_smul,hd,smul_sub,smul_mul_assoc,Finset.sum_sub_distrib]
  abel

include hc hf in
lemma model_infinitesimal
    (ht : ∀ u : Total n, Matrix.trace (transform u) =
      scale n * (coeff u ∅ * (Fintype.card (Word n) : ℂ)))
    (A : Rotation n) (B : Mat n)
    (hg : ∀ i, bracket B (generator n i) = ∑ j, complexify A j i • generator n j)
    (hw : ∀ i u, bracket B (L (up i u)) =
      (∑ j, complexify A j i • L (up j u)) + L (up i (L.symm (bracket B (L u)))))
    (u v : Total n) :
    Infinitesimal A u v ↔ L v = B * L u - L u * B := by
  let D := fun u => L.symm (bracket B (L u))
  have hz (w : Total n) : coeff (D w) ∅ = 0 := by
    have h := ht (D w)
    rw [← hf,show L (D w) = bracket B (L w) from L.apply_symm_apply _,bracket,
      Matrix.trace_sub,Matrix.trace_mul_comm,sub_self] at h
    have hn : (Fintype.card (Word n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (scale_ne n))).resolve_right hn
  have h := infinit_rec A D hz (bracket_down L hc A B hg hw) u
  have hl : L (infinit A u) = B * L u - L u * B := by rw [← h]; exact L.apply_symm_apply _
  rw [← hl,L.injective.eq_iff]
  constructor
  · intro hv
    funext q
    ext t
    rw [hv,infinit_eval]
  · rintro rfl
    exact infinit_eval A u
end Model

lemma transform_up (E : Fin n → Module.End ℂ (Mat n))
    (hw : ∀ i J, E i (word J) =
      if i ∈ J then 0 else sign i J • word (insert i J)) (i : Fin n) (u : Total n) :
    transform (up i u) = E i (transform u) := by
  rw [transform_up_sum,transform,map_smul,map_sum]
  simp only [map_smul,hw]

lemma assemble {k : ℕ} (hk : n = 2*(2*k))
    (model : moduleModel)
    (hp : ∀ J K : Finset (Fin n), Matrix.trace ((word J)ᴴ * word K) =
      if J = K then (Fintype.card (Word n) : ℂ) else 0)
    (hu : (word (Finset.univ : Finset (Fin n)))ᴴ * word (Finset.univ : Finset (Fin n)) = 1)
    (ha : ∀ i, volumeMatrix n * generator n i = -(generator n i * volumeMatrix n))
    (E : Fin n → Module.End ℂ (Mat n))
    (hw : ∀ i J, E i (word J) =
      if i ∈ J then 0 else sign i J • word (insert i J))
    (hg : ∀ A : Characteristic.Mat n, (∀ i j, A i j = -A j i) → ∀ i,
      bracket (lift A) (generator n i) = ∑ j, A j i • generator n j)
    (hd : ∀ A : Characteristic.Mat n, (∀ i j, A i j = -A j i) → ∀ i T,
      bracket (lift A) (E i T) = (∑ j, A j i • E j T) + E i (bracket (lift A) T)) :
    ∃ L : Total n ≃ₗ[ℂ] Mat n, IsModel k L := by
  have he : Even n := hk.symm ▸ even_two_mul (2*k)
  obtain ⟨B,hB⟩ := (model n he).1
  obtain ⟨L,hf⟩ := equiv_exists B hB
  have hc (i : Fin n) (u : Total n) : L (c i u) = generator n i * L u := by
    rw [hf,hf,transform_c model he]
  refine ⟨L,hf,?_,model_action L hc,model_chirality L hc ?_ ha,?_⟩
  · intro u v
    rw [hf,hf,isometry hp]
  · intro u v h
    rw [hf,hf] at h
    exact top_value hp hu (vol_word hk model he) u v h
  · intro A hA u v
    have hs (i j) : complexify A i j = -complexify A j i := by
      simp only [complexify,Matrix.of_apply,hA i j,Complex.ofReal_neg]
    apply model_infinitesimal L hf hc (trace_empty hp) A (lift (complexify A))
      (hg _ hs) _ u v
    intro i w
    have hE (i : Fin n) (a : Total n) : L (up i a) = E i (L a) := by
      rw [hf,hf,transform_up E hw]
    simp only [hE,L.apply_symm_apply]
    exact hd _ hs i (L w)

open private liftComm anticomm from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalSpinForms

def exteriorLinear (i : Fin n) : Module.End ℂ (Mat n) where
  toFun := LocalSpinForms.exterior i
  map_add' := by
    intro T S
    simp only [LocalSpinForms.exterior,mul_add,add_mul,smul_add]
    abel
  map_smul' := by
    intro z T
    simp only [LocalSpinForms.exterior,mul_smul_comm,smul_mul_assoc,← smul_add,
      RingHom.id_apply]
    exact smul_comm _ _ _

theorem wordModel : Spec := by
  intro k
  have he : Even (2*(2*k)) := even_two_mul _
  exact assemble rfl moduleModelProof (wordPairing he)
    (wordUnitary SpinAction.generatorSkew SpinAction.generatorSquare _)
    (anticomm he) exteriorLinear (exteriorWord he)
    (liftComm SpinAction.commutator) (exteriorConnection he)

end IndexGeometry.GEO12.SignatureWordModel
