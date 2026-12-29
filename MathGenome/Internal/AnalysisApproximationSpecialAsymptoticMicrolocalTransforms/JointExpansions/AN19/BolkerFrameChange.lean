import Mathlib.Analysis.Calculus.Implicit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerFrameChange
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section
open TopologicalSpace Filter Topology Module
open scoped Real ContDiff
namespace JointExpansions.AN19.Bolker.FrameChange
open Conversion AN15 Matrix QuadraticMap
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

section Algebra
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def inertia (M : Matrix ι ι ℝ) : ℤ :=
  (M.charpoly.roots.countP (0 < ·) : ℤ) - M.charpoly.roots.countP (· < 0)

lemma congrForm (M P : Matrix ι ι ℝ) (hp : IsUnit P) :
    Equivalent (Pᵀ * M * P).toQuadraticForm' M.toQuadraticForm' := by
  refine ⟨⟨P.toLinearEquiv' hp.invertible, ?_⟩⟩
  intro x
  change ((toLinearMap₂' ℝ M) (P *ᵥ x)) (P *ᵥ x) = ((toLinearMap₂' ℝ _) x) x
  rw [toLinearMap₂'_apply', toLinearMap₂'_apply', ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x, vecMul_transpose]

lemma inertia_eq (M : Matrix ι ι ℝ) (hm : Mᵀ = M) :
    inertia M = (sigPos M.toQuadraticForm' : ℤ) - sigNeg M.toQuadraticForm' := by
  have h : M.IsHermitian := by simpa [IsHermitian] using hm
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hu : IsUnit Uᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
    exact ⟨⟨U, star U, h.eigenvectorUnitary.property.2, h.eigenvectorUnitary.property.1⟩,rfl⟩
  have e : Equivalent M.toQuadraticForm' (weightedSumSquares ℝ h.eigenvalues) := by
    have eq : M = Uᵀᵀ * diagonal h.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using h.spectral_theorem
    have hd : (diagonal h.eigenvalues).toQuadraticForm' = weightedSumSquares ℝ h.eigenvalues := by
      ext x
      change ((toLinearMap₂' ℝ _) x) x = _
      rw [toLinearMap₂'_apply', weightedSumSquares_apply]
      simp [dotProduct, mulVec_diagonal, mul_comm, mul_assoc]
    rw [← hd]
    conv_lhs => rw [eq]
    exact congrForm _ _ hu
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares e,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares e]
  simp only [inertia, h.roots_charpoly_eq_eigenvalues, Multiset.countP_map, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  rw [Set.ncard_eq_toFinset_card,Set.ncard_eq_toFinset_card]
  simp [← Finset.filter_val]

def weight (M : Matrix ι ι ℝ) : ℂ :=
  Complex.exp (Complex.I * π * ↑(inertia M) / 4) * ↑(Real.sqrt |M.det|⁻¹)

lemma weight_ne (M : Matrix ι ι ℝ) (hm : M.det ≠ 0) : weight M ≠ 0 := by
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (inv_pos.mpr (abs_pos.mpr hm))).ne')

lemma weight_congr (M P : Matrix ι ι ℝ) (hm : Mᵀ = M) (hp : P.det = 1) :
    weight (Pᵀ * M * P) = weight M := by
  have e := congrForm M P ((isUnit_iff_isUnit_det P).mpr (by simp [hp]))
  simp [weight, det_mul, hp, inertia_eq M hm,
    inertia_eq (Pᵀ * M * P) (by simp [hm, Matrix.mul_assoc]), e.sigPos_eq, e.sigNeg_eq]

lemma weight_sum (A : Matrix ι ι ℝ) (D : Matrix κ κ ℝ) :
    weight (fromBlocks A 0 0 D) = weight A * weight D := by
  have e : inertia (fromBlocks A 0 0 D) = inertia A + inertia D := by
    simp only [inertia, charpoly_fromBlocks_zero₁₂, Polynomial.roots_mul
      (mul_ne_zero A.charpoly_monic.ne_zero D.charpoly_monic.ne_zero),
      Multiset.countP_add, Nat.cast_add]
    ring
  rw [weight,e,det_fromBlocks_zero₂₁, abs_mul, mul_inv, Real.sqrt_mul (by positivity),
    Complex.ofReal_mul, Int.cast_add, mul_add, add_div, Complex.exp_add, weight, weight]
  ring

lemma weight_schur (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ κ ℝ)
    (ha : Aᵀ = A) (hd : Dᵀ = D) (hn : A.det ≠ 0) :
    weight (fromBlocks A B Bᵀ D) = weight A * weight (D - Bᵀ * A⁻¹ * B) := by
  let S := D - Bᵀ * A⁻¹ * B
  have hi : A⁻¹ᵀ = A⁻¹ := by rw [transpose_nonsing_inv, ha]
  have hs : Sᵀ = S := by simp [S,hd,hi,Matrix.mul_assoc]
  let P := fromBlocks (1 : Matrix ι ι ℝ) (A⁻¹ * B) 0 (1 : Matrix κ κ ℝ)
  rw [← weight_sum, ← weight_congr (fromBlocks A 0 0 S) P
    (by simp [fromBlocks_transpose,ha,hs]) (by simp [P])]
  have u := isUnit_iff_ne_zero.mpr hn
  simp [P, fromBlocks_transpose, fromBlocks_multiply, hi, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left _ _ u, Matrix.nonsing_inv_mul _ u, S]

def hyper (ι : Type) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks 0 1 1 0

lemma hyper_ne : weight (hyper ι) ≠ 0 := by
  apply weight_ne
  have e : hyper ι * hyper ι = 1 := by simp [hyper,fromBlocks_multiply,fromBlocks_one]
  exact (isUnit_iff_isUnit_det _ |>.mp ⟨⟨_,_,e,e⟩,rfl⟩).ne_zero

lemma weight_hyper (M : Matrix ι ι ℝ) (h : Mᵀ = M) :
    weight (fromBlocks M (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) 0) = weight (hyper ι) := by
  let P := fromBlocks (1 : Matrix ι ι ℝ) 0 ((2:ℝ)⁻¹ • M) (1 : Matrix ι ι ℝ)
  rw [← weight_congr (hyper ι) P (by simp [hyper,fromBlocks_transpose]) (by simp [P])]
  have he : (2:ℝ)⁻¹ • M + (2:ℝ)⁻¹ • M = M := by rw [← add_smul]; norm_num
  simp [P, hyper, fromBlocks_transpose, fromBlocks_multiply,h,he]

def extend (B : Matrix ι κ ℝ) : Matrix ι (κ ⊕ κ) ℝ := fun i => Sum.elim (B i) 0

lemma weight_border (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ κ ℝ)
    (ha : Aᵀ = A) (hd : Dᵀ = D) (hn : A.det ≠ 0) :
    weight (fromBlocks A (extend B) (extend B)ᵀ (fromBlocks D 1 1 0)) =
      weight A * weight (hyper κ) := by
  rw [weight_schur _ _ _ ha (by simp [fromBlocks_transpose,hd]) hn]
  have he : (extend B)ᵀ * A⁻¹ * extend B =
      fromBlocks (Bᵀ * A⁻¹ * B) 0 0 0 := by
    ext (i|i) (j|j) <;> simp [Matrix.mul_apply,extend]
  rw [he, show fromBlocks D (1 : Matrix κ κ ℝ) (1 : Matrix κ κ ℝ) 0 - fromBlocks (Bᵀ * A⁻¹ * B) 0 0 0 = fromBlocks (D - Bᵀ * A⁻¹ * B) (1 : Matrix κ κ ℝ) (1 : Matrix κ κ ℝ) 0 by ext (i|i) (j|j) <;> simp]
  congr 1
  apply weight_hyper
  simp [hd,transpose_nonsing_inv,ha,Matrix.mul_assoc]

lemma weight_perm (M : Matrix ι ι ℝ) (e : κ ≃ ι) :
    weight (M.submatrix e e) = weight M := by
  change weight (reindex e.symm e.symm M) = _
  simp only [weight,inertia,charpoly_reindex]; simp
end Algebra

variable {l n N r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
  {F : Family Y X r} {C : Set (Rel l n)} {m : ℝ} {c : Rel l n}

open private tangent from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates

lemma level_tangent {D G H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : D → G} {g : D → H} {x : D} {S : Set H} {d} {T}
    (he : EmbeddedPatchAt S (g x) d T)
    (hf : HasStrictFDerivAt f (fderiv ℝ f x) x)
    (hs : Function.Surjective (fderiv ℝ f x)) (hg : DifferentiableAt ℝ g x)
    (hc : ∀ᶠ y in 𝓝 x, f y = f x → g y ∈ S)
    (v : D) (hv : fderiv ℝ f x v = 0) : fderiv ℝ g x v ∈ T := by
  have hr := LinearMap.range_eq_top.mpr (show Function.Surjective (fderiv ℝ f x).toLinearMap from hs)
  let u := hf.implicitFunction f _ hr (f x)
  have du : HasFDerivAt u (fderiv ℝ f x).ker.subtypeL 0 :=
    (hf.to_implicitFunction hr).hasFDerivAt
  have hu : u 0 = x := hf.implicitFunction_apply_image hr
  have dg := (show DifferentiableAt ℝ g (u 0) by rwa [hu]).hasFDerivAt.comp 0 du
  have mem : ∀ᶠ t in 𝓝 0, (g ∘ u) t ∈ S := by
    have ht : Tendsto u (𝓝 0) (𝓝 x) := by simpa only [hu] using du.continuousAt.tendsto
    have ht' : Tendsto (fun t : (fderiv ℝ f x).ker => (f x,t)) (𝓝 0) (𝓝 (f x,0)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hc,ht'.eventually (hf.map_implicitFunction_eq hr)]
      with t h1 h2 using h1 h2
  have h := tangent he dg.differentiableAt (congrArg g hu) mem ⟨v,hv⟩
  rw [dg.fderiv,hu] at h
  exact h

abbrev Base (l n : ℕ) := E l × E n

def base (p : Rel l n) : Base l n := (p.1.1,p.2.1)
def cov (p : Rel l n) : Base l n →L[ℝ] ℝ := p.1.2.coprod (-p.2.2)

open ContinuousLinearMap in
lemma lift_diff (P : FioLimits.Patch Y X N) {q} (hq : q ∈ P.Ω) :
    DifferentiableAt ℝ (lift P) q ∧ ∀ v,
      base (fderiv ℝ (lift P) q v) = v.1 ∧
      ∀ z, cov (fderiv ℝ (lift P) q v) z = hess P.φ q v (z,0) := by
  let a := (inl ℝ (Base l n) (E N)).comp (inl ℝ (E l) (E n))
  let b := (inl ℝ (Base l n) (E N)).comp (inr ℝ (E l) (E n))
  let A := (compL ℝ (E l) (Space l n N) ℝ).flip a
  let B := (compL ℝ (E n) (Space l n N) ℝ).flip b
  have op := P.rep.2.1.1.1.1
  have sm (p) (hp : p ∈ P.Ω) := P.rep.2.1.1.2.1.contDiffAt (op.mem_nhds hp)
  have smd : ContDiffAt ℝ ∞ (fderiv ℝ P.φ) q := (sm q hq).fderiv_right (by simp)
  have d := (smd.differentiableAt (by simp)).hasFDerivAt
  let L := fun p : Space l n N =>
    ((p.1.1,A (fderiv ℝ P.φ p)),(p.1.2,-B (fderiv ℝ P.φ p)))
  have he : lift P =ᶠ[𝓝 q] L := by
    filter_upwards [op.mem_nhds hq] with p hp
    have dp := ((sm p hp).differentiableAt (by simp)).hasFDerivAt
    exact Prod.ext (Prod.ext rfl (dp.comp p.1.1
      (((hasFDerivAt_id (𝕜 := ℝ) p.1.1).prodMk (hasFDerivAt_const p.1.2 p.1.1)).prodMk
        (hasFDerivAt_const p.2 p.1.1))).fderiv)
      (Prod.ext rfl (congrArg Neg.neg (dp.comp p.1.2
      (((hasFDerivAt_const (𝕜 := ℝ) p.1.1 p.1.2).prodMk (hasFDerivAt_id p.1.2)).prodMk
        (hasFDerivAt_const p.2 p.1.2))).fderiv))
  have dl := ((((fst ℝ (E l) (E n)).comp (fst ℝ (Base l n) (E N))).hasFDerivAt.prodMk
    (A.hasFDerivAt.comp q d)).prodMk
    (((snd ℝ (E l) (E n)).comp (fst ℝ (Base l n) (E N))).hasFDerivAt.prodMk
      (B.hasFDerivAt.comp q d).neg)).congr_of_eventuallyEq he
  refine ⟨dl.differentiableAt,fun v => ?_⟩
  rw [dl.fderiv]
  refine ⟨rfl,fun z => ?_⟩
  change hess P.φ q v ((z.1,0),0) + - -hess P.φ q v ((0,z.2),0) = _
  rw [neg_neg,← map_add]
  simp

def Generates (D : Form (Space l n N)) (T : Submodule ℝ (Rel l n)) : Prop :=
  ∀ p, p ∈ T ↔ ∃ v : Space l n N, base p = v.1 ∧ ∀ w, cov p w.1 = D v w

lemma generates {T} (ht : EmbeddedPatchAt C c (l+n) T)
    (P : FioLimits.Patch Y X N) {q} (hq : q ∈ criticalSet P.Ω P.φ)
    (eq : lift P q = c) (hi : Immersion P.φ q)
    (hg : ∀ᶠ p in 𝓝[criticalSet P.Ω P.φ] q, lift P p ∈ C) :
    Generates (hess P.φ q) T := by
  subst c
  let R := (ContinuousLinearMap.compL ℝ (E N) (Space l n N) ℝ).flip
    (ContinuousLinearMap.inr ℝ (Base l n) (E N))
  let G := fun p => R (fderiv ℝ P.φ p)
  let K := (fderiv ℝ G q).ker
  let L := (fderiv ℝ (lift P) q).toLinearMap.comp K.subtype
  obtain ⟨dg,ce,_,geo⟩ := phaseGeometry P.rep.2.1
  obtain ⟨sur,dim,_⟩ := geo q hq
  have op := P.rep.2.1.1.1.1.mem_nhds hq.1
  have smd : ContDiffAt ℝ ∞ (fderiv ℝ P.φ) q := (P.rep.2.1.1.2.1.contDiffAt op).fderiv_right (by simp)
  have d := (smd.differentiableAt (by simp)).hasFDerivAt
  have gv (v) (t) : fderiv ℝ G q v t = hess P.φ q v (0,t) := by
    rw [show fderiv ℝ G q = _ from (R.hasFDerivAt.comp q d).fderiv]
    rfl
  have hs : Function.Surjective (fderiv ℝ G q) := by
    intro y
    obtain ⟨v,hv⟩ := sur y.toLinearMap
    exact ⟨v,ContinuousLinearMap.ext fun t => DFunLike.congr_fun hv t⟩
  obtain ⟨dl,de⟩ := lift_diff P hq.1
  have desc (v : K) : base (L v) = v.val.1 ∧ ∀ w, cov (L v) w.1 = hess P.φ q v w := by
    refine ⟨(de v).1,fun w => ?_⟩
    have hz : hess P.φ q v (0,w.2) = 0 :=
      (gv v w.2).symm.trans (DFunLike.congr_fun (show fderiv ℝ G q v = 0 from v.property) _)
    change cov (fderiv ℝ (lift P) q v) w.1 = _
    rw [(de v).2, ← add_zero (hess _ _ _ (w.1,0)), ← hz, ← map_add]
    simp
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have h1 : v.val.1 = 0 := (desc v).1.symm.trans (by rw [hv]; rfl)
    have hz (w) : hess P.φ q v w = 0 := ( (desc v).2 w).symm.trans (by rw [hv]; simp [cov])
    have e : right (0,v.val.2) = v.val := Prod.ext h1.symm rfl
    have hh := hi (0,v.val.2) (fun t => by rw [e]; apply hz) (fun y => by rw [e]; apply hz)
    exact Subtype.ext (Prod.ext h1 (congrArg (fun z : V n N => z.2) hh))
  have le : LinearMap.range L ≤ T := by
    rintro _ ⟨v,rfl⟩
    apply level_tangent ht (show HasStrictFDerivAt G _ q from
      (dg.contDiffAt op).hasStrictFDerivAt (by simp)) hs dl _ v v.property
    have h0 : G q = 0 := (show q ∈ {p ∈ P.Ω | G p = 0} from ce ▸ hq).2
    filter_upwards [eventually_nhdsWithin_iff.mp hg,op] with p hp ho he
    apply hp
    rw [ce]
    exact ⟨ho,he.trans h0⟩
  have ran : LinearMap.range L = T := by
    apply Submodule.eq_of_le_of_finrank_le le
    have rank := (fderiv ℝ G q).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_prod,← (InnerProductSpace.toDual ℝ (E N)).toLinearEquiv.finrank_eq] at rank
    rw [LinearMap.finrank_range_of_inj inj,show finrank ℝ K = finrank ℝ (Base l n) by simpa [K,Base,add_comm] using rank]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ht
    exact LinearMap.finrank_range_le _ |>.trans (by simp [Base,E,finrank_prod])
  intro p
  rw [← ran]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v,desc v⟩
  rintro ⟨v,hb,hc⟩
  have vk : v ∈ K := by
    change fderiv ℝ G q v = 0
    ext t
    rw [gv, ← hc]
    simp
  let u : K := ⟨v,vk⟩
  have b := (desc u).1.trans hb.symm
  have e (z : Base l n) := ((desc u).2 (z,0)).trans (hc (z,0)).symm
  refine ⟨u,Prod.ext (Prod.ext (congrArg (fun z : Base l n => z.1) b) ?_)
    (Prod.ext (congrArg (fun z : Base l n => z.2) b) ?_)⟩
  · ext y
    simpa [cov] using e (y,0)
  · ext x
    simpa [cov] using e (0,x)

section Compare
variable {a b : ℕ} (A : Fin a → Base l n) (B : Fin b → Base l n)
    (D : Form (Space l n N))
def dir : Idx a N → Space l n N
  | .inl i => (A i,0)
  | .inr j => (0,EuclideanSpace.single j 1)

def mat : Matrix (Idx a N) (Idx a N) ℝ := fun i j => D (dir A j) (dir A i)
def cross : Matrix (Idx a N) (Idx b a) ℝ :=
  fun i j => match j with
  | .inl k => D (B k,0) (dir A i)
  | .inr k => match i with
    | .inl t => (1 : Matrix (Fin a) (Fin a) ℝ) t k
    | .inr _ => 0
def diagB : Matrix (Idx b a) (Idx b a) ℝ :=
  fromBlocks (fun i j => D (B j,0) (B i,0)) 0 0 0
def residual := diagB (a := a) B D - (cross A B D)ᵀ * (mat A D)⁻¹ * cross A B D

lemma compare (sym : ∀ v w, D v w = D w v)
    (ha : (mat A D).det ≠ 0) (hb : (mat B D).det ≠ 0) :
    weight (mat A D) * weight (residual A B D) = weight (mat B D) * weight (hyper (Fin a)) := by
  have hs (k) (J : Fin k → Base l n) : (mat J D)ᵀ = mat J D := by
    ext i j
    exact sym _ _
  have hd : (diagB (a := a) B D)ᵀ = diagB (a := a) B D := by
    ext (i|i) (j|j) <;> first | rfl | exact sym _ _
  let U : Matrix (Idx b N) (Fin a) ℝ := fun i j => D (A j,0) (dir B i)
  let V : Matrix (Fin a) (Fin a) ℝ := fun i j => D (A j,0) (A i,0)
  have hv : Vᵀ = V := by ext i j; exact sym _ _
  let e : (Idx b N ⊕ Idx a a) ≃ (Idx a N ⊕ Idx b a) :=
    (Equiv.sumSumSumComm _ _ _ _).trans
      (((Equiv.sumComm _ _).sumCongr (Equiv.refl _)).trans (Equiv.sumSumSumComm _ _ _ _))
  unfold residual
  rw [← weight_schur _ _ _ (hs a A) hd ha, ← weight_border _ U V (hs b B) hv hb,
    ← weight_perm (fromBlocks (mat A D) _ _ _) e]
  congr 1
  ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;> first | rfl | exact sym _ _ | exact congrFun (congrFun (transpose_one (α := ℝ) (n := Fin a)) i) j

def probe (j : Idx b a) : Base l n := Sum.elim B 0 j
def delta (j : Idx b a) : Fin a → ℝ :=
  Sum.elim 0 (fun k i => (1 : Matrix (Fin a) (Fin a) ℝ) i k) j

def variation (j : Idx b a) (x : Idx a N → ℝ) : Space l n N :=
  (probe B j,0) - ∑ i, x i • dir A i

lemma var_eval (j : Idx b a) (x : Idx a N → ℝ) (w : Space l n N) :
    D (variation A B j x) w = D (probe B j,0) w - ∑ i, D (dir A i) w * x i := by
  simp [variation, map_sum,_root_.sum_apply,mul_comm]

lemma stationary (j : Idx b a) (x : Idx a N → ℝ) :
    mat A D *ᵥ x = (fun i => cross A B D i j) ↔
    (∀ k, D (variation A B j x) (A k,0) = -delta j k) ∧
    (∀ t, D (variation A B j x) (0,t) = 0) := by
  have aux (i) : cross A B D i j = D (probe B j,0) (dir A i) +
      Sum.elim (delta j) (0 : Fin N → ℝ) i := by
    cases i <;> cases j <;> simp [cross,probe,delta,show D (0,0) = 0 from map_zero D]
  have test (i) : (mat A D *ᵥ x) i = cross A B D i j ↔
      D (variation A B j x) (dir A i) = -Sum.elim (delta j) (0 : Fin N → ℝ) i := by
    rw [aux,var_eval]
    simp only [mulVec,dotProduct,mat]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    refine ⟨fun i => (test (.inl i)).mp (congrFun h _),fun t => ?_⟩
    have ht : ∑ i, t i • (EuclideanSpace.single i (1 : ℝ) : E N) = t := by
      simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr t
    have es : (0,t) = ∑ i, t i • (dir A (.inr i) : Space l n N) := by
      ext <;> simp [dir,Prod.fst_sum,Prod.snd_sum,ht]
    rw [es,map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul,show D (variation A B j x) (dir A (.inr i)) = 0 from
        (test (.inr i)).mp (congrFun h _) |>.trans (neg_zero),smul_zero]
  · rintro ⟨h,k⟩
    funext i
    apply (test i).mpr
    cases i <;> simp [dir,h,k]

lemma output (sym : ∀ v w, D v w = D w v)
    (ha : (mat A D).det ≠ 0) (j : Idx b a) (x : Idx a N → ℝ)
    (hx : mat A D *ᵥ x = fun i => cross A B D i j) (i : Idx b a) :
    residual A B D i j =
      Sum.elim (fun k => D (variation A B j x) (B k,0)) (fun k => -x (.inl k)) i := by
  have ex : (mat A D)⁻¹ *ᵥ (fun k => cross A B D k j) = x := by
    rw [← hx,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha),one_mulVec]
  have e : residual A B D i j = diagB B D i j - ∑ k, cross A B D k i * x k := by
    unfold residual
    rw [Matrix.mul_assoc,Matrix.sub_apply,Matrix.mul_apply]
    simp only [transpose_apply,show ∀ k, ((mat A D)⁻¹ * cross A B D) k j = x k from congrFun ex]
  rw [e]
  cases i with
  | inl k =>
    simp only [Sum.elim_inl,var_eval,cross]
    have h : diagB B D (.inl k) j = D (probe B j,0) (B k,0) := by
      cases j <;> first | rfl | (change (0:ℝ) = D (0,0) _; rw [show D (0,0) = 0 from map_zero D]; rfl)
    rw [h]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [sym]
  | inr k =>
    cases j <;> simp [diagB, Fintype.sum_sum_type,cross,Matrix.one_apply] <;> rfl

lemma var_parts (j : Idx b a) (x : Idx a N → ℝ) :
    (variation A B j x).1 = probe B j - ∑ i, x (.inl i) • A i ∧
    (variation A B j x).2 = -∑ i, x (.inr i) • EuclideanSpace.single i (1:ℝ) := by
  simp [variation, Fintype.sum_sum_type,dir,Prod.fst_sum,Prod.snd_sum]

theorem residual_eq {M : ℕ} (D' : Form (Space l n M))
    {T : Submodule ℝ (Rel l n)} (g : Generates D T) (g' : Generates D' T)
    (sym : ∀ v w, D v w = D w v) (sym' : ∀ v w, D' v w = D' w v)
    (ha : (mat A D).det ≠ 0) (ha' : (mat A D').det ≠ 0) :
    residual A B D = residual A B D' := by
  ext i j
  let x := (mat A D)⁻¹ *ᵥ (fun k => cross A B D k j)
  have hx : mat A D *ᵥ x = fun k => cross A B D k j := by
    unfold x
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),one_mulVec]
  obtain ⟨hx₁,hx₂⟩ := (stationary A B D j x).mp hx
  let v := variation A B j x
  let p : Rel l n :=
    ((v.1.1,(D v).comp ((ContinuousLinearMap.inl ℝ (Base l n) (E N)).comp
        (ContinuousLinearMap.inl ℝ (E l) (E n)))),
     (v.1.2,-(D v).comp ((ContinuousLinearMap.inl ℝ (Base l n) (E N)).comp
        (ContinuousLinearMap.inr ℝ (E l) (E n)))))
  have hp (w : Space l n N) : cov p w.1 = D v w := by
    change D v ((w.1.1,0),0) + - -D v ((0,w.1.2),0) = _
    have z : D v (0,w.2) = 0 := hx₂ _
    rw [neg_neg,← map_add,← add_zero (D v _),← z,← map_add]
    simp
  obtain ⟨w,hw,he⟩ := (g' p).mp ((g p).mpr ⟨v,rfl,hp⟩)
  let y : Idx a M → ℝ := Sum.elim (fun k => x (.inl k)) (fun k => -w.2 k)
  have ey : variation A B j y = w := by
    apply Prod.ext
    · rw [(var_parts A B j y).1,← hw]
      exact (var_parts A B j x).1.symm
    · rw [(var_parts A B j y).2]
      simp only [y,Sum.elim_inr,neg_smul,Finset.sum_neg_distrib,neg_neg]
      simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin M) ℝ).sum_repr w.2
  have hy : mat A D' *ᵥ y = fun k => cross A B D' k j := by
    rw [stationary,ey]
    exact ⟨fun k => (he _).symm.trans ((hp (A k,0)).trans (hx₁ k)),fun t => by
      rw [← he]; simp⟩
  rw [output A B D sym ha j x hx, output A B D' sym' ha' j y hy,ey]
  cases i with
  | inl k => exact (hp (B k,0)).symm.trans (he (B k,0))
  | inr k => rfl
end Compare

def axes (A : SplitBase l n) (i : Fin A.k) : Base l n :=
  A.B (0,EuclideanSpace.single i 1)

def change (A : SplitBase l n) (N : ℕ) : Space A.i A.k N ≃L[ℝ] Space l n N :=
  A.B.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))

def framed (A : SplitBase l n) (φ : Space l n N → ℝ) := φ ∘ change A N

lemma frame_matrix (A : SplitBase l n) {φ : Space l n N → ℝ} {q}
    (sm : ContDiffAt ℝ ∞ φ q) :
    let f := framed A φ
    let p := (change A N).symm q
    let M := mat (axes A) (hess φ q)
    H f p = M ∧ (jac f p).det = M.det := by
  let U := change A N
  let p := U.symm q
  let R := (ContinuousLinearMap.compL ℝ (Space A.i A.k N) (Space l n N) ℝ).flip
    U.toContinuousLinearMap
  have h : ContDiffAt ℝ ∞ (fderiv ℝ φ) (U p) := by
    rw [show U p = q from U.apply_symm_apply q]
    exact sm.fderiv_right (by simp)
  have he : fderiv ℝ (framed A φ) =ᶠ[𝓝 p] R ∘ fderiv ℝ φ ∘ U := by
    have hs : ContDiffAt ℝ ∞ φ (U p) := by simpa [p] using sm
    filter_upwards [U.continuous.continuousAt.eventually
      ((show ContDiffAt ℝ 1 φ (U p) from hs.of_le (by simp)).eventually (by simp))] with z hz
    exact (((hz.differentiableAt (by simp)).hasFDerivAt).comp z U.hasFDerivAt).fderiv
  have dg := (R.hasFDerivAt.comp p (((h.differentiableAt (by simp)).hasFDerivAt).comp p
    U.hasFDerivAt)).congr_of_eventuallyEq he
  have eu (i : Idx A.k N) : U (axis i) = dir (axes A) i := by
    cases i with
    | inl => rfl
    | inr j => exact Prod.ext (map_zero A.B) rfl
  have hh : H (framed A φ) p = mat (axes A) (hess φ q) := by
    ext i j
    unfold H hess
    rw [dg.fderiv]
    change hess φ (U p) (U (axis j)) (U (axis i)) = _
    rw [eu,eu,show U p = q from U.apply_symm_apply _]
    rfl
  refine ⟨hh,?_⟩
  change (jac (framed A φ) p).det = _
  unfold jac
  erw [det_fromBlocks_zero₁₂,det_one,one_mul,← hh]
  congr 1
  ext i j
  unfold partialsJ H hess
  rw [(dg.clm_apply (hasFDerivAt_const (axis i) p)).fderiv,dg.fderiv]
  simp

lemma transition_eq (A : SplitBase l n) {φ : Space l n N → ℝ} {q}
    (sm : ContDiffAt ℝ ∞ φ q) (z : ℂ) :
    Conversion.transition (framed A φ) ((change A N).symm q) z =
      z * weight (mat (axes A) (hess φ q)) := by
  obtain ⟨hh,hd⟩ := frame_matrix A sm
  unfold Conversion.transition density sig weight inertia hessianSignature
  rw [hh,hd,charpoly_reindex,mul_assoc]

variable {A B : SplitBase l n} {a b : ℂ}

lemma smooth_branch {j} {q} (hq : q ∈ branches F c j) :
    ContDiffAt ℝ ∞ (F.P j).φ q :=
  (F.P j).rep.2.1.1.2.1.contDiffAt ((F.P j).rep.2.1.1.1.1.mem_nhds hq.1.1.1)

lemma regular_branch (ha : Total F A c a) {j} {q} (hq : q ∈ branches F c j) :
    (mat (axes A) (hess (F.P j).φ q)).det ≠ 0 := by
  obtain ⟨_,_,h⟩ := ha
  obtain ⟨S,_,hs,hj,_⟩ := h j
  rw [← (frame_matrix A (smooth_branch hq)).2]
  exact (hj q (show q ∈ (S : Set _) by rwa [hs])).1

lemma common_factor (h : Hyp F C m) (hc : c ∈ relevant F)
    (ha : Total F A c a) (hb : Total F B c b) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ j, ∀ q ∈ branches F c j, ∀ z,
      Conversion.transition (framed A (F.P j).φ) ((change A (F.N j)).symm q) z * u =
      Conversion.transition (framed B (F.P j).φ) ((change B (F.N j)).symm q) z := by
  obtain ⟨T,ht⟩ := h.embedded c hc
  have gen (j) (q) (hq : q ∈ branches F c j) : Generates (hess (F.P j).φ q) T :=
    generates ht (F.P j) hq.1.1 hq.2 (h.immersed j q hq.1) (h.germs j q hq.1)
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hc
  obtain ⟨p,hp,ep⟩ := hi
  have hp' : p ∈ branches F c i := ⟨hp,ep⟩
  let D := hess (F.P i).φ p
  let R := weight (residual (axes A) (axes B) D)
  let H₀ := weight (hyper (Fin A.k))
  have sym : ∀ v w, D v w = D w v :=
    (smooth_branch hp').isSymmSndFDerivAt (by simp)
  have nz : R ≠ 0 := by
    have e := compare (axes A) (axes B) D sym (regular_branch ha hp') (regular_branch hb hp')
    exact right_ne_zero_of_mul (e.symm ▸
      mul_ne_zero (weight_ne _ (regular_branch hb hp')) hyper_ne)
  refine ⟨R / H₀,div_ne_zero nz hyper_ne,?_⟩
  intro j q hq z
  have sm := smooth_branch hq
  have sy : ∀ v w, hess (F.P j).φ q v w = hess (F.P j).φ q w v :=
    sm.isSymmSndFDerivAt (by simp)
  have eq := compare (axes A) (axes B) _ sy (regular_branch ha hq) (regular_branch hb hq)
  rw [residual_eq _ _ _ D (gen j q hq) (gen i p hp') sy sym
    (regular_branch ha hq) (regular_branch ha hp')] at eq
  rw [transition_eq A sm,transition_eq B sm,mul_div_assoc',
    div_eq_iff (show H₀ ≠ 0 from hyper_ne),mul_assoc,mul_assoc]
  exact congrArg (z * ·) eq

/-- A common multiplier acts on the entire symbol, including coincident sheets. -/
theorem total_scale (h : Hyp F C m) (hc : c ∈ relevant F)
    (ha : Total F A c a) (hb : Total F B c b) : ∃ u : ℂ, u ≠ 0 ∧ a * u = b := by
  obtain ⟨u,hu,scale⟩ := common_factor h hc ha hb
  refine ⟨u,hu,?_⟩
  obtain ⟨s,rfl,hs⟩ := ha
  obtain ⟨t,rfl,ht⟩ := hb
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨S,d,hS,hd,es⟩ := hs j
  obtain ⟨T,e,hT,he,et⟩ := ht j
  have eq : S = T := Finset.coe_injective (hS.trans hT.symm)
  subst T
  rw [es,et,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [tendsto_nhds_unique (hd q hq).2 (he q hq).2]
  exact scale j q (by rw [← hS]; exact hq) _

theorem nonzero_iff : Expected.nonzero_iff := by
  intro l n r X Y F C m c A B a b h hc ha hb
  obtain ⟨u,hu,eq⟩ := total_scale h hc ha hb
  rw [← eq]
  simp [hu]

end JointExpansions.AN19.Bolker.FrameChange
