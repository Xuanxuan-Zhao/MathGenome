import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result3_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Assembly
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.BasicFundamentalGroups
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SixPlane
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ClassicalGroups
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

noncomputable section
namespace IndexGeometry.TOP05.SixPlane
open SixPlaneSpec ClassicalGroups
open scoped Matrix
set_option maxHeartbeats 1200000

def skew (x y z : ℂ) : Four :=
  !![0, x, y, z;
    -x, 0, star z, -star y;
    -y, -star z, 0, star x;
    -z, star y, -star x, 0]

theorem skew_fixed (x y z : ℂ) : Fixed (skew x y z) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew]

theorem fixed_eq {A : Four} (h : Fixed A) : A = skew (A 0 1) (A 0 2) (A 0 3) := by
  have ha (i j) : A j i = -A i j := congrFun (congrFun h.1 i) j
  have hd (i) : A i i = 0 := by
    have he : (2 : ℂ) * A i i = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact (ha i i).symm
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew, hd, ha 0 1, ha 0 2, ha 0 3, ha 1 2, ha 1 3, ha 2 3,
      h.2.1,h.2.2.1,h.2.2.2]

def pair (a b : ℝ) : ℂ := ⟨(a-b)/2,(a+b)/2⟩

theorem pair_inv (z : ℂ) : pair (z.re+z.im) (z.im-z.re) = z := by
  apply Complex.ext <;> simp [pair] <;> ring

theorem pair_norm (a b : ℝ) : ‖pair a b‖^2 = (a^2+b^2)/2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pair]
  ring

theorem pair_add (a b c d : ℝ) : pair (a+c) (b+d) = pair a b + pair c d := by
  apply Complex.ext <;> simp [pair] <;> ring

theorem pair_smul (r a b : ℝ) : pair (r*a) (r*b) = r • pair a b := by
  apply Complex.ext <;> simp [pair] <;> ring

def basis : (Fin 6 → ℝ) →ₗ[ℝ] Four where
  toFun v := skew (pair (v 0) (v 1)) (pair (v 2) (v 3)) (pair (v 4) (v 5))
  map_add' v w := by
    simp only [Pi.add_apply, pair_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skew,add_comm]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, pair_smul, RingHom.id_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skew]

theorem basis_frame : Frame basis := by
  constructor
  · intro A
    constructor
    · intro h
      let v := fun i => A 0 i
      refine ⟨![(v 1).re+(v 1).im,(v 1).im-(v 1).re,
        (v 2).re+(v 2).im,(v 2).im-(v 2).re,(v 3).re+(v 3).im,(v 3).im-(v 3).re], ?_⟩
      simpa [basis,pair_inv,v] using (fixed_eq h).symm
    · rintro ⟨v,rfl⟩
      exact skew_fixed _ _ _
  · intro v
    simp [square,basis,skew,pair_norm,Fin.sum_univ_succ]
    ring

theorem frame : frameType := ⟨basis,basis_frame⟩

theorem weight_identity {R : Type*} [CommRing R] (a b c d : R) (h : a+b+c+d = 0) :
    (a+b)*(a+c)*(a+d) = a*b*c+a*b*d+a*c*d+b*c*d := by
  rw [show d = -(a+b+c) from eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)]
  ring

open Matrix Complex

theorem split_pair (a b : ℂ) : ∃ x y : ℂ, x + I * y = a ∧ star x + I * star y = b := by
  refine ⟨(a+star b)/2, -I*(a-star b)/2, ?_, ?_⟩ <;>
    simp <;> ring_nf <;> simp [I_sq] <;> ring

theorem split_skew (A : Four) (h : Aᵀ = -A) :
    ∃ B C, Fixed B ∧ Fixed C ∧ B + I • C = A := by
  obtain ⟨x,u,hx,hu⟩ := split_pair (A 0 1) (A 2 3)
  obtain ⟨y,v,hy,hv⟩ := split_pair (A 0 2) (-A 1 3)
  obtain ⟨z,w,hz,hw⟩ := split_pair (A 0 3) (A 1 2)
  simp only [Complex.star_def] at hu hv hw
  refine ⟨_,_,skew_fixed x y z,skew_fixed u v w,?_⟩
  have ha (i j) : A j i = -A i j := congrFun (congrFun h i) j
  have hd (i) : A i i = 0 := by
    have he : (2 : ℂ) * A i i = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact (ha i i).symm
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew,hd,ha 0 1,ha 0 2,ha 0 3,ha 1 2,ha 1 3,ha 2 3,
      hx,hy,hz,hu,hv,hw] <;>
    first | linear_combination -hx | linear_combination -hy | linear_combination -hz | linear_combination -hu | linear_combination -hv | linear_combination -hw

theorem scalar_intertwiner (A C : Four) (h : ∀ B : Four, Bᵀ = -B → A * B = B * C) :
    A = A 0 0 • (1 : Four) := by
  have eq (i j : Fin 4) (hij : i ≠ j) (k : Fin 4) (hkj : k ≠ j) :
      A k i = ((Matrix.single i j 1 : Four) * C) k j := by
    have e := h (Matrix.single i j 1 - Matrix.single j i 1) (by simp)
    rw [Matrix.mul_sub, Matrix.sub_mul] at e
    simpa [hij.symm,hkj] using congrFun (congrFun e k) j
  have diag (i j : Fin 4) (hij : i ≠ j) : A i i = C j j := by
    simpa using eq i j hij i hij
  have third : ∀ i k : Fin 4, ∃ j, i ≠ j ∧ k ≠ j := by decide
  ext k i
  rw [Matrix.smul_apply,one_apply,smul_eq_mul]
  by_cases hki : k = i
  · subst k
    obtain ⟨j,hij,hj⟩ := third i 0
    simp [diag i j hij,diag 0 j hj]
  · obtain ⟨j,hij,hkj⟩ := third i k
    simpa [hki] using eq i j hij k hkj

theorem exterior_kernel (a : U ℂ 4)
    (h : ∀ B : Four, Fixed B → a.val * B * a.valᵀ = B) :
    a.val = 1 ∨ a.val = -1 := by
  have g (B : Four) (hb : Fixed B) : a.val * B = B * (star a.val)ᵀ := by
    conv => rhs; lhs; rw [← h B hb]
    rw [Matrix.mul_assoc, ← transpose_mul, a.property.1, transpose_one, Matrix.mul_one]
  have he := scalar_intertwiner a.val (star a.val)ᵀ (by
    intro B hb
    obtain ⟨X,Y,hx,hy,rfl⟩ := split_skew B hb
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,g X hx,g Y hy])
  have e := h _ (skew_fixed 1 0 0)
  generalize a.val 0 0 = t at he
  rw [he,transpose_smul,transpose_one,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.mul_one,smul_smul] at e
  have ht : t * t = 1 := by simpa [skew] using congrFun (congrFun e 0) 1
  rcases sq_eq_one_iff.mp (show t^2 = 1 by rw [sq,ht]) with rfl|rfl <;> simp [he]

open JointTopology.Bundles.Clutch
theorem piTwo (b : Rim 3) (g h : T ℝ b 6) : Nonempty (g.BasedHomotopy h) :=
  (ClassicalGroups.low 6 (by decide)).2 b g h


theorem exterior_fibers (a b : U ℂ 4) :
    (∀ B : Four, Fixed B → a.val * B * a.valᵀ = b.val * B * b.valᵀ) ↔
    a.val = b.val ∨ a.val = -b.val := by
  constructor
  · intro h
    have hk := exterior_kernel (b⁻¹ * a) (by
      intro B hb
      change (star b.val * a.val) * B * (star b.val * a.val)ᵀ = B
      rw [transpose_mul, Matrix.mul_assoc (star b.val), ← Matrix.mul_assoc,
        Matrix.mul_assoc (star b.val) (a.val * B), h B hb, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, b.property.1, Matrix.one_mul, Matrix.mul_assoc,
        ← transpose_mul,b.property.1,transpose_one,Matrix.mul_one])
    have em : b.val * (b⁻¹ * a).val = a.val := by
      change b.val * (star b.val * a.val) = _
      rw [← Matrix.mul_assoc,b.property.2,Matrix.one_mul]
    rcases hk with hk | hk
    · left
      simpa [hk] using em.symm
    · right
      simpa [hk] using em.symm
  · rintro (h | h) B _
    · rw [h]
    · simp [h]


def pf (A : Four) : ℂ := A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

theorem det_pf (A : Four) (h : Aᵀ = -A) : A.det = pf A ^ 2 := by
  have ha (i j) : A j i = -A i j := congrFun (congrFun h i) j
  have hd (i) : A i i = 0 := by
    have he : (2 : ℂ) * A i i = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact (ha i i).symm
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ,det_fin_three,Fin.succAbove,pf,hd,ha 0 1,ha 0 2,
    ha 0 3,ha 1 2,ha 1 3,ha 2 3]
  ring

theorem pf_fixed {A : Four} (h : Fixed A) : pf A = (square A : ℂ) / 2 := by
  rw [fixed_eq h]
  simp [pf, square,skew,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  ring

def act (a A : Four) := a * A * aᵀ

theorem act_skew (a A : Four) (h : Aᵀ = -A) : (act a A)ᵀ = -act a A := by
  simp [act,transpose_mul,h,Matrix.mul_assoc]

theorem pf_act (a : U ℂ 4) (A : Four) (h : Aᵀ = -A) :
    pf (act a.val A) = a.val.det * pf A := by
  let f := fun b : U ℂ 4 => (star b.val).det * pf (act b.val A)
  have hf : Continuous f := by unfold f pf act; fun_prop
  have hs (b : U ℂ 4) : f b ^ 2 = pf A ^ 2 := by
    unfold f
    rw [mul_pow, ← det_pf _ (act_skew _ _ h), ← det_pf _ h]
    unfold act
    rw [det_mul,det_mul,det_transpose]
    have he : (star b.val).det * b.val.det = 1 := by
      rw [← det_mul, b.property.1, det_one]
    calc
      _ = ((star b.val).det * b.val.det)^2 * A.det := by ring
      _ = _ := by rw [he,one_pow,one_mul]
  have hc : Set.MapsTo f Set.univ {pf A,-pf A} := by
    intro b _
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (hs b)
  have : PathConnectedSpace (U ℂ 4) := ⟨⟨1⟩,fun x y => (unitary_joined _ x).symm.trans (unitary_joined _ y)⟩
  have eq : f a = f 1 := isPreconnected_univ.constant_of_mapsTo
    (Set.toFinite {pf A,-pf A}).isDiscrete hf.continuousOn hc trivial trivial
  have e := congrArg (fun z => a.val.det * z) eq
  change a.val.det * ((star a.val).det * _) = _ at e
  rw [← mul_assoc, ← det_mul,a.property.2,det_one,one_mul] at e
  simpa [f,act] using e

theorem trace_square (A : Four) (h : Aᵀ = -A) :
    (star A * A).trace = 2 * (square A : ℂ) := by
  have ha (i j) : A j i = -A i j := congrFun (congrFun h i) j
  have hd (i) : A i i = 0 := by
    have he : (2 : ℂ) * A i i = 0 := by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact (ha i i).symm
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  simp [trace,Matrix.mul_apply,square,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,
    Fin.sum_univ_succ,star_eq_conjTranspose,hd,ha 0 1,ha 0 2,ha 0 3,ha 1 2,ha 1 3,ha 2 3]
  ring

theorem square_act (a : U ℂ 4) (A : Four) (h : Aᵀ = -A) :
    square (act a.val A) = square A := by
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [← trace_square _ (act_skew _ _ h), ← trace_square _ h]
  unfold act
  have he : a.valᵀ * star (a.valᵀ) = 1 := by
    change a.valᵀ * (star a.val)ᵀ = _
    rw [← transpose_mul,a.property.1,transpose_one]
  rw [star_mul,star_mul,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc a.valᵀ,he,Matrix.one_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ a.val,a.property.1,Matrix.mul_one]

theorem gap (a b : ℂ) : ‖b - star a‖^2 = ‖a‖^2 + ‖b‖^2 - 2 * (a*b).re := by
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem fixed_of_pf {A : Four} (h : Aᵀ = -A) (e : pf A = (square A : ℂ)/2) : Fixed A := by
  have he := congrArg Complex.re e
  simp [pf,square,-Complex.ofReal_pow] at he
  have hg : ‖A 2 3 - star (A 0 1)‖^2 + ‖A 1 3 - star (-A 0 2)‖^2 +
      ‖A 1 2 - star (A 0 3)‖^2 = 0 := by
    simp only [gap]
    simp
    linarith
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at hg
  simp only [sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,star_neg] at hg
  exact ⟨h,hg.1.1,hg.1.2,hg.2⟩

theorem fixed_act (a : SU ℂ 4) {A : Four} (h : Fixed A) : Fixed (act a.val.val A) := by
  apply fixed_of_pf (act_skew _ _ h.1)
  rw [pf_act a.val _ h.1,a.property,one_mul,square_act a.val _ h.1,pf_fixed h]

theorem basis_ker : LinearMap.ker basis = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have h := basis_frame.2 v
  rw [hv,show square 0 = 0 by simp [square],eq_comm] at h
  funext i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (v j))).mp h i (Finset.mem_univ i))

abbrev V := Fin 6 → ℝ

def action (a : SU ℂ 4) : V →ₗ[ℝ] V where
  toFun v := basis.leftInverse (act a.val.val (basis v))
  map_add' v w := by simp [act,Matrix.mul_add,Matrix.add_mul]
  map_smul' r v := by simp [act]

theorem action_eq (a : SU ℂ 4) (v : V) :
    basis (action a v) = act a.val.val (basis v) := by
  have hf := fixed_act a ((basis_frame.1 _).mpr ⟨v,rfl⟩)
  obtain ⟨w,hw⟩ := (basis_frame.1 _).mp hf
  change basis (basis.leftInverse _) = _
  rw [← hw,LinearMap.leftInverse_apply_of_inj basis_ker]

theorem preserves (a : SU ℂ 4) (v : V) :
    ∑ i, (action a v i)^2 = ∑ i, v i^2 := by
  rw [← basis_frame.2,action_eq,square_act a.val _ ((basis_frame.1 _).mpr ⟨v,rfl⟩).1,basis_frame.2]

theorem pairing (a : SU ℂ 4) (v w : V) :
    ∑ i, action a v i * action a w i = ∑ i, v i * w i := by
  have h := preserves a (v+w)
  simp only [map_add,Pi.add_apply,add_sq,Finset.sum_add_distrib,
    mul_assoc,← Finset.mul_sum,preserves] at h
  linarith

def orth (a : SU ℂ 4) : U ℝ 6 :=
  ⟨LinearMap.toMatrix' (action a), by
    rw [mem_unitaryGroup_iff',star_eq_conjTranspose]
    ext i j
    simpa [Matrix.mul_apply,LinearMap.toMatrix'_apply,Pi.single_apply,Matrix.one_apply,
      eq_comm] using pairing a (Pi.single i 1) (Pi.single j 1)⟩

theorem orth_cont : Continuous orth := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  simp only [LinearMap.toMatrix'_apply]
  exact (continuous_apply i).comp (basis.leftInverse.continuous_of_finiteDimensional.comp
    (show Continuous (fun a : SU ℂ 4 => act a.val.val (basis (Pi.single j 1))) by
      unfold act; fun_prop))

def special (a : U ℂ 4) : SU ℂ 4 :=
  ⟨a * ⟨block (1 : U ℂ 3) (star a.val.det),
    block_mem _ _ (by rw [star_star]; exact (det_of_mem_unitary a.property).1)⟩, by
    change (a.val * block (1 : U ℂ 3) (star a.val.det)).det = 1
    rw [det_mul,block_det]
    simpa using (det_of_mem_unitary a.property).2⟩

theorem special_eq (a : SU ℂ 4) : special a.val = a := by
  apply Subtype.ext
  apply Subtype.ext
  change a.val.val * block (1 : U ℂ 3) (star a.val.val.det) = _
  have e : (!![(1 : ℂ)]) = 1 := by ext i j; fin_cases i; fin_cases j; simp
  simp [a.property,block,e,fromBlocks_one]

theorem special_cont : Continuous special := by
  apply Continuous.subtype_mk
  apply Continuous.mul continuous_id
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  simp only [block,submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp [fromBlocks] <;> first | exact continuous_const | fun_prop

theorem orth_eq (a : SU ℂ 4) (v : V) :
    basis ((orth a).val.mulVec v) = act a.val.val (basis v) := by
  simpa [orth] using action_eq a v

theorem orth_origin : orth (origin ℂ 4) = 1 := by
  apply Subtype.ext
  apply ext_iff_mulVec.mpr
  intro v
  apply LinearMap.ker_eq_bot.mp basis_ker
  rw [orth_eq]
  simp [origin,act]

theorem orth_det (a : SU ℂ 4) : (orth a).val.det = 1 := by
  have h := (unitary_joined 4 a.val).map special_cont
  change Joined (special (origin ℂ 4).val) (special a.val) at h
  rw [special_eq,special_eq] at h
  have he := joined_det (h.map orth_cont)
  simpa [orth_origin] using he.symm

def rho : C(SU ℂ 4, SU ℝ 6) :=
  ⟨fun a => ⟨orth a,orth_det a⟩, orth_cont.subtype_mk _⟩

theorem rho_mul (a b c : SU ℂ 4) (h : a.val.val * b.val.val = c.val.val) :
    (rho a).val.val * (rho b).val.val = (rho c).val.val := by
  change (orth a).val * (orth b).val = (orth c).val
  apply ext_iff_mulVec.mpr
  intro v
  apply LinearMap.ker_eq_bot.mp basis_ker
  rw [← mulVec_mulVec,orth_eq,orth_eq,orth_eq,← h]
  simp [act,transpose_mul,Matrix.mul_assoc]

theorem rho_fibers (a b : SU ℂ 4) :
    rho a = rho b ↔ a.val.val = b.val.val ∨ a.val.val = -b.val.val := by
  rw [← exterior_fibers]
  constructor
  · intro he B hb
    obtain ⟨v,rfl⟩ := (basis_frame.1 _).mp hb
    have h : orth a = orth b := congrArg Subtype.val he
    exact (orth_eq a v).symm.trans (h ▸ orth_eq b v : basis ((orth a).val.mulVec v) = _)
  · intro he
    apply Subtype.ext
    apply Subtype.ext
    change (orth a).val = (orth b).val
    apply ext_iff_mulVec.mpr
    intro v
    apply LinearMap.ker_eq_bot.mp basis_ker
    rw [orth_eq,orth_eq]
    exact he _ ((basis_frame.1 _).mpr ⟨v,rfl⟩)

open scoped Matrix.Norms.L2Operator in
theorem compactSU : CompactSpace (SU ℂ 4) := by
  have hu : IsCompact (unitary Four : Set Four) := by
    apply (isCompact_sphere (0 : Four) 1).of_isClosed_subset isClosed_unitary
    intro A hA
    exact mem_sphere_zero_iff_norm.mpr (CStarRing.norm_coe_unitary ⟨A,hA⟩)
  have : CompactSpace (U ℂ 4) := isCompact_iff_compactSpace.mp hu
  exact isCompact_iff_compactSpace.mp
    (isClosed_eq (continuous_subtype_val.matrix_det) continuous_const).isCompact

def anti (a : SU ℂ 4) : SU ℂ 4 :=
  ⟨⟨-a.val.val, by rw [mem_unitaryGroup_iff]; simp [a.val.property.2]⟩, by
    change (-a.val.val).det = 1
    norm_num [det_neg,a.property]⟩

theorem anti_cont : Continuous anti :=
  ((continuous_subtype_val.comp continuous_subtype_val).neg.subtype_mk _).subtype_mk _

theorem anti_ne (a : SU ℂ 4) : a ≠ anti a := by
  intro h
  have he : a.val.val = -a.val.val := congrArg (fun b : SU ℂ 4 => b.val.val) h
  have hz : a.val.val = 0 := by
    ext i j
    have e : a.val.val i j = -a.val.val i j := congrFun (congrFun he i) j
    have ez : (2 : ℂ) * a.val.val i j = 0 := by
      rw [two_mul,← neg_eq_iff_add_eq_zero]; exact e.symm
    exact (mul_eq_zero.mp ez).resolve_left (by norm_num)
  have hh := a.property
  rw [hz,det_zero] at hh
  exact zero_ne_one hh

theorem rho_eq (a b : SU ℂ 4) : rho a = rho b ↔ a = b ∨ a = anti b := by
  rw [rho_fibers]
  exact or_congr (Subtype.ext_iff.trans Subtype.ext_iff).symm
    ⟨fun h => Subtype.ext (Subtype.ext h),fun h => congrArg (fun z : SU ℂ 4 => z.val.val) h⟩

theorem covering_of_surj (hs : Function.Surjective rho) : IsCoveringMap rho := by
  have : CompactSpace (SU ℂ 4) := compactSU
  have hq := rho.continuous.isClosedMap.isQuotientMap rho.continuous hs
  have ho : IsOpenMap rho := by
    intro s h
    rw [← hq.isCoinducing.isOpen_preimage]
    have eq : rho ⁻¹' (rho '' s) = s ∪ anti ⁻¹' s := by
      ext x
      simp only [Set.mem_preimage,Set.mem_image,rho_eq,Set.mem_union]
      grind
    rw [eq]
    exact h.union (h.preimage anti_cont)
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro a
  obtain ⟨s,t,hso,hto,ha,hb,hd⟩ := t2_separation (anti_ne a)
  have h := hso.inter (hto.preimage anti_cont)
  refine ⟨_,h.mem_nhds ⟨ha,hb⟩, .of_continuous_injective_isOpenMap
    (rho.continuous.comp continuous_subtype_val) ?_ (ho.comp h.isOpenMap_subtype_val)⟩
  intro x y e
  rcases (rho_eq x.val y.val).mp e with he|he
  · exact Subtype.ext he
  · exact False.elim (Set.disjoint_left.mp hd x.property.1 (he.symm ▸
      (show anti y.val ∈ t from y.property.2)))

theorem cover_of_surj (hs : Function.Surjective rho) : SixPlaneSpec.coverType :=
  ⟨basis,basis_frame,rho,covering_of_surj hs,hs,rho_fibers,rho_mul,orth_eq⟩

theorem clifford {A : Four} (h : Fixed A) : A * star A = pf A • (1 : Four) := by
  rw [fixed_eq h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew, star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_succ,pf,one_apply] <;> ring

abbrev E := EuclideanSpace ℝ (Fin 6)

def X : E →ₗ[ℝ] Four := Real.sqrt 2 • (basis.comp (WithLp.linearEquiv 2 ℝ V).toLinearMap)

theorem X_fixed (u : E) : Fixed (X u) :=
  (basis_frame.1 _).mpr ⟨Real.sqrt 2 • u.ofLp, by simp [X]⟩

theorem X_pf (u : E) : pf (X u) = (‖u‖^2 : ℝ) := by
  rw [pf_fixed (X_fixed u)]
  have he : X u = basis (Real.sqrt 2 • u.ofLp) := by simp [X]
  rw [he,basis_frame.2,EuclideanSpace.norm_sq_eq]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    ← Finset.mul_sum,Real.norm_eq_abs,sq_abs]
  push_cast
  ring

theorem X_mul (u : E) : X u * star (X u) = (‖u‖^2 : ℝ) • (1 : Four) := by
  rw [clifford (X_fixed u),X_pf,Complex.coe_smul]

theorem X_unit (u : E) (h : ‖u‖ = 1) : ∃ a : SU ℂ 4, a.val.val = X u := by
  refine ⟨⟨⟨X u,mem_unitaryGroup_iff.mpr ?_⟩,?_⟩,rfl⟩
  · simp [X_mul,h]
  · change (X u).det = 1
    rw [det_pf _ (X_fixed u).1,X_pf,h]
    norm_num

open Submodule
open private mat reflMat two_paths from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ClassicalGroups

theorem X_polar (u v : E) :
    X u * star (X v) + X v * star (X u) = (2 * inner ℝ u v) • (1 : Four) := by
  have h := X_mul (u+v)
  rw [map_add,star_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,X_mul,X_mul,
    norm_add_sq_real,add_smul,add_smul] at h
  exact add_left_cancel (add_right_cancel (by simpa only [add_assoc] using h :
    (‖u‖^2 : ℝ) • (1 : Four) + (X u * star (X v) + X v * star (X u)) +
      (‖v‖^2 : ℝ) • (1 : Four) = _ + _ + (‖v‖^2 : ℝ) • (1 : Four)))

theorem X_reflect (u v : E) (hu : ‖u‖ = 1) :
    X ((ℝ ∙ u)ᗮ.reflection v) = -(X u * star (X v) * X u) := by
  have e : star (X u) * X u = 1 := by
    obtain ⟨a,ha⟩ := X_unit u hu
    rw [← ha]; exact a.val.property.1
  have h := congrArg (fun z : Four => z * X u) (X_polar u v)
  simp only [Matrix.add_mul,Matrix.mul_assoc (X v),e,Matrix.mul_one,
    Matrix.smul_mul,Matrix.one_mul] at h
  rw [reflection_orthogonal_apply,reflection_singleton_apply,hu]
  simp only [RCLike.ofReal_real_eq_id,id_eq,one_pow,div_one,map_neg,map_sub,
    map_smul,two_nsmul,← two_smul ℝ,smul_smul,← h]
  abel
theorem pair_lift (u w : E) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ a : SU ℂ 4, ∀ v : E, X ((ℝ ∙ u)ᗮ.reflection ((ℝ ∙ w)ᗮ.reflection v)) =
      act a.val.val (X v) := by
  obtain ⟨a,ha⟩ := X_unit u hu
  obtain ⟨b,hb⟩ := X_unit w hw
  refine ⟨⟨a.val * b.val⁻¹,?_⟩,?_⟩
  · change (a.val.val * star b.val.val).det = 1
    rw [det_mul,a.property,one_mul]
    simpa only [det_mul,b.property,mul_one,det_one] using congrArg Matrix.det b.val.property.1
  intro v
  change _ = act (a.val.val * star b.val.val) _
  have ht : (star (X w))ᵀ = -star (X w) := by
    change star ((X w)ᵀ) = _
    rw [(X_fixed w).1,star_neg]
  rw [ha,hb,X_reflect _ _ hu,X_reflect _ _ hw,act,transpose_mul,ht,(X_fixed u).1]
  simp [star_mul,Matrix.mul_assoc]

open scoped Matrix.Norms.L2Operator in
theorem mat_vec (g : E ≃ₗᵢ[ℝ] E) (v : E) :
    (mat g).val.mulVec v.ofLp = (g v).ofLp := by
  change ((Matrix.toEuclideanCLM (n := Fin 6) (𝕜 := ℝ)) (mat g).val v).ofLp = _
  change ((Matrix.toEuclideanCLM (n := Fin 6) (𝕜 := ℝ)) ((Matrix.toEuclideanCLM (n := Fin 6) (𝕜 := ℝ)).symm
    (Unitary.linearIsometryEquiv.symm g).val) v).ofLp = _
  rw [StarAlgEquiv.apply_symm_apply]
  rfl

theorem orth_X (a : SU ℂ 4) (v : E) :
    X (WithLp.toLp 2 ((orth a).val.mulVec v.ofLp)) = act a.val.val (X v) := by
  change Real.sqrt 2 • basis ((orth a).val.mulVec v.ofLp) =
    act a.val.val (Real.sqrt 2 • basis v.ofLp)
  rw [orth_eq]
  simp [act]

theorem X_inj : Function.Injective X := by
  intro u v h
  change Real.sqrt 2 • basis u.ofLp = Real.sqrt 2 • basis v.ofLp at h
  exact (WithLp.linearEquiv 2 ℝ V).injective (LinearMap.ker_eq_bot.mp basis_ker
    (smul_right_injective _ (by positivity : Real.sqrt 2 ≠ 0) h))

theorem refl_pair (u w : E) (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ a : SU ℂ 4, orth a = reflMat u * reflMat w := by
  have normed (v : E) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  obtain ⟨a,h⟩ := pair_lift _ _ (normed u hu) (normed w hw)
  have eq (v : E) (hv : v ≠ 0) : (ℝ ∙ ‖v‖⁻¹ • v)ᗮ.reflection = (ℝ ∙ v)ᗮ.reflection :=
    congrArg (fun p : Submodule ℝ E => pᗮ.reflection)
      (span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by positivity : ‖v‖⁻¹ ≠ 0)) v)
  rw [eq u hu,eq w hw] at h
  refine ⟨a,Subtype.ext (ext_iff_mulVec.mpr ?_)⟩
  intro v
  let z : E := WithLp.toLp 2 v
  have he := X_inj ((orth_X a z).trans (h z).symm)
  rw [reflMat,reflMat,← map_mul]
  change (orth a).val.mulVec z.ofLp = (mat _).val.mulVec z.ofLp
  rw [mat_vec]
  exact congrArg (fun x : E => x.ofLp) he

theorem orth_mul (a b : SU ℂ 4) : ∃ c, orth c = orth a * orth b := by
  let c : SU ℂ 4 := ⟨a.val*b.val,by
    change (a.val.val*b.val.val).det = 1
    rw [det_mul,a.property,b.property,one_mul]⟩
  exact ⟨c,Subtype.ext (rho_mul a b c rfl).symm⟩

theorem lift_or_reflect (g : U ℝ 6) :
    (∃ a, orth a = g) ∨ ∃ (u : E) (a : SU ℂ 4), u ≠ 0 ∧ reflMat u * orth a = g := by
  obtain ⟨l,hlen,hl⟩ := (mat.symm g).reflections_generate_dim
  rw [← mat.apply_symm_apply g,hl]
  clear hl hlen
  induction l with
  | nil =>
    left
    exact ⟨origin ℂ 4,by simp [orth_origin]⟩
  | cons u l ih =>
    rw [List.map_cons,List.prod_cons,map_mul]
    by_cases hu : u = 0
    · have e : (ℝ ∙ u)ᗮ.reflection = 1 := by
        apply LinearIsometryEquiv.ext
        intro x
        exact (reflection_eq_self_iff x).mpr (by simp [hu])
      rw [e,map_one,one_mul]
      exact ih
    rcases ih with ⟨a,ha⟩|⟨w,a,hw,ha⟩
    · exact Or.inr ⟨u,a,hu,by rw [← ha]; rfl⟩
    · obtain ⟨b,hb⟩ := refl_pair u w hu hw
      obtain ⟨c,hc⟩ := orth_mul b a
      exact Or.inl ⟨c,by rw [hc,hb,mul_assoc,ha]; rfl⟩

theorem rho_surj : Function.Surjective rho := by
  intro g
  rcases lift_or_reflect g.val with ⟨a,h⟩|⟨u,a,hu,h⟩
  · exact ⟨a,Subtype.ext h⟩
  obtain ⟨b,hb⟩ := (ClassicalGroups.components 6 (by decide)).2.2
  have hd : (reflMat u).val.det = -1 := by
    rcases two_paths (by decide : 1 < 6) u hu b with e|e
    · have := joined_det e
      norm_num [hb] at this
    · exact (joined_det e).symm.trans hb
  have he := g.property
  rw [← h] at he
  change ((reflMat u).val * (orth a).val).det = 1 at he
  norm_num [det_mul,hd,orth_det] at he

theorem cover : SixPlaneSpec.coverType := cover_of_surj rho_surj

open P202Specs.Topology
open private rimHomeo from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_6
open private column special_values from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ClassicalGroups

def lastMap {b : Rim 6} (g : T ℝ b 6) : C(Rim 6,Rim 6) :=
  ⟨fun x => rimHomeo 6 (column ℝ 5 (g.map x)), (rimHomeo 6).continuous.comp ((column ℝ 5).continuous.comp g.map.continuous)⟩

theorem euler_iff {b : Rim 6} (g : T ℝ b 6) (d : ℤ) :
    Euler g d ↔ ∀ z : (JointTopology.DiskDegree.B 6).obj (TopCat.of (Rim 6)),
      (JointTopology.DiskDegree.B 6).map (TopCat.ofHom (lastMap g)) z = d • z := by
  constructor
  · rintro ⟨f,hf,h⟩
    have e : f = lastMap g := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext
      · exact (WithLp.linearEquiv 2 ℝ V).injective (funext (hf x))
      · exact (f x).property.trans ((lastMap g x).property.symm)
    rwa [← e]
  · exact fun h => ⟨lastMap g,fun _ _ => rfl,h⟩

theorem rim_sc (j : ℕ) (hj : 2 ≤ j) : SimplyConnectedSpace (Rim (j+1)) :=
  (rimHomeo _).toHomotopyEquiv.simplyConnectedSpace_iff.mp (P202.Topology.spheresSimplyConnected j hj).2

theorem rim_lpc (j : ℕ) : LocallyPathConnectedSpace (Rim (j+1)) := by
  have : LocallyPathConnectedSpace (Metric.sphere (0 : Horizontal (j+1)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin j)) _
  exact (rimHomeo _).locallyPathConnectedSpace

variable {j : ℕ} {b : Rim (j+1)}

def toSO (hj : 2 ≤ j) (g : T ℝ b 6) : C(Rim (j+1),SU ℝ 6) := by
  have := rim_sc j hj
  exact ⟨fun x => ⟨g.map x,special_values g.map b g.point x⟩, g.map.continuous.subtype_mk _⟩

theorem rho_origin : rho (origin ℂ 4) = origin ℝ 6 := Subtype.ext orth_origin

theorem lifts (hj : 2 ≤ j) (g : T ℝ b 6) :
    ∃! f : C(Rim (j+1), SU ℂ 4), f b = origin ℂ 4 ∧ rho ∘ f = toSO hj g := by
  have := rim_sc j hj
  have := rim_lpc j
  apply (covering_of_surj rho_surj).existsUnique_continuousMap_lifts
  exact rho_origin.trans (Subtype.ext g.point.symm)

def lift (hj : 2 ≤ j) (g : T ℝ b 6) := (lifts hj g).choose
theorem lift_base (hj : 2 ≤ j) (g : T ℝ b 6) : lift hj g b = origin ℂ 4 :=
  (lifts hj g).choose_spec.1.1
theorem lift_eq (hj : 2 ≤ j) (g : T ℝ b 6) (x) : orth (lift hj g x) = g.map x :=
  congrArg Subtype.val (congrFun (lifts hj g).choose_spec.1.2 x)

def lifted (hj : 2 ≤ j) (g : T ℝ b 6) : T ℂ b 4 :=
  ⟨⟨fun x => (lift hj g x).val, continuous_subtype_val.comp (lift hj g).continuous⟩,
    congrArg Subtype.val (lift_base hj g)⟩

def mulSU (a c : SU ℂ 4) : SU ℂ 4 :=
  ⟨a.val*c.val,by
    change (a.val.val*c.val.val).det = 1
    rw [det_mul,a.property,c.property,one_mul]⟩

def liftMul (hj : 2 ≤ j) (g h : T ℝ b 6) : C(Rim (j+1),SU ℂ 4) :=
  ⟨fun x => mulSU (lift hj g x) (lift hj h x),by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp (lift hj g).continuous).mul
      (continuous_subtype_val.comp (lift hj h).continuous)⟩

theorem liftMul_eq (hj : 2 ≤ j) (g h : T ℝ b 6) :
    liftMul hj g h = lift hj (ClassicalGroups.product g h) := by
  apply (lifts hj (ClassicalGroups.product g h)).choose_spec.2
  constructor
  · change mulSU (lift hj g b) (lift hj h b) = _
    rw [lift_base,lift_base]
    exact Subtype.ext (one_mul (1 : U ℂ 4))
  · funext x
    apply Subtype.ext
    change orth (liftMul hj g h x) = g.map x * h.map x
    rw [← lift_eq hj g x,← lift_eq hj h x]
    exact Subtype.ext (rho_mul (lift hj g x) (lift hj h x) (liftMul hj g h x) rfl).symm

theorem lift_product (hj : 2 ≤ j) (g h : T ℝ b 6) :
    lifted hj (ClassicalGroups.product g h) = ClassicalGroups.product (lifted hj g) (lifted hj h) := by
  have ext : ∀ p q : T ℂ b 4, p.map = q.map → p = q := by
    rintro ⟨u,hu⟩ ⟨v,hv⟩ (e : u = v)
    subst v
    rfl
  apply ext
  exact ContinuousMap.ext fun x => congrArg Subtype.val (DFunLike.congr_fun (liftMul_eq hj g h).symm x)

theorem lift_homotopy (hj : 2 ≤ j) (g h : T ℝ b 6) :
    Nonempty ((lifted hj g).BasedHomotopy (lifted hj h)) ↔ Nonempty (g.BasedHomotopy h) := by
  have := rim_sc j hj
  constructor
  · intro H
    let p : C(U ℂ 4,U ℝ 6) := ⟨fun a => orth (special a),orth_cont.comp special_cont⟩
    have eq (z : T ℝ b 6) : p.comp (lifted hj z).map = z.map := by
      apply ContinuousMap.ext
      intro x
      change orth (special (lift hj z x).val) = z.map x
      rw [special_eq,lift_eq]
    have hh := ContinuousMap.HomotopicRel.comp_continuousMap H p
    rw [eq,eq] at hh
    exact hh
  · rintro ⟨H⟩
    have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,le_rfl,zero_le_one⟩)
    let F : (toSO hj g).HomotopyRel (toSO hj h) {b} :=
      { toFun := fun p => ⟨H p,special_values H.toContinuousMap (0,b)
          ((H.map_zero_left b).trans g.point) p⟩
        continuous_toFun := H.continuous.subtype_mk _
        map_zero_left := fun x => Subtype.ext (H.map_zero_left x)
        map_one_left := fun x => Subtype.ext (H.map_one_left x)
        prop' := fun t x hx => Subtype.ext (H.prop' t x hx) }
    have HH : (lift hj g).HomotopyRel (lift hj h) {b} :=
      (covering_of_surj rho_surj).liftHomotopyRel F
        ⟨b,rfl,(lift_base hj g).trans (lift_base hj h).symm⟩
        (lifts hj g).choose_spec.1.2 (lifts hj h).choose_spec.1.2
    exact ⟨HH.compContinuousMap (⟨Subtype.val,continuous_subtype_val⟩ : C(SU ℂ 4,U ℂ 4))⟩

def detCircle {k : ℕ} (a : U ℂ (k+1)) : Circle :=
  ⟨a.val.det, mem_sphere_zero_iff_norm.mpr (CStarRing.norm_of_mem_unitary (det_of_mem_unitary a.property))⟩

def correct {k : ℕ} (a : U ℂ (k+1)) (t : Circle) : U ℂ (k+1) :=
  a * ⟨block (1 : U ℂ k) (star t.val), block_mem _ _ (by
    rw [star_star]
    simp [mul_comm,Complex.mul_conj,normSq_eq_norm_sq])⟩

theorem correct_one {k : ℕ} (a : U ℂ (k+1)) : correct a 1 = a := by
  apply Subtype.ext
  change a.val * block (1 : U ℂ k) (star (1 : ℂ)) = _
  have e : (!![(1 : ℂ)]) = 1 := by ext i j; fin_cases i; fin_cases j; simp
  simp [block,e,fromBlocks_one]

theorem correct_cont {k : ℕ} : Continuous (fun p : U ℂ (k+1) × Circle => correct p.1 p.2) := by
  apply Continuous.mul continuous_fst
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  simp only [block,submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp [fromBlocks] <;> first | exact continuous_const | fun_prop

theorem represent (hj : 2 ≤ j) (f : T ℂ b 4) :
    ∃ g : T ℝ b 6, Nonempty ((lifted hj g).BasedHomotopy f) := by
  have := rim_sc j hj
  have := rim_lpc j
  let F : C(Rim (j+1), SU ℂ 4) := ⟨_, special_cont.comp f.map.continuous⟩
  have hF : F b = origin ℂ 4 := by
    change special (f.map b) = _
    rw [f.point]; exact special_eq (origin ℂ 4)
  let g : T ℝ b 6 := ⟨⟨orth ∘ F,orth_cont.comp F.continuous⟩,by
    change orth (F b) = 1
    rw [hF,orth_origin]⟩
  have gl : F = lift hj g := (lifts hj g).choose_spec.2 F ⟨hF,rfl⟩
  let d : C(Rim (j+1),Circle) :=
    ⟨fun x => detCircle (f.map x), (f.map.continuous.subtype_val.matrix_det).subtype_mk _⟩
  have hd : d b = 1 := by
    change detCircle (f.map b) = _
    rw [f.point]
    exact Subtype.ext Matrix.det_one
  obtain ⟨l,⟨hl,he⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    d b 0 (Circle.exp_zero.trans hd.symm)
  refine ⟨g,⟨{
    toFun := fun p => correct (f.map p.2) (Circle.exp ((1-p.1.val)*l p.2))
    continuous_toFun := correct_cont.comp ((f.map.continuous.comp continuous_snd).prodMk (by fun_prop))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩⟩
  · intro x
    change correct (f.map x) (Circle.exp ((1-(0 : unitInterval).val)*l x)) = (lift hj g x).val
    rw [← gl]
    simp only [show (0 : unitInterval).val = 0 from rfl,sub_zero,one_mul,show Circle.exp (l x) = d x from congrFun he x]
    rfl
  · intro x
    simp [correct_one]
  · intro t x hx
    have hx' : x = b := hx
    subst x
    change correct (f.map b) (Circle.exp ((1-t.val)*l b)) = (lift hj g b).val
    rw [hl,mul_zero,Circle.exp_zero,correct_one,f.point,lift_base]
    rfl

def invariant (hj : 2 ≤ j) (g : T ℝ b 6) := clutchClass (lifted hj g)

theorem classify (hj : 2 ≤ j) (h6 : j ≤ 6) (b : Rim (j+1)) :
    Function.Surjective (invariant (b := b) hj) ∧
    (∀ g h : T ℝ b 6, invariant hj (ClassicalGroups.product g h) = invariant hj g + invariant hj h) ∧
    ∀ g h : T ℝ b 6, invariant hj g = invariant hj h ↔ Nonempty (g.BasedHomotopy h) := by
  have hr : j/2+1 ≤ 4 := by omega
  refine ⟨?_,?_,?_⟩
  · intro z
    obtain ⟨f,rfl⟩ := clutch_surjective stable_complex (complex_range b) hr z
    obtain ⟨g,hg⟩ := represent hj f
    exact ⟨g,clutch_homotopy hg⟩
  · intro g h
    unfold invariant
    rw [lift_product,clutch_product stable_complex]
  · intro g h
    rw [← lift_homotopy hj]
    exact ⟨clutch_injective (complex_range b) hr stable_complex _ _,clutch_homotopy⟩

open JointGeometry.Spectra.Specs PeriodicTheory BundleKSpec
open scoped OnePoint
set_option backward.isDefEq.respectTransparency false

theorem powerModel (n : ℕ) :
    ∃ e : PowerSpec.sphere n ≃ₜ suspended n S0, e (PowerSpec.sphere n).point = (suspended n S0).point := by
  induction n with
  | zero =>
    let e : Bool ≃ (Unit ⊕ PUnit) :=
      { toFun := fun x => if x then .inl () else .inr PUnit.unit
        invFun := fun x => Sum.elim (fun _ => true) (fun _ => false) x
        left_inv := by intro x; cases x <;> rfl
        right_inv := by rintro (x|x) <;> rfl }
    exact ⟨(show Continuous e from continuous_of_discreteTopology).homeoOfEquivCompactToT2,rfl⟩
  | succ n ih =>
    obtain ⟨e,he⟩ := ih
    let f : BasedMap (PowerSpec.sphere n) (suspended n S0) := ⟨⟨e,e.continuous⟩,he⟩
    let g : BasedMap (suspended n S0) (PowerSpec.sphere n) :=
      ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr he.symm⟩
    rw [suspended,Function.iterate_succ_apply',PowerSpec.sphere]
    refine ⟨{ toFun := (suspMap f).hom
              invFun := (suspMap g).hom
              continuous_toFun := (suspMap f).hom.continuous
              continuous_invFun := (suspMap g).hom.continuous
              left_inv := ?_
              right_inv := ?_ },(suspMap f).point_eq⟩
    · rintro ⟨t,x⟩
      exact congrArg (suspMk _ t) (e.symm_apply_apply x)
    · rintro ⟨t,x⟩
      exact congrArg (suspMk _ t) (e.apply_symm_apply x)

abbrev Ambient (n : ℕ) := WithLp 2 (Horizontal n × ℝ)

def standard (n : ℕ) : Sphere n ≃ₜ Metric.sphere (0 : Ambient n) 1 :=
  (WithLp.homeomorphProd 2 (Horizontal n) ℝ).symm.subtype (fun x => by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2]
    simp; rfl)

theorem onePointModel {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] (n : ℕ) (v : Metric.sphere (0 : D) 1)
    (hd : Module.finrank ℝ D = Module.finrank ℝ (Horizontal n) + 1) :
    ∃ f : OnePoint (Horizontal n) ≃ₜ Metric.sphere (0 : D) 1, f ∞ = v := by
  have hv : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have : Fact (Module.finrank ℝ D = Module.finrank ℝ (Horizontal n) + 1) := ⟨hd⟩
  have hv₀ : v.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have ed : Module.finrank ℝ (Horizontal n) = Module.finrank ℝ (ℝ ∙ v.val)ᗮ :=
    (finrank_orthogonal_span_singleton hv₀).symm
  let e : Horizontal n ≃ₜ (ℝ ∙ v.val)ᗮ :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq ed).some.toHomeomorph
  refine ⟨e.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere hv),?_⟩
  rw [Homeomorph.trans_apply,show e.onePointCongr ∞ = ∞ from rfl,
    onePointHyperplaneHomeoUnitSphere,OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty]

theorem model (n : ℕ) (b : Rim n) :
    ∃ e : suspended n S0 ≃ₜ Sphere n, e (suspended n S0).point = b.val := by
  have hd : Module.finrank ℝ (Ambient n) = Module.finrank ℝ (Horizontal n) + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (Horizontal n × ℝ)).finrank_eq]
    simp
  obtain ⟨e,he⟩ := onePointModel n (standard n b.val) hd
  obtain ⟨s,hs⟩ := Assembly.sphere_chart n
  obtain ⟨p,hp⟩ := powerModel n
  refine ⟨p.symm.trans (s.symm.trans (e.trans (standard n).symm)),?_⟩
  rw [Homeomorph.trans_apply,← hp,Homeomorph.symm_apply_apply,Homeomorph.trans_apply,
    ← hs,Homeomorph.symm_apply_apply,Homeomorph.trans_apply,he,Homeomorph.symm_apply_apply]

def sphereK (n : ℕ) (b : Rim n) : red ℂ b ≃+ G n S0 := by
  have : CompactSpace (Sphere n) := sphereCompact n
  have : CompactSpace (based (Sphere n) b.val) := sphereCompact n
  have : T2Space (based (Sphere n) b.val) := inferInstanceAs (T2Space (Sphere n))
  have := (niceN niceZero n).1
  have := (niceN niceZero n).2
  exact Products.reducedEquiv (A := suspended n S0) (B := based (Sphere n) b.val)
    (model n b).choose (model n b).choose_spec

def number {m : ℕ} (hm : 1 ≤ m) {b : Rim ((2*m+1)+1)} (g : T ℝ b 6) : ℤ :=
  (evenIso (m+1)).symm (sphereK _ b (invariant (by omega) g))

theorem cyclic {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 2)
    (b : Rim ((2*m+1)+1)) : Cyclic b (number hm) := by
  obtain ⟨hs,hp,he⟩ := classify (j := 2*m+1) (by omega) (by omega) b
  refine ⟨(evenIso (m+1)).symm.surjective.comp ((sphereK _ b).surjective.comp hs),?_,?_⟩
  · intro g h
    unfold number
    rw [hp,map_add,map_add]
  · intro g h
    unfold number
    rw [(evenIso (m+1)).symm.injective.eq_iff,(sphereK _ b).injective.eq_iff,he]

theorem vanish (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 3) (b : Rim (2*m+1)) (g h : T ℝ b 6) :
    Nonempty (g.BasedHomotopy h) := by
  obtain ⟨_,_,_,_,ho⟩ := spheres
  have := ho m
  apply ((classify (j := 2*m) (by omega) (by omega) b).2.2 g h).mp
  exact (sphereK _ b).injective (Subsingleton.elim _ _)

theorem groups : groupsType := by
  constructor
  · rintro k (rfl|rfl) b
    · exact ⟨_,cyclic (m := 1) (by decide) (by decide) b⟩
    · exact ⟨_,cyclic (m := 2) (by decide) (by decide) b⟩
  · rintro k (rfl|rfl|rfl)
    · exact vanish 1 (by decide) (by decide)
    · exact vanish 2 (by decide) (by decide)
    · exact vanish 3 (by decide) (by decide)

open P202.Topology

theorem cube_product {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (x y z : CubeMap 5 (1 : G)) (hz : ∀ t, z t = x t * y t) :
    cubeClass z = cubeClass x * cubeClass y := by
  let mul : PointedMap (G × G) G (1,1) 1 :=
    ⟨⟨fun p => p.1 * p.2,continuous_fst.mul continuous_snd⟩,one_mul _⟩
  let l : PointedMap G (G × G) 1 (1,1) := ⟨⟨fun a => (a,1),by fun_prop⟩,rfl⟩
  let r : PointedMap G (G × G) 1 (1,1) := ⟨⟨fun a => (1,a),by fun_prop⟩,rfl⟩
  let p : PointedMap (G × G) G (1,1) 1 := ⟨⟨Prod.fst,continuous_fst⟩,rfl⟩
  let q : PointedMap (G × G) G (1,1) 1 := ⟨⟨Prod.snd,continuous_snd⟩,rfl⟩
  let a : CubeMap 5 ((1,1) : G × G) :=
    ⟨⟨_,x.val.continuous.prodMk y.val.continuous⟩,fun t h =>
      Prod.ext (GenLoop.boundary x t h) (GenLoop.boundary y t h)⟩
  have he : cubeClass a = cubeClass (cubeMap l x) * cubeClass (cubeMap r y) := by
    obtain ⟨c,hc⟩ := cubeClass_surjective (cubeClass (cubeMap l x) * cubeClass (cubeMap r y))
    rw [← hc]
    have hp : cubeClass (cubeMap p a) = cubeClass (cubeMap p c) := by
      change cubeClass x = higherInduced 4 p (cubeClass c)
      rw [hc,map_mul]
      change cubeClass x = cubeClass x * (1 : HigherPi 5 G 1)
      rw [mul_one]
    have hq : cubeClass (cubeMap q a) = cubeClass (cubeMap q c) := by
      change cubeClass y = higherInduced 4 q (cubeClass c)
      rw [hc,map_mul]
      change cubeClass y = 1 * cubeClass y
      rw [one_mul]
    obtain ⟨H⟩ := (higherClassEquality _ _ _ _ _).mp hp
    obtain ⟨K⟩ := (higherClassEquality _ _ _ _ _).mp hq
    apply (higherClassEquality _ _ _ _ _).mpr
    exact ⟨{ toFun := fun s => (H s,K s)
             continuous_toFun := H.continuous.prodMk K.continuous
             map_zero_left := fun t => Prod.ext (H.apply_zero t) (K.apply_zero t)
             map_one_left := fun t => Prod.ext (H.apply_one t) (K.apply_one t)
             prop' := fun t s h => Prod.ext (H.prop' t s h) (K.prop' t s h) }⟩
  have h := congrArg (higherInduced 4 mul) he
  rw [map_mul] at h
  have hx : cubeMap mul (cubeMap l x) = x :=
    Subtype.ext (ContinuousMap.ext fun t => mul_one (x t))
  have hy : cubeMap mul (cubeMap r y) = y :=
    Subtype.ext (ContinuousMap.ext fun t => one_mul (y t))
  have ha : cubeMap mul a = z := Subtype.ext (ContinuousMap.ext fun t => (hz t).symm)
  change cubeClass (cubeMap mul a) =
    cubeClass (cubeMap mul (cubeMap l x)) * cubeClass (cubeMap mul (cubeMap r y)) at h
  rwa [hx,hy,ha] at h

open JointTopology.EulerOb JointTopology.DiskDegree CategoryTheory
open private topIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb

theorem degree_move {b : Rim 6} (g : T ℝ b 6) (d : ℤ)
    (h : Degree ((asContinuous (rimHomeo 6).symm).comp
      ((lastMap g).comp (asContinuous (rimHomeo 6)))) d) : Euler g d := by
  rw [euler_iff]
  intro z
  let e := (JointTopology.DiskDegree.B 6).mapIso (topIso (rimHomeo 6))
  have he := h (e.inv z)
  change (JointTopology.DiskDegree.B 6).map ((topIso (rimHomeo 6)).hom ≫
    TopCat.ofHom (lastMap g) ≫ (topIso (rimHomeo 6)).inv) (e.inv z) = _ at he
  rw [Functor.map_comp,Functor.map_comp,ModuleCat.comp_apply,ModuleCat.comp_apply] at he
  apply e.symm.toLinearEquiv.injective
  change e.inv _ = e.inv _
  rw [map_zsmul]
  change e.inv ((JointTopology.DiskDegree.B 6).map (TopCat.ofHom (lastMap g)) (e.hom (e.inv z))) = _ at he
  rwa [show e.hom (e.inv z) = z from e.toLinearEquiv.apply_symm_apply z] at he


theorem degree_map (b : Rim 6) : ∃ d : T ℝ b 6 → ℤ,
    (∀ g, Euler g (d g)) ∧ (∀ g h, d (ClassicalGroups.product g h) = d g + d h) ∧
    ∀ g h, Nonempty (g.BasedHomotopy h) → d g = d h := by
  let p : S 6 := (rimHomeo 6).symm b
  let c := column ℝ 5
  let P : PointedMap (U ℝ 6) (S 6) 1 (c 1) := ⟨c,rfl⟩
  let R : PointedMap (S 6) (Rim 6) p b :=
    ⟨asContinuous (rimHomeo 6),(rimHomeo 6).apply_symm_apply b⟩
  obtain ⟨⟨q,hq⟩,hd⟩ := JointTopology.EulerOb.higher 3 p
  obtain ⟨D,hD⟩ := hd q hq (c 1)
  let f (g : T ℝ b 6) := cubeMap g (cubeMap R q)
  let L (g : T ℝ b 6) := higherInduced 4 P (cubeClass (f g))
  refine ⟨fun g => D (Additive.ofMul (L g)), ?_,?_,?_⟩
  · intro g
    apply degree_move
    have h := hD (P.comp (g.comp R))
    have he : (P.comp (g.comp R)).map = (asContinuous (rimHomeo 6).symm).comp
        ((lastMap g).comp (asContinuous (rimHomeo 6))) := by
      apply ContinuousMap.ext
      intro x
      exact ((rimHomeo 6).symm_apply_apply (c (g.map (rimHomeo 6 x)))).symm
    rw [he] at h
    exact h
  · intro g h
    have e : L (ClassicalGroups.product g h) = L g * L h := by
      unfold L
      rw [cube_product (f g) (f h) _ (fun t => rfl), map_mul]
    dsimp only
    rw [e]
    exact map_add D (Additive.ofMul (L g)) (Additive.ofMul (L h))
  · rintro g h ⟨H⟩
    have e : cubeClass (f g) = cubeClass (f h) :=
      (higherClassEquality _ _ _ _ _).mpr ⟨cubeBasedHomotopy g h H (cubeMap R q)⟩
    unfold L
    dsimp only
    rw [e]

theorem euler_scalar (b : Rim 6) (L : T ℝ b 6 → ℤ) (hL : Cyclic b L) :
    ∃ k : ℤ, ∀ g, Euler g (k * L g) := by
  obtain ⟨d,hd,hp,he⟩ := degree_map b
  choose t ht using hL.1
  have factor (g : T ℝ b 6) : d (t (L g)) = d g := he _ _ ((hL.2.2 _ _).mp (ht _))
  let D : ℤ →+ ℤ := AddMonoidHom.mk' (fun n => d (t n)) (by
    intro m n
    rw [← hp]
    apply he
    apply (hL.2.2 _ _).mp
    rw [hL.2.1,ht,ht,ht])
  refine ⟨D 1,fun g => ?_⟩
  have h : D 1 * L g = d g := by
    have heq := map_zsmul D (L g) (1 : ℤ)
    simp only [zsmul_eq_mul,Int.cast_id,mul_one] at heq
    rw [mul_comm,← heq]
    exact factor g
  rw [h]
  exact hd g

end IndexGeometry.TOP05.SixPlane

noncomputable section
namespace IndexGeometry.TOP05.SixPlane
open ClassicalGroups Matrix BundleGroup BottSpec BottInverse BundleKSpec
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace LoopIndex

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}
abbrev Tr (Y : Type) [TopologicalSpace Y] (n : ℕ) := PlaneBundle.trivial ℂ Y n
abbrev MatLoop (Y : Type) [TopologicalSpace Y] (n : ℕ) := C(Y × Circle,U ℂ n)

def linear (a : U ℂ n) : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun := a.val.mulVec
  invFun := (a⁻¹).val.mulVec
  left_inv v := by rw [mulVec_mulVec,← UnitaryGroup.mul_val,inv_mul_cancel,UnitaryGroup.one_val,one_mulVec]
  right_inv v := by rw [mulVec_mulVec,← UnitaryGroup.mul_val,mul_inv_cancel,UnitaryGroup.one_val,one_mulVec]
  map_add' _ _ := mulVec_add _ _ _
  map_smul' _ _ := mulVec_smul _ _ _

lemma cont_vec (a : Z → U ℂ n) (ha : Continuous a) (v : Z → Fin n → ℂ) :
    Continuous v ↔ Continuous fun t => linear (a t) (v t) := by
  refine ⟨fun hv => ha.subtype_val.matrix_mulVec hv,fun h => ?_⟩
  exact (ha.inv.subtype_val.matrix_mulVec h).congr fun t => (linear (a t)).symm_apply_apply _

def loop (f : MatLoop Y n) : LoopIso (Tr Y n) :=
  isoOf (fun p => linear (f p)) (by
    intro T _ p hp v
    erw [pulled _ _ p hp,pulled _ _ p hp,trivialGood _ _ hp.fst,trivialGood _ _ hp.fst]
    exact cont_vec _ (f.continuous.comp hp) v)

def valK (f : MatLoop Y n) := value (loop f)

variable [CompactSpace Y] [T2Space Y]

lemma hom {f g : MatLoop Y n} (h : f.Homotopic g) : valK f = valK g := by
  obtain ⟨H⟩ := h
  apply value_path
  let e : LoopIso (PencilSpec.cyl (Tr Y n)) :=
    isoOf (fun p => linear (H (p.1.2,p.1.1,p.2))) (by
      intro T _ p hp v
      erw [pulled _ _ p hp,pulled _ _ _ hp.fst,pulled _ _ p hp,pulled _ _ _ hp.fst,
        trivialGood _ _ hp.fst.fst,trivialGood _ _ hp.fst.fst]
      exact cont_vec _ (H.continuous.comp (hp.fst.snd.prodMk (hp.fst.fst.prodMk hp.snd))) v)
  refine ⟨e,?_,?_,by simp⟩
  · intro x w
    change (linear (H (0,x,w))).toLinearMap = (linear (f (x,w))).toLinearMap
    rw [H.apply_zero]
  · intro x w
    change (linear (H (1,x,w))).toLinearMap = (linear (g (x,w))).toLinearMap
    rw [H.apply_one]

lemma diag_cont {a c : Z → U ℂ n} (ha : Continuous a) (hc : Continuous c) :
    Continuous fun x => diagU (a x) (c x) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  simp only [submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;>
    simp only [fromBlocks,of_apply]
  · exact ha.subtype_val.matrix_elem _ _
  · exact continuous_const
  · exact continuous_const
  · exact hc.subtype_val.matrix_elem _ _

def diag (f g : MatLoop Y n) : MatLoop Y (n+n) :=
  ⟨fun x => diagU (f x) (g x),diag_cont f.continuous g.continuous⟩

def unpack (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    (Tr Y (n+n)).Iso ((Tr Y n).sum (Tr Y n)) :=
  isoOf (fun x => (splitVec ℂ n n).trans (join (Tr Y n) (Tr Y n) x)) (by
    intro T _ x hx v
    rw [trivialGood _ _ hx]
    let w := fun t => splitVec ℂ n n (v t)
    refine Iff.trans (b := Continuous w) ?_ ?_
    · exact ⟨fun h => (splitVec ℂ n n).toLinearMap.continuous_of_finiteDimensional.comp h,
        fun h => ((splitVec ℂ n n).symm.toLinearMap.continuous_of_finiteDimensional.comp h).congr
          fun t => LinearEquiv.symm_apply_apply _ _⟩
    have ew : Continuous w ↔ (Continuous (fun t => (w t).1) ∧ Continuous (fun t => (w t).2)) :=
      ⟨fun h => ⟨h.fst,h.snd⟩,fun h => h.1.prodMk h.2⟩
    exact ew.trans (((trivialGood n x hx _).symm.and
      (trivialGood n x hx _).symm).trans (joinCont (Tr Y n) (Tr Y n) x hx _ _).symm))

omit [CompactSpace Y] [T2Space Y] in
lemma diag_value (f g : MatLoop Y n) : valK (diag f g) = valK f + valK g := by
  unfold valK
  rw [← value_sum]
  apply value_change (unpack Y n) (unpack Y n)
  intro x w v
  have h := sumLoop_apply (loop f) (loop g) x w (splitVec ℂ n n v).1 (splitVec ℂ n n v).2
  refine h.trans ?_
  change join (Tr Y n) (Tr Y n) x (_,_) = join (Tr Y n) (Tr Y n) x
    (splitVec ℂ n n ((diagU (f (x,w)) (g (x,w))).val.mulVec v))
  rw [diag_action]; rfl

lemma mul (f g : MatLoop Y n) : valK (f*g) + valK (1 : MatLoop Y n) = valK f + valK g := by
  rw [← diag_value,← diag_value]
  let p := (unitary_joined _ (swapU ℂ n)).somePath
  apply Eq.symm
  apply hom
  refine ⟨{ toFun := fun z => diag f 1 z.2 * ((p z.1)⁻¹ * diag 1 g z.2 * p z.1)
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro z
    change diagU (f z) 1 * ((p 0)⁻¹ * diagU 1 (g z) * p 0) = diagU (f z) (g z)
    simp [p,← diagU_mul]
  · intro z
    change diagU (f z) 1 * ((p 1)⁻¹ * diagU 1 (g z) * p 1) = diagU (f z * g z) 1
    simp [p,swap_conj,← diagU_mul]


open Products (pb pb_of times tensorRing)

def indexEquiv (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :=
  (BottInverse.inverse (X := Y) times tensorRing (pb ContinuousMap.fst)
    (pb ContinuousMap.snd) (pb_of _) (pb_of _)).choose

def indexK (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    K0 (Y × S2) →+ K0 Y :=
  (AddMonoidHom.snd _ _).comp (indexEquiv Y).toAddMonoidHom

lemma index_eval (a b : K0 Y) :
    indexK Y (pb ContinuousMap.fst a + times (Y × S2) (pb ContinuousMap.fst b)
      (pb ContinuousMap.snd beta)) = b := by
  have h := (BottInverse.inverse (X := Y) times tensorRing (pb ContinuousMap.fst)
    (pb ContinuousMap.snd) (pb_of _) (pb_of _)).choose_spec.1 a b
  rw [← h]
  exact congrArg Prod.snd ((indexEquiv Y).apply_symm_apply (a,b))

lemma index_id (V : PlaneBundle ℂ Y) : indexK Y (value (idLoop V)) = 0 := by
  rw [flat_value _ (pb_of _)]
  simpa using index_eval (ofBundle V) 0

lemma index_twist (V : PlaneBundle ℂ Y) :
    indexK Y (value (twist (idLoop V))) = ofBundle V := by
  rw [value_twist_add times _ tensorRing (pb_of _),flat_value _ (pb_of _)]
  exact index_eval _ _

lemma index_one : indexK Y (valK (1 : MatLoop Y n)) = 0 := by
  have he : valK (1 : MatLoop Y n) = value (idLoop (Tr Y n)) := by
    apply value_change (isoRefl _) (isoRefl _)
    intro x w v
    exact (one_mulVec (α := ℂ) v).symm
  rw [he,index_id]

def ind (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (n : ℕ) :
    MatLoop Y n →* Multiplicative (K0 Y) where
  toFun f := Multiplicative.ofAdd (indexK Y (valK f))
  map_one' := by rw [index_one]; rfl
  map_mul' f g := by
    have h := congrArg (indexK Y) (mul f g)
    rw [map_add,map_add,index_one,add_zero] at h
    exact congrArg Multiplicative.ofAdd h

lemma index_const (a : C(Y,U ℂ n)) :
    ind Y n (a.comp ContinuousMap.fst) = 1 := by
  let e : (Tr Y n).Iso (Tr Y n) := isoOf (fun x => linear (a x)) (by
    intro T _ x hx v
    erw [trivialGood _ _ hx,trivialGood _ _ hx]
    exact cont_vec _ (a.continuous.comp hx) v)
  have he : valK (a.comp (ContinuousMap.fst : C(Y × Circle,Y))) = value (idLoop (Tr Y n)) := by
    apply value_change (isoRefl _) e
    intro x w v
    rfl
  change Multiplicative.ofAdd (indexK Y (valK _)) = _
  rw [he,index_id]; rfl


open JointTopology.Bundles.Clutch
open private extendGauge from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_6

theorem specialTwo (b : Rim 4) (z : red ℂ b) :
    ∃ g : T ℂ b 2, clutchClass g = z ∧ ∀ x, (g.map x).val.det = 1 := by
  have := rim_sc 3 (by decide)
  have := rim_lpc 3
  obtain ⟨f,rfl⟩ := clutch_surjective stable_complex (complex_range (j := 3) b)
    (show 3/2+1 ≤ 2 by decide) z
  let d : C(Rim 4,Circle) :=
    ⟨fun x => detCircle (f.map x), (f.map.continuous.subtype_val.matrix_det).subtype_mk _⟩
  have hd : d b = 1 := by
    change detCircle (f.map b) = _
    rw [f.point]
    exact Subtype.ext Matrix.det_one
  let g : T ℂ b 2 :=
    ⟨⟨fun x => correct (f.map x) (d x),correct_cont.comp (f.map.continuous.prodMk d.continuous)⟩,
      by change correct (f.map b) (d b) = 1; rw [hd,correct_one,f.point]⟩
  refine ⟨g,?_,?_⟩
  · obtain ⟨l,⟨hl,he⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      d b 0 (Circle.exp_zero.trans hd.symm)
    apply clutch_homotopy
    refine ⟨{
      toFun := fun p => correct (f.map p.2) (Circle.exp ((1-p.1.val)*l p.2))
      continuous_toFun := correct_cont.comp ((f.map.continuous.comp continuous_snd).prodMk (by fun_prop))
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro x
      change correct (f.map x) (Circle.exp ((1-(0 : unitInterval).val)*l x)) = correct (f.map x) (d x)
      simp only [show (0 : unitInterval).val = 0 from rfl,sub_zero,one_mul]
      exact congrArg _ (congrFun he x)
    · intro x; simp [correct_one]
    · intro t x hx
      have hx' : x = b := hx
      subst x
      change correct (f.map b) (Circle.exp ((1-t.val)*l b)) = correct (f.map b) (d b)
      rw [hl,mul_zero,Circle.exp_zero,hd]
  · intro x
    change ((f.map x).val * block (1 : U ℂ 1) (star (f.map x).val.det)).det = 1
    rw [det_mul,block_det,UnitaryGroup.one_val,det_one,one_mul]
    exact (det_of_mem_unitary (f.map x).property).2

variable {b : Rim 4}

def stdPair (g : T ℂ b 2) := diagT g (inverseT g)

theorem extension (g : T ℂ b 2) :
    ∃ A : ∀ i, C(Cap 4 i,SU ℂ 4),
      ∀ x, (A false (edge false x)).val =
        (A true (edge true x)).val * (stdPair g).map x := by
  have e : clutchClass (neutral ℂ b 4) = clutchClass (stdPair g) := by
    rw [clutch_zero,stdPair,clutch_diag,clutch_inv stable_complex,add_neg_cancel]
  obtain ⟨H⟩ := clutch_injective (complex_range (j := 3) b) (by decide) stable_complex _ _ e
  obtain ⟨u,hu⟩ := extendGauge H
  let A : ∀ i, C(Cap 4 i,SU ℂ 4)
    | false => ⟨special ∘ u,special_cont.comp u.continuous⟩
    | true => ContinuousMap.const _ (origin ℂ 4)
  refine ⟨A,fun x => ?_⟩
  have h : ((stdPair g).map x).val.det = 1 := by
    change (diagU (g.map x) (g.map x)⁻¹).val.det = 1
    simp only [diagU,det_submatrix_equiv_self,det_fromBlocks_zero₂₁]
    rw [← det_mul,← UnitaryGroup.mul_val,mul_inv_cancel,UnitaryGroup.one_val,det_one]
  change (special (u (edge false x))).val = 1 * (stdPair g).map x
  rw [hu,show (neutral ℂ b 4).map x = 1 from rfl,inv_one,one_mul]
  exact congrArg Subtype.val (special_eq ⟨_,h⟩)


open private frame_map_cont from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ClassicalGroups

abbrev Base := Sphere 4
abbrev Atlas := ∀ i, C(Cap 4 i,SU ℂ 4)
def Fits (g : T ℂ b 2) (A : Atlas) := ∀ x,
    (A false (edge false x)).val = (A true (edge true x)).val * (stdPair g).map x

def chooseA (A : Atlas) (x : Base) := A (side x) ⟨x,side_mem x⟩

theorem paste (A : Atlas) {W Z : Type} [TopologicalSpace W] [TopologicalSpace Z]
    (f : SU ℂ 4 → W → Z) (hf : Continuous fun p : SU ℂ 4 × W => f p.1 p.2)
    (he : ∀ x w, f (A false (edge false x)) w = f (A true (edge true x)) w) :
    Continuous fun p : Base × W => f (chooseA A p.1) p.2 := by
  let B (i : Bool) := (Prod.fst : Base × W → Base) ⁻¹' half i
  have hc (i : Bool) : ContinuousOn (fun p : Base × W => f (chooseA A p.1) p.2) (B i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let a : B i → Cap 4 i := fun p => ⟨p.val.1,p.property⟩
    have ha : Continuous a := continuous_subtype_val.fst.subtype_mk _
    refine (hf.comp (((A i).continuous.comp ha).prodMk continuous_subtype_val.snd)).congr ?_
    rintro ⟨⟨x,w⟩,hx⟩
    change f (A i ⟨x,hx⟩) w = f (chooseA A x) w
    change x ∈ half i at hx
    have same (j) (h : x ∈ half j) (e : side x = j) :
        f (A j ⟨x,h⟩) w = f (chooseA A x) w := by subst j; rfl
    by_cases e : side x = i
    · exact same _ _ e
    cases i
    · have hz := le_antisymm (show x.val.2 ≤ 0 from hx) (show 0 ≤ x.val.2 by simpa [side] using e)
      exact (he ⟨x,hz⟩ w).trans (same true _ (by simp [side,hz]))
    · exact (e (by simp [side,show 0 ≤ x.val.2 from hx])).elim
  have hu : B false ∪ B true = Set.univ := Set.eq_univ_of_forall fun p => le_total p.1.val.2 0
  rw [← continuousOn_univ,← hu]
  exact (hc false).union_of_isClosed (hc true)
    (isClosed_le continuous_fst.subtype_val.snd continuous_const)
    (isClosed_le continuous_const continuous_fst.subtype_val.snd)

theorem coordinated {V : PlaneBundle ℂ Base} (g : T ℂ b 2)
    (f : DiskFrame V 4) (hf : RegularFrame f)
    (tf : ∀ x v, f false (edge false x) v =
      f true (edge true x) (((stdPair g).map x).val.mulVec v))
    (A : Atlas) (hA : Fits g A) :
    ∃ e : V.Iso (Tr Base 4), ∀ x : Base, ∀ v,
      e.hom.linear x (f (side x) ⟨x,side_mem x⟩ v) = (chooseA A x).val.val.mulVec v := by
  let k : DiskFrame (Tr Base 4) 4 := fun i x => linear (A i x).val
  have hk : RegularFrame k := by
    intro i
    apply (trivialGood _ _ continuous_fst.subtype_val _).mpr
    exact ((A i).continuous.comp continuous_fst).subtype_val.subtype_val.matrix_mulVec continuous_snd
  have tk (x : Rim 4) (v) : k false (edge false x) v =
      k true (edge true x) (((stdPair g).map x).val.mulVec v) := by
    change (A false _).val.val.mulVec v = (A true _).val.val.mulVec _
    rw [hA x,UnitaryGroup.mul_val,mulVec_mulVec]
  let chart (i) (x : Cap 4 i) := (f i x).symm.trans (k i x)
  let e (x : Base) := chart (side x) ⟨x,side_mem x⟩
  have seam (x : Rim 4) : chart false (edge false x) = chart true (edge true x) := by
    apply LinearEquiv.ext
    intro u
    obtain ⟨w,rfl⟩ := (f false (edge false x)).surjective u
    simp only [chart,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    change k false (edge false x) w = k true (edge true x) ((f true (edge true x)).symm (f false (edge false x) w))
    rw [tf,LinearEquiv.symm_apply_apply,tk]
  have agrees (x : Base) (i j : Bool) (hi : x ∈ half i) (hj : x ∈ half j) :
      chart i ⟨x,hi⟩ = chart j ⟨x,hj⟩ := by
    cases i <;> cases j
    · rfl
    · exact seam ⟨x,le_antisymm hi hj⟩
    · exact (seam ⟨x,le_antisymm hj hi⟩).symm
    · rfl
  have he (i : Bool) (x : Cap 4 i) (v) : e x.val (f i x v) = k i x v := by
    unfold e
    rw [agrees _ _ i _ x.property]
    simp [chart]
  let h := frame_map_cont hf hk e he
  let hi := frame_map_cont hk hf (fun x => (e x).symm)
    (fun i x v => (e x.val).symm_apply_eq.mpr (he i x v).symm)
  refine ⟨⟨⟨fun x => (e x).toLinearMap,h⟩,⟨fun x => (e x).symm.toLinearMap,hi⟩,
    fun x => (e x).left_inv,fun x => (e x).right_inv⟩,?_⟩
  exact fun x => he (side x) ⟨x,side_mem x⟩

def phase (w : Circle) : U ℂ 2 :=
  ⟨w.val • 1, by
    rw [mem_unitaryGroup_iff,star_smul,star_one,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      smul_smul,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe]
    simp⟩

def W (w : Circle) := diagU (phase w) (1 : U ℂ 2)

lemma W_cont : Continuous W :=
  diag_cont (Continuous.subtype_mk (continuous_subtype_val.smul continuous_const) _) continuous_const

lemma W_comm (a d : U ℂ 2) (w : Circle) : diagU a d * W w = W w * diagU a d := by
  unfold W
  rw [← diagU_mul,← diagU_mul,one_mul,mul_one]
  congr 1
  apply Subtype.ext
  simp [phase]

def projectLoop (g : T ℂ b 2) (A : Atlas) (hA : Fits g A) : MatLoop Base 4 :=
  ⟨fun p => (chooseA A p.1).val * W p.2 * (chooseA A p.1).val⁻¹,
    paste A (fun a w => a.val * W w * a.val⁻¹)
      (by have := W_cont; fun_prop) (by
        intro x w
        rw [hA x,mul_assoc _ ((stdPair g).map x) (W w)]
        change _ * (diagU (g.map x) (g.map x)⁻¹ * W w) * _ = _
        rw [W_comm]
        change _ * (W w * (stdPair g).map x) * _ = _
        group)⟩

local instance : CompactSpace Base := sphereCompact 4
theorem project_value (g : T ℂ b 2) (A : Atlas) (hA : Fits g A)
    (P Q : PlaneBundle ℂ Base) (hp : Glued g P) (hq : Glued (inverseT g) Q) :
    valK (projectLoop g A hA) = value (BottInverse.twist (idLoop P)) + value (idLoop Q) := by
  obtain ⟨f,hf,tf⟩ := hp
  obtain ⟨k,hk,tk⟩ := hq
  let l : DiskFrame (P.sum Q) 4 := fun i x => (splitVec ℂ 2 2).trans
    (((f i x).prodCongr (k i x)).trans (join P Q x.val))
  have hl : RegularFrame l := by
    intro i
    let v := fun p : Cap 4 i × (Fin 4 → ℂ) => splitVec ℂ 2 2 p.2
    have hv : Continuous v := (splitVec ℂ 2 2).toLinearMap.continuous_of_finiteDimensional.comp continuous_snd
    exact (joinCont P Q _ continuous_fst.subtype_val _ _).mpr
      ⟨RegularFrame.eval (f := f) hf continuous_fst hv.fst,
       RegularFrame.eval (f := k) hk continuous_fst hv.snd⟩
  have tl (x : Rim 4) v : l false (edge false x) v =
      l true (edge true x) (((stdPair g).map x).val.mulVec v) := by
    simp only [l,LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply,tf,tk]
    rw [show (stdPair g).map x = diagU (g.map x) ((inverseT g).map x) from rfl,diag_action]
    rfl
  obtain ⟨e,he⟩ := coordinated g l hl tl A hA
  rw [← value_sum]
  symm
  apply value_change e e
  intro x w v
  obtain ⟨y,rfl⟩ := (l (side x) ⟨x,side_mem x⟩).surjective v
  rw [he]
  have hw : FamilyLoopsSpec.action (sumLoop (BottInverse.twist (idLoop P)) (idLoop Q)) x w
      (l (side x) ⟨x,side_mem x⟩ y) =
      l (side x) ⟨x,side_mem x⟩ ((W w).val.mulVec y) := by
    unfold l W
    simp only [LinearEquiv.trans_apply,LinearEquiv.prodCongr_apply]
    rw [diag_action (phase w) (1 : U ℂ 2) y]
    have hs := sumLoop_apply (BottInverse.twist (idLoop P)) (idLoop Q) x w
      (f (side x) ⟨x,side_mem x⟩ (splitVec ℂ 2 2 y).1)
      (k (side x) ⟨x,side_mem x⟩ (splitVec ℂ 2 2 y).2)
    rw [twist_apply] at hs
    simp only [phase,smul_mulVec,one_mulVec,UnitaryGroup.one_val,map_smul]
    exact hs
  rw [hw,he]
  let a := (chooseA A x).val
  change (a * W w * a⁻¹).val.mulVec (a.val.mulVec y) = a.val.mulVec ((W w).val.mulVec y)
  rw [mulVec_mulVec,mulVec_mulVec,← UnitaryGroup.mul_val,← UnitaryGroup.mul_val,inv_mul_cancel_right]

def J2 : U ℂ 2 := ⟨!![0,1;-1,0],by
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ]⟩

def J : U ℂ 4 := diagU J2 J2

lemma J_entry (w : Circle) : (W w * J).val =
    !![0,w.val,0,0;-w.val,0,0,0;0,0,0,1;0,0,-1,0] := by
  unfold W J
  rw [← diagU_mul,one_mul]
  have e : (phase w * J2).val = w.val • J2.val := by simp [phase]
  simp only [diagU,e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [submatrix_apply,finSumFinEquiv,Fin.addCases,fromBlocks,J2]

lemma W_skew (w : Circle) : (W w * J).valᵀ = -(W w * J).val := by
  rw [J_entry]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma W_pf (w : Circle) : pf (W w * J).val = w.val := by
  rw [J_entry]
  simp [pf]

lemma sympl (a : U ℂ 2) (ha : a.val.det = 1) :
    a * J2 * UnitaryGroup.transpose a = J2 := by
  have h : a.val * J2.val * a.valᵀ = a.val.det • J2.val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J2,det_fin_two,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
  apply Subtype.ext
  rw [ha,one_smul] at h
  exact h

lemma J_fix (a : U ℂ 2) (ha : a.val.det = 1) :
    diagU a a⁻¹ * J * UnitaryGroup.transpose (diagU a a⁻¹) = J := by
  have ht : UnitaryGroup.transpose (diagU a a⁻¹) =
      diagU (UnitaryGroup.transpose a) (UnitaryGroup.transpose a⁻¹) := by
    apply Subtype.ext
    simp [diagU,transpose_submatrix,fromBlocks_transpose]
  have hi : (a⁻¹).val.det = 1 := by
    have h := congrArg Matrix.det a.property.1
    rw [det_mul,ha,mul_one,det_one] at h
    exact h
  unfold J
  rw [ht,← diagU_mul,← diagU_mul,sympl a ha,sympl a⁻¹ hi]

lemma transpose_product (a c : U ℂ n) :
    UnitaryGroup.transpose (a*c) = UnitaryGroup.transpose c * UnitaryGroup.transpose a :=
  Subtype.ext (transpose_mul _ _)

lemma slice {Z : Type} [TopologicalSpace Z] (f : Base → Z)
    (h : Continuous fun p : Base × Unit => f p.1) : Continuous f :=
  h.comp (continuous_id.prodMk (continuous_const (y := ())))

def form (g : T ℂ b 2) (hg : ∀ x, (g.map x).val.det = 1)
    (A : Atlas) (hA : Fits g A) : C(Base,U ℂ 4) :=
  ⟨fun x => (chooseA A x).val * J * UnitaryGroup.transpose (chooseA A x).val,by
    apply slice; exact paste A (fun a (_ : Unit) => a.val * J * UnitaryGroup.transpose a.val)
      (by apply Continuous.mul (continuous_fst.subtype_val.mul continuous_const)
          exact continuous_fst.subtype_val.subtype_val.matrix_transpose.subtype_mk _) (by
        intro x w
        rw [hA x,transpose_product,mul_assoc _ ((stdPair g).map x) J,
          ← mul_assoc _ (UnitaryGroup.transpose ((stdPair g).map x)),
          mul_assoc _ ((stdPair g).map x * J)]
        rw [show (stdPair g).map x * J * UnitaryGroup.transpose ((stdPair g).map x) = J from
          J_fix _ (hg x)])⟩

def D : MatLoop Base 4 :=
  ⟨fun p => correct 1 p.2,correct_cont.comp (continuous_const.prodMk continuous_snd)⟩

lemma D_det (x : Base) (w : Circle) : (D (x,w)).val.det = star w.val := by
  simp [D,correct,block_det]

def testLoop (g : T ℂ b 2) (hg : ∀ x, (g.map x).val.det = 1)
    (A : Atlas) (hA : Fits g A) : MatLoop Base 4 :=
  D * (projectLoop g A hA * (form g hg A hA).comp ContinuousMap.fst) * D

lemma D_symm (x : Base) (w : Circle) : UnitaryGroup.transpose (D (x,w)) = D (x,w) := by
  apply Subtype.ext
  change (D (x,w)).valᵀ = _
  simp [D,correct,ClassicalGroups.block,transpose_submatrix,fromBlocks_transpose]
  congr 2 <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

open SixPlaneSpec
lemma test_properties (g : T ℂ b 2) (hg : ∀ x, (g.map x).val.det = 1)
    (A : Atlas) (hA : Fits g A) (x : Base) (w : Circle) :
    Fixed (testLoop g hg A hA (x,w)).val ∧ pf (testLoop g hg A hA (x,w)).val = 1 := by
  let a := (chooseA A x).val
  let t := testLoop g hg A hA (x,w)
  have ht : t.val = act (D (x,w) * a).val (W w * J).val := by
    have e : t = D (x,w) * (a * W w * a⁻¹ * (a * J * UnitaryGroup.transpose a)) * D (x,w) := rfl
    have e' : t = (D (x,w) * a) * (W w * J) * UnitaryGroup.transpose (D (x,w) * a) := by
      rw [transpose_product,D_symm,e]; group
    exact congrArg Subtype.val e'
  have hs : t.valᵀ = -t.val := by rw [ht]; exact act_skew _ _ (W_skew w)
  have hp : pf t.val = 1 := by
    rw [ht,pf_act _ _ (W_skew w),W_pf,UnitaryGroup.mul_val,det_mul,D_det,
      show a.val.det = 1 from (chooseA A x).property,mul_one]
    simp [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  refine ⟨fixed_of_pf hs ?_,hp⟩
  have h := trace_square _ hs
  rw [t.property.1,trace_one] at h
  norm_num at h
  rw [hp]
  linear_combination h / 4

open JointTopology.EulerOb (S)

def cliff : C(S 6,U ℂ 4) :=
  ⟨fun v => ⟨X v.val,mem_unitaryGroup_iff.mpr (by
    rw [X_mul,mem_sphere_zero_iff_norm.mp v.property]; simp)⟩,
    (X.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _⟩

lemma cliff_range (a : U ℂ 4) (ha : Fixed a.val) (hp : pf a.val = 1) :
    ∃ v, cliff v = a := by
  obtain ⟨u,hu⟩ := (basis_frame.1 _).mp ha
  let v : E := WithLp.toLp 2 ((Real.sqrt 2)⁻¹ • u)
  have eq : X v = a.val := by
    change Real.sqrt 2 • basis ((Real.sqrt 2)⁻¹ • u) = _
    rw [map_smul,smul_inv_smul₀ (by positivity),hu]
  have hn : ‖v‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    rw [← X_pf,eq,hp,Complex.ofReal_one]
  exact ⟨⟨v,mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg v])⟩,Subtype.ext eq⟩

lemma cliff_lift (m : MatLoop Base 4) (h : ∀ p, Fixed (m p).val ∧ pf (m p).val = 1) :
    ∃ f : C(Base × Circle,S 6), cliff.comp f = m := by
  have hi : Function.Injective cliff := fun _ _ e => Subtype.ext (X_inj (congrArg Subtype.val e))
  have emb := (cliff.continuous.isClosedEmbedding hi).isEmbedding
  choose f hf using fun p => cliff_range (m p) (h p).1 (h p).2
  exact ⟨⟨f,emb.continuous_iff.mpr (by rw [show cliff ∘ f = m from funext hf]; exact m.continuous)⟩,
    ContinuousMap.ext hf⟩


lemma test_index (g : T ℂ b 2) (hg : ∀ x, (g.map x).val.det = 1)
    (A : Atlas) (hA : Fits g A) :
    (ind Base 4 (testLoop g hg A hA)).toAdd =
    (ind Base 4 D).toAdd + ofBundle (gluedPlane g) + (ind Base 4 D).toAdd := by
  unfold testLoop
  rw [map_mul (ind Base 4),map_mul (ind Base 4),map_mul (ind Base 4),index_const,mul_one]
  have h : (ind Base 4 (projectLoop g A hA)).toAdd = ofBundle (gluedPlane g) := by
    change indexK Base (valK _) = _
    rw [project_value g A hA _ _ (gluedPlane_glued g) (gluedPlane_glued (inverseT g)),
      map_add,index_twist,index_id,add_zero]
  exact congrArg (fun v => (ind Base 4 D).toAdd + v + (ind Base 4 D).toAdd) h

def retract (b : Rim 4) : K0 Base →+ red ℂ b :=
  AddMonoidHom.mk' (fun u => ⟨u - rankAt ℂ b.val u • ofBundle (Tr Base 1), by
    change rankAt ℂ b.val (u - _) • ofBundle (Tr Unit 1) = 0
    have h : rankAt ℂ b.val (ofBundle (Tr Base 1)) = 1 := by
      change (↑(1 : ℕ) : ℤ) - ↑(0 : ℕ) = 1
      simp
    rw [map_sub,map_zsmul,h,zsmul_eq_mul,mul_one,Int.cast_id,sub_self,zero_smul]⟩)
    (by intro x y; apply Subtype.ext; simp only [AddSubgroup.coe_add,map_add,add_smul]; abel)

lemma retract_id (z : red ℂ b) : retract b z.val = z := by
  apply Subtype.ext
  have hz : rankAt ℂ b.val z.val • ofBundle (Tr Unit 1) = 0 := z.property
  have he := congrArg (rankAt ℂ ()) hz
  have h : rankAt ℂ () (ofBundle (Tr Unit 1)) = 1 := by
    change (↑(1 : ℕ) : ℤ) - ↑(0 : ℕ) = 1
    simp
  rw [map_zsmul,map_zero,h,zsmul_eq_mul,mul_one,Int.cast_id] at he
  change (show K0 Base from z.val) - rankAt ℂ b.val z.val • ofBundle (Tr Base 1) = _
  rw [he,zero_smul,sub_zero]

lemma sphere_test (b : Rim 4) (z : red ℂ b) :
    ∃ t : C(Base × Circle,S 6),
      (ind Base 4 (cliff.comp t)).toAdd =
       (ind Base 4 D).toAdd + ((show K0 Base from z.val) + ofBundle (Tr Base 2)) + (ind Base 4 D).toAdd := by
  obtain ⟨g,h,hg⟩ := specialTwo b z
  obtain ⟨A,hA⟩ := extension g
  obtain ⟨t,ht⟩ := cliff_lift (testLoop g hg A hA)
    (fun p => test_properties g hg A hA p.1 p.2)
  refine ⟨t,?_⟩
  rw [ht,test_index,← h,clutch_value (gluedPlane_glued g),sub_add_cancel]

def sample (f : C(S 6,U ℂ 4)) (t : C(Base × Circle,S 6)) : K0 Base :=
  (ind Base 4 (f.comp t)).toAdd

lemma sample_mul (f g : C(S 6,U ℂ 4)) (t) :
    sample (f*g) t = sample f t + sample g t :=
  congrArg Multiplicative.toAdd (map_mul (ind Base 4) (f.comp t) (g.comp t))

lemma sample_hom {f g : C(S 6,U ℂ 4)} (h : f.Homotopic g) (t) :
    sample f t = sample g t := by
  change indexK Base (valK _) = indexK Base (valK _)
  exact congrArg _ (hom (h.comp (ContinuousMap.Homotopic.refl t)))

abbrev Maps5 := C(S 6,U ℂ 4)
structure Detector where
  χ : Maps5 → ℤ
  add : ∀ f g, χ (f*g) = χ f + χ g
  path : ∀ {f g}, f.Homotopic g → χ f = χ g
  detects : χ cliff = 1

open private rimHomeo from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_6
theorem detector : Nonempty Detector := by
  let b : Rim 4 := rimHomeo 4 ⟨EuclideanSpace.single 0 1,by simp⟩
  let e : red ℂ b ≃+ ℤ := (sphereK 4 b).trans (PeriodicTheory.evenIso 2).symm
  obtain ⟨t,ht⟩ := sphere_test b (e.symm 1)
  obtain ⟨s,hs⟩ := sphere_test b 0
  refine ⟨⟨fun f => e (retract b (sample f t - sample f s)),?_,?_,?_⟩⟩
  · intro f g
    simp only [sample_mul,map_sub,map_add]
    abel
  · intro f g h
    rw [sample_hom h,sample_hom h]
  · unfold sample
    rw [ht,hs,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,AddSubgroup.coe_zero,
      zero_add,add_sub_cancel_right,retract_id,AddEquiv.apply_symm_apply]
end LoopIndex

open LoopIndex SixPlaneSpec P202Specs.Topology P202.Topology JointTopology.EulerOb
open JointTopology.Bundles.Clutch
open private rimHomeo from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_6
open private column from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ClassicalGroups

namespace Finish
variable (d : Detector)

lemma const_zero (a : U ℂ 4) : d.χ (ContinuousMap.const _ a) = 0 := by
  let p := (unitary_joined 4 a).somePath
  have e : d.χ 1 = d.χ (ContinuousMap.const _ a) := by
    apply d.path
    exact ⟨{ toFun := fun t => p t.1
             continuous_toFun := p.continuous.comp continuous_fst
             map_zero_left := fun _ => p.source
             map_one_left := fun _ => p.target }⟩
  have h := d.add 1 1
  rw [one_mul] at h
  omega

def tr : C(U ℂ 4,U ℂ 4) :=
  ⟨UnitaryGroup.transpose,continuous_subtype_val.matrix_transpose.subtype_mk _⟩

def dual : Detector where
  χ f := d.χ (tr.comp f)
  add f g := by
    rw [show tr.comp (f*g) = tr.comp g * tr.comp f from
      ContinuousMap.ext (fun x => transpose_product _ _),d.add,add_comm]
  path h := d.path ((ContinuousMap.Homotopic.refl tr).comp h)
  detects := by
    have h : tr.comp cliff = ContinuousMap.const _ (-1 : U ℂ 4) * cliff := by
      apply ContinuousMap.ext
      intro v
      apply Subtype.ext
      change (X v.val)ᵀ = -(1 : Four) * X v.val
      rw [neg_mul,one_mul,(X_fixed v.val).1]
    rw [h,d.add,const_zero,zero_add,d.detects]

variable {b : Rim 6}
def a (g : T ℝ b 6) : Maps5 :=
  (lifted (j := 5) (by decide) g).map.comp (asContinuous (rimHomeo 6))

lemma coeff (L : T ℝ b 6 → ℤ) (hL : Cyclic b L) :
    ∃ k : ℤ, ∀ g, d.χ (a g) = k * L g := by
  choose t ht using hL.1
  have he (g h : T ℝ b 6) (e : L g = L h) : d.χ (a g) = d.χ (a h) := by
    obtain ⟨H⟩ := (lift_homotopy (j := 5) (by decide) g h).mpr ((hL.2.2 _ _).mp e)
    apply d.path
    exact (show (lifted (j := 5) (by decide) g).map.Homotopic
      (lifted (j := 5) (by decide) h).map from ⟨H.toHomotopy⟩).comp
      (ContinuousMap.Homotopic.refl _)
  let D : ℤ →+ ℤ := AddMonoidHom.mk' (fun n => d.χ (a (t n))) (by
    intro m n
    rw [he _ (ClassicalGroups.product (t m) (t n)) (by rw [hL.2.1,ht,ht,ht])]
    unfold a
    rw [lift_product,← d.add]
    rfl)
  refine ⟨D 1,fun g => ?_⟩
  have e := map_zsmul D (L g) (1 : ℤ)
  simp only [zsmul_eq_mul,Int.cast_id,mul_one] at e
  rw [mul_comm,← e]
  exact he _ _ (ht _).symm

lemma flip {L : T ℝ b 6 → ℤ} (h : Cyclic b L) : Cyclic b (fun g => -L g) := by
  refine ⟨fun n => ?_,fun g k => by dsimp only; rw [h.2.1]; omega,fun g k => by dsimp only; rw [neg_inj,h.2.2]⟩
  obtain ⟨g,hg⟩ := h.1 (-n)
  exact ⟨g,by dsimp only; rw [hg,neg_neg]⟩

lemma coordinates (b : Rim 6) :
    Cyclic b (fun g => d.χ (a g)) ∧ ∀ g : T ℝ b 6, (dual d).χ (a g) = d.χ (a g) := by
  let c := cliff.comp (asContinuous (rimHomeo 6).symm)
  let f : T ℂ b 4 := ⟨c * ContinuousMap.const _ (c b)⁻¹,mul_inv_cancel _⟩
  obtain ⟨g,⟨H⟩⟩ := represent (j := 5) (by decide) f
  have one (u : Detector) : u.χ (a g) = 1 := by
    have e : f.map.comp (asContinuous (rimHomeo 6)) =
        cliff * ContinuousMap.const _ (c b)⁻¹ := by
      apply ContinuousMap.ext
      intro v
      exact congrArg (fun x => cliff x * (c b)⁻¹) ((rimHomeo 6).symm_apply_apply v)
    have h := u.path ((show (lifted (j := 5) (by decide) g).map.Homotopic f.map
      from ⟨H.toHomotopy⟩).comp (ContinuousMap.Homotopic.refl (asContinuous (rimHomeo 6))))
    unfold a
    rw [h,e,u.add,const_zero,add_zero,u.detects]
  obtain ⟨L,hL⟩ : ∃ L, Cyclic b L := ⟨_,cyclic (m := 2) (by decide) (by decide) b⟩
  obtain ⟨k,hk⟩ := coeff d L hL
  obtain ⟨j,hj⟩ := coeff (dual d) L hL
  have e := (hk g).symm.trans (one d)
  have e' := (hj g).symm.trans (one (dual d))
  have eq : j = k := mul_right_cancel₀ (right_ne_zero_of_mul (e.trans_ne one_ne_zero))
    (e'.trans e.symm)
  refine ⟨?_,fun x => by rw [hj,hk,eq]⟩
  rw [funext hk]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one e with h|h
  · simpa only [h,one_mul] using hL
  · simpa only [h,neg_one_mul] using flip hL

open JointTopology.Homotopy
lemma descend {p : S 6} (q : CubeMap 5 p) (hq : C2_6.Spec.presentation (n := 3) q) :
    ∃ u : Additive (HigherPi 5 (U ℂ 4) 1) →+ ℤ,
      ∀ f : PointedMap (S 6) (U ℂ 4) p 1,
        u (Additive.ofMul (cubeClass (cubeMap f q))) = d.χ f.map := by
  obtain ⟨F,hF,_,hs,he⟩ := HCubeSphere.descent 4 p q.val hq.1 hq.2.1 hq.2.2 (U ℂ 4) 1
  have hf (f) : F f = cubeMap f q := Subtype.ext (hF f)
  rw [funext hf] at hs he
  choose t ht using hs
  let u (x : HigherPi 5 (U ℂ 4) 1) := d.χ (t x).map
  have hu (f : PointedMap (S 6) (U ℂ 4) p 1) :
      u (cubeClass (cubeMap f q)) = d.χ f.map := by
    obtain ⟨H⟩ := (he _ f).1.mp (ht _)
    exact d.path ⟨H.toHomotopy⟩
  refine ⟨AddMonoidHom.mk' (fun x => u x.toMul) ?_,hu⟩
  intro x y
  let z : PointedMap (S 6) (U ℂ 4) p 1 :=
    ⟨(t x.toMul).map * (t y.toMul).map,by simp [(t _).point]⟩
  have e := cube_product (cubeMap (t x.toMul) q) (cubeMap (t y.toMul) q)
    (cubeMap z q) (fun _ => rfl)
  dsimp only at ht
  rw [ht,ht] at e
  change u (x.toMul * y.toMul) = _
  rw [← e,hu]
  exact d.add _ _

open Submodule
lemma test_point (p y : S 6) :
    ∃ f : PointedMap (S 6) (S 6) p y,
      d.χ (cliff.comp f.map) = 1 ∨ d.χ (cliff.comp f.map) = -1 := by
  by_cases h : p = y
  · subst y
    exact ⟨⟨ContinuousMap.id _,rfl⟩,Or.inl d.detects⟩
  let v : E := p.val - y.val
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun e => h (Subtype.ext e))
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let R := (ℝ ∙ u)ᗮ.reflection
  have hr : R p.val = y.val := by
    have e : R = (ℝ ∙ v)ᗮ.reflection :=
      congrArg (fun W : Submodule ℝ E => Wᗮ.reflection)
        (span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by positivity : ‖v‖⁻¹ ≠ 0)) v)
    rw [e]
    exact reflection_sub ((mem_sphere_zero_iff_norm.mp p.property).trans
      (mem_sphere_zero_iff_norm.mp y.property).symm)
  let f : PointedMap (S 6) (S 6) p y :=
    ⟨⟨fun x => ⟨R x.val,mem_sphere_zero_iff_norm.mpr ((R.norm_map _).trans
      (mem_sphere_zero_iff_norm.mp x.property))⟩,
      (R.continuous.comp continuous_subtype_val).subtype_mk _⟩,Subtype.ext hr⟩
  refine ⟨f,Or.inr ?_⟩
  let w := cliff ⟨u,mem_sphere_zero_iff_norm.mpr hu⟩
  have e : cliff.comp f.map = ContinuousMap.const _ (-w) * cliff⁻¹ * ContinuousMap.const _ w := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change X (R x.val) = -X u * star (X x.val) * X u
    rw [neg_mul,neg_mul]
    exact X_reflect _ _ hu
  have hi := d.add cliff cliff⁻¹
  rw [mul_inv_cancel,d.detects,show (1 : Maps5) = ContinuousMap.const _ 1 from rfl,const_zero] at hi
  rw [e,d.add,d.add,const_zero,const_zero]
  omega

lemma degrees (p y : S 6) :
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ f : PointedMap (S 6) (S 6) p y,
      Degree f.map (k * d.χ (cliff.comp f.map)) := by
  obtain ⟨⟨q,hq⟩,hd⟩ := JointTopology.EulerOb.higher 3 p
  obtain ⟨D,hD⟩ := hd q hq y
  obtain ⟨u,hu⟩ := descend d q hq
  let w : PointedMap (S 6) (U ℂ 4) y 1 :=
    ⟨cliff * ContinuousMap.const _ (cliff y)⁻¹,mul_inv_cancel _⟩
  let l : ℤ →+ ℤ := (u.comp (higherInduced 4 w).toAdditive).comp D.symm.toAddMonoidHom
  let n (f : PointedMap (S 6) (S 6) p y) := D (Additive.ofMul (cubeClass (cubeMap f q)))
  have eq (f : PointedMap (S 6) (S 6) p y) : l 1 * n f = d.χ (cliff.comp f.map) := by
    have e := map_zsmul l (n f) (1 : ℤ)
    simp only [zsmul_eq_mul,Int.cast_id,mul_one] at e
    rw [mul_comm,← e]
    change u (Additive.ofMul (higherInduced 4 w (D.symm (D _)).toMul)) = _
    rw [AddEquiv.symm_apply_apply]
    change u (Additive.ofMul (cubeClass (cubeMap (w.comp f) q))) = _
    rw [hu]
    change d.χ (cliff.comp f.map * ContinuousMap.const _ (cliff y)⁻¹) = _
    rw [d.add,const_zero,add_zero]
  obtain ⟨g,hg⟩ := test_point d p y
  rw [← eq] at hg
  have hs : l 1 = 1 ∨ l 1 = -1 := by
    rcases hg with h|h
    · exact Int.eq_one_or_neg_one_of_mul_eq_one h
    · exact Int.eq_one_or_neg_one_of_mul_eq_one (show l 1 * (-n g) = 1 by rw [mul_neg,h,neg_neg])
  refine ⟨l 1,hs,fun f => ?_⟩
  rw [← eq,← mul_assoc,show l 1 * l 1 = 1 by rcases hs with h|h <;> simp [h],one_mul]
  exact hD f

lemma column_factor (g : T ℝ b 6) :
    cliff.comp ((column ℝ 5).comp (g.map.comp (asContinuous (rimHomeo 6)))) =
      a g * ContinuousMap.const _ (cliff (column ℝ 5 1)) * tr.comp (a g) := by
  apply ContinuousMap.ext
  intro v
  apply Subtype.ext
  let x := rimHomeo 6 v
  have h := orth_X (lift (j := 5) (by decide) g x) (column ℝ 5 1).val
  have e : (column ℝ 5 1).val.ofLp = Pi.single (Fin.last 5) (1 : ℝ) := by
    funext i
    change (1 : Matrix (Fin 6) (Fin 6) ℝ) i (Fin.last 5) = _
    simp [Matrix.one_apply,Pi.single_apply]
  rw [lift_eq,e,mulVec_single_one] at h
  exact h

lemma result (b : Rim 6) : ∃ L, Cyclic b L ∧ ∀ g, Euler g (2 * L g) := by
  obtain ⟨d⟩ := detector
  obtain ⟨hc,he⟩ := coordinates d b
  let p : S 6 := (rimHomeo 6).symm b
  let c := column ℝ 5
  let P : PointedMap (U ℝ 6) (S 6) 1 (c 1) := ⟨c,rfl⟩
  let R : PointedMap (S 6) (Rim 6) p b :=
    ⟨asContinuous (rimHomeo 6),(rimHomeo 6).apply_symm_apply b⟩
  obtain ⟨k,hk,hd⟩ := degrees d p (c 1)
  refine ⟨fun g => k * d.χ (a g),?_,fun g => ?_⟩
  · rcases hk with h|h
    · simpa only [h,one_mul] using hc
    · simpa only [h,neg_one_mul] using flip hc
  · apply degree_move
    have h := hd (P.comp (g.comp R))
    have eq : (P.comp (g.comp R)).map = (asContinuous (rimHomeo 6).symm).comp
        ((lastMap g).comp (asContinuous (rimHomeo 6))) := by
      apply ContinuousMap.ext
      intro x
      exact ((rimHomeo 6).symm_apply_apply (c (g.map (rimHomeo 6 x)))).symm
    have hχ : d.χ (cliff.comp (P.comp (g.comp R)).map) = 2 * d.χ (a g) := by
      change d.χ (cliff.comp ((column ℝ 5).comp (g.map.comp (asContinuous (rimHomeo 6))))) = _
      rw [column_factor,d.add,d.add,const_zero,add_zero,two_mul]
      exact congrArg (d.χ (a g) + ·) (he g)
    rw [hχ,eq,mul_left_comm] at h
    exact h

end Finish

theorem euler : SixPlaneSpec.eulerType := Finish.result
end IndexGeometry.TOP05.SixPlane
