import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureLocalOperator
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SignatureWordModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CompatibleDirac

noncomputable section
namespace IndexGeometry.GEO12.SignatureLocalOperator
open Geometry Spin SignatureWordModel SupertraceDensity Filter Topology
open scoped _root_.Manifold ContDiff Kronecker Matrix.Norms.Elementwise Matrix
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ} {M : Manifold} {g : RiemannianMetric M} {o : Orientation M}
  {E : SmoothBundle M ℂ} {C : CliffordModule g E} {G : Grading C} {T : Coordinates E}
  {x : M}
local notation "r" => SignatureRadial.rank
local notation "num" => Fintype.equivFin

/-- Use the same numbering of the dual spin basis as in SignatureRadial.dual. -/
def columns (n : ℕ) : Mat n ≃ₗ[ℂ] Fiber n (r n) where
  toFun u i := u i.1 ((num (Word n)).symm i.2)
  invFun v := Matrix.of fun i j => v (i,num (Word n) j)
  left_inv u := by ext i j; simp
  right_inv v := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma columns_left (A u : Mat n) :
    (A ⊗ₖ (1 : Getzler.Coef (r n))).mulVec (columns n u) = columns n (A*u) := by
  funext ⟨i,j⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
    columns, Matrix.mul_apply]

lemma columns_right (A u : Mat n) :
    ((1 : Mat n) ⊗ₖ Matrix.reindex (num (Word n)) (num (Word n)) (-A.transpose)).mulVec
      (columns n u) = -columns n (u*A) := by
  funext ⟨i,j⟩
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
    columns, Matrix.mul_apply, ← Finset.sum_neg_distrib, mul_comm]
  rw [Finset.sum_comm]
  simp only [Finset.sum_neg_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  congr 1
  exact Fintype.sum_equiv (num (Word n)).symm _ _ (by intros; exact mul_comm _ _)

lemma columns_pair (u v : Mat n) :
    (∑ i, columns n u i * star (columns n v i)) = matrixPair u v := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ =>
    Fintype.sum_equiv (num (Word n)).symm _ _ (by intros; rfl)

/-- In the matrix picture the two tensor factors act by left multiplication
and negative right multiplication. -/
lemma conn_apply (Q : Getzler.Ball n (r n)) (i : Fin n) (z : X n)
    (hw : Q.W i z = SignatureRadial.dual (Q.LC i z)) (hl : Q.L = 0) (u : Mat n) :
    (Q.conn i z).mulVec (columns n u) =
      columns n (LocalSpinForms.lift (complexify (Q.LC i z)) * u -
        u * LocalSpinForms.lift (complexify (Q.LC i z))) := by
  rw [Getzler.Ball.conn, hw, hl]
  simp only [Pi.zero_apply, zero_div, zero_smul, add_zero, Matrix.add_mulVec,
    SignatureRadial.dual, columns_right, Matrix.sum_mulVec, Matrix.smul_mulVec,
    columns_left, map_sub]
  rw [add_comm, ← sub_eq_add_neg]
  congr 1
  simp only [LocalSpinForms.lift, complexify, Matrix.of_apply, smul_mul_assoc,
    Finset.sum_mul, map_smul, map_sum, Finset.smul_sum, smul_smul]
  simp [div_eq_mul_inv,mul_comm]

def axes (d : n = M.dim) (b : Frame M x) : X n ≃ₗ[ℝ] Tangent M x :=
  (b.reindex (finCongr d).symm).equivFun.symm

lemma axes_e (d : n = M.dim) (b : Frame M x) (i : Fin n) :
    axes d b (e i) = b (Fin.cast d i) := by
  simp [axes,e,Module.Basis.equivFun_symm_apply,Pi.single_apply]

def pull (T : Coordinates E) (d : n = M.dim) (b : Frame M x) :
    E.fiber x ≃ₗ[ℂ] Total n :=
  (T x).trans (LinearEquiv.piCongrRight fun q =>
    AlternatingMap.domLCongr (ι := Fin q) (R := ℝ) (N := ℂ) ℂ (axes d b).symm)

lemma pull_eval (d : n = M.dim) (b : Frame M x) (v : E.fiber x) (q : ℕ)
    (t : Fin q → X n) : pull T d b v q t = T x v q (fun i => axes d b (t i)) := rfl

lemma pull_tuple (d : n = M.dim) (b : Frame M x) (v : E.fiber x) (q : ℕ)
    (t : Fin q → Fin n) :
    pull T d b v q (e ∘ t) = T x v q (fun i => b (Fin.cast d (t i))) := by
  simp only [pull_eval,Function.comp_apply,axes_e]

lemma pull_action (H : Identities o k G T) (d : n = M.dim) (b : Frame M x)
    (hb : orthonormal g x b) (v : E.fiber x) (i : Fin n) :
    SignatureWordModel.Action i (pull T d b v) (pull T d b (C.c x (b (Fin.cast d i)) v)) := by
  subst n
  have he (z : X M.dim) : g.g x (b i) (axes rfl b z) = z i := by
    simp [axes,Module.Basis.equivFun_symm_apply,map_sum,Support.HodgeSquare.on_iff.mp hb]
  have hc (q : ℕ) (t : Fin q → X M.dim) :
      (fun j => axes rfl b (Fin.cons (α := fun _ => X M.dim) (e i) t j)) =
        Fin.cons (b i) (fun j => axes rfl b (t j)) := by
    funext j
    cases j using Fin.cases <;> simp [axes_e]
  obtain ⟨h0,hp⟩ := H.action x (b i) v
  constructor
  · apply AlternatingMap.ext
    intro t
    simp only [pull_eval,Fin.cast_refl,id_eq,h0,neg_apply,
      AlternatingMap.curryLeft_apply_apply,Matrix.vecCons,hc]
  · intro q t
    simp only [pull_eval,Fin.cast_refl,id_eq,hp,he,hc,Function.comp_apply]
    rfl

lemma pull_grade (H : Identities o k G T) (d : n = M.dim) (b : Frame M x)
    (hb : orthonormal g x b) (hs : o.sign x b = 1) (v : E.fiber x) :
    Chirality k (pull T d b v) (pull T d b (G.gamma x v)) := by
  subst n
  intro p q h σ
  obtain ⟨z,hz,hg⟩ := H.grade x v p q h
  have eq := hz _ (Support.HodgeSquare.reindexON hb σ)
  rw [← Support.HodgeSquare.vol o hb (Support.HodgeSquare.reindexON hb σ),hs,
    show ⇑(b.reindex σ.symm) = ⇑b ∘ σ by funext j; simp,
    b.det.map_perm,Module.Basis.det_self] at eq
  simp only [pull_eval,axes_e,Fin.cast_refl,id_eq,hg,smul_apply,
    Function.comp_apply] at eq ⊢
  change _ • z _ = _
  rw [eq]
  simp [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, Complex.real_smul,mul_assoc]

/-- Expand the first form in the second frame and the second form in the first.
The two change-of-basis coefficients agree by symmetry of the real metric. -/
lemma pair_change {q : ℕ} (u v : FormAt x ℂ q) (a b : Frame M x)
    (ha : orthonormal g x a) (hb : orthonormal g x b) :
    (∑ t : Fin q → Fin M.dim, u (a ∘ t) * star (v (a ∘ t))) =
    ∑ t : Fin q → Fin M.dim, u (b ∘ t) * star (v (b ∘ t)) := by
  open Support.HodgeSquare in
    simp_rw [expand u b (a ∘ _),Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Support.HodgeSquare.expand v a (b ∘ s),star_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Support.HodgeSquare.coord ha,Support.HodgeSquare.coord hb,Function.comp_apply,
    g.symm x (b _),Complex.real_smul,star_mul',Complex.star_def,Complex.conj_ofReal]
  ring

lemma pull_pair (H : Identities o k G T) (d : n = M.dim) (b : Frame M x)
    (hb : orthonormal g x b) (v w : E.fiber x) :
    C.h.h x v w = SignatureWordModel.pairing (pull T d b v) (pull T d b w) := by
  subst n
  obtain ⟨a,ha,h⟩ := H.metric
  rw [h]
  unfold SignatureWordModel.pairing
  simp only [pull_tuple,Fin.cast_refl,id_eq]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (pair_change _ _ _ _ (ha x) hb)

/-- Fixed linear synthesis of the moving scalar coefficients. -/
def synthesis (n : ℕ) : (Finset (Fin n) → ℂ) →L[ℝ] Fiber n (r n) :=
  LinearMap.toContinuousLinearMap (LinearMap.restrictScalars ℝ
    (show (Finset (Fin n) → ℂ) →ₗ[ℂ] Fiber n (r n) from {
      toFun := fun a => columns n (scale n • ∑ J, a J • LocalSpinForms.word J)
      map_add' := by intros; simp [add_smul,Finset.sum_add_distrib,smul_add]
      map_smul' := by
        intro c a
        simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul, ← smul_smul,
          ← Finset.smul_sum]
        rw [smul_comm, map_smul] }))

variable {L : Total n ≃ₗ[ℂ] Mat n}

lemma synthesis_eq (hL : IsModel k L) (v : Total n) :
    synthesis n (coeff v) = columns n (L v) := by rw [hL.formula]; rfl

lemma deriv_synthesis (hL : IsModel k L) (f : X n → Total n) (z : X n)
    (hs : ∀ J, ContDiffAt ℝ ∞ (fun y => coeff (f y) J) z)
    (i : Fin n) (w : Total n)
    (hd : ∀ J, Getzler.pd i (fun y => coeff (f y) J) z = coeff w J) :
    Getzler.pd i (fun y => columns n (L (f y))) z = columns n (L w) := by
  let a := fun J y => coeff (f y) J
  have ha := (hasFDerivAt_pi (φ := a)).mpr (fun J => ((hs J).differentiableAt (by simp)).hasFDerivAt)
  have h := (synthesis n).hasFDerivAt.comp z ha
  simp_rw [← synthesis_eq hL]
  unfold Getzler.pd
  erw [h.fderiv]
  exact congrArg (synthesis n) (funext hd)

lemma axes_lc (d : n = M.dim) (b : ∀ y : M, Frame M y) (hb : orthonormal g x (b x))
    (w : Tangent M x) (A : Rotation n)
    (h : ∀ a j, A a j = g.g x
      (leviCivita g (fun y => b y (Fin.cast d j)) x w) (b x (Fin.cast d a)))
    (j : Fin n) :
    axes d (b x) (A.mulVec (e j)) = leviCivita g (fun y => b y (Fin.cast d j)) x w := by
  subst n
  apply (axes rfl (b x)).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  funext a
  simp [axes,e,Module.Basis.equivFun_apply,
    Support.HodgeSquare.coord hb,h,g.symm x (b x a)]

/-- Differentiating a coefficient also differentiates its moving arguments.
The infinitesimal action is the negative sum of those slot terms. -/
lemma slot_deriv (H : Identities o k G T) (d : n = M.dim)
    (b : ∀ y : M, Frame M y) {U : Set M} (ho : IsOpen U) (hx : x ∈ U)
    (hf : FrameOn M U b) (hb : orthonormal g x (b x)) (s : Sec E) (hs : E.SectionOn U s)
    (w : Tangent M x) (A : Rotation n)
    (h : ∀ a j, A a j = g.g x
      (leviCivita g (fun y => b y (Fin.cast d j)) x w) (b x (Fin.cast d a)))
    (v : Total n) (hv : Infinitesimal A (pull T d (b x) (s x)) v)
    (q : ℕ) (t : Fin q → Fin n) :
    mvfderiv M.model (fun y => pull T d (b y) (s y) q (e ∘ t)) x w =
      (pull T d (b x) (covD C.D s x w) - v) q (e ∘ t) := by
  let Y : Fin q → TangentField M := fun i y => b y (Fin.cast d (t i))
  have he := H.connection U ho s hs x hx w q Y (fun i => hf _)
  have hu (j : Fin q) :
      pull T d (b x) (s x) q (Function.update (e ∘ t) j (A.mulVec ((e ∘ t) j))) =
        T x (s x) q (Function.update (fun i => Y i x) j (leviCivita g (Y j) x w)) := by
    rw [pull_eval]
    change T x _ q (axes d (b x) ∘ _) = _
    rw [Function.comp_update]
    simp only [Function.comp_def,axes_e,axes_lc d b hb w A h,Y]
  unfold Infinitesimal at hv
  simp only [Pi.sub_apply,sub_apply,hv,hu,pull_tuple]
  rw [he]
  rw [sub_neg_eq_add, sub_add_cancel]

lemma scalar_smooth (H : Identities o k G T) (d : n = M.dim)
    (b : ∀ y : M, Frame M y) {U : Set M} (ho : IsOpen U)
    (hf : FrameOn M U b) (s : Sec E) (hs : E.SectionOn U s)
    (J : Finset (Fin n)) :
    ScalarOn M U (fun y => coeff (pull T d (b y) (s y)) J) := by
  simp only [coeff,pull_tuple]
  exact H.smooth U ho s hs _ (fun i y => b y (Fin.cast d (J.orderEmbOfFin rfl i))) (fun i => hf _)

lemma inverse_frame (d : n = M.dim) (b : Frame M x)
    (P : Fin n → Tangent M x) (θ B : Rotation n) (hd : θ * B = 1)
    (hp : ∀ i, P i = ∑ a, θ a i • b (Fin.cast d a)) (a : Fin n) :
    b (Fin.cast d a) = ∑ i, B i a • P i := by
  simp_rw [hp,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hh (j) : (∑ i, B i a * θ j i) = if j = a then 1 else 0 := by
    simpa only [Matrix.mul_apply,Matrix.one_apply,mul_comm] using congrFun (congrFun hd j) a
  simp [hh]

lemma cov_sum (s : Sec E) (P : Fin n → Tangent M x) (c : Fin n → ℝ) :
    covD C.D s x (∑ i, c i • P i) = ∑ i, (c i : ℂ) • covD C.D s x (P i) := by
  unfold covD
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rfl

def spinFrame (T : Coordinates E) (d : n = M.dim) (b : ∀ y : M, Frame M y)
    (L : Total n ≃ₗ[ℂ] Mat n) (y : M) : E.fiber y ≃ₗ[ℂ] Fiber n (r n) :=
  ((pull T d (b y)).trans L).trans (columns n)

lemma frame_smooth (H : Identities o k G T) (hL : IsModel k L) (d : n = M.dim)
    (b : ∀ y : M, Frame M y) {U : Set M} (ho : IsOpen U)
    (hf : FrameOn M U b) (s : Sec E) (hs : E.SectionOn U s)
    (φ : X n → M) (z : X n) (hx : φ z ∈ U)
    (hφ : ContMDiffAt 𝓘(ℝ, X n) M.model ∞ φ z) :
    ContDiffAt ℝ ∞ (fun y => spinFrame T d b L (φ y) (s (φ y))) z := by
  simp only [spinFrame,LinearEquiv.trans_apply,← synthesis_eq hL]
  apply (synthesis n).contDiff.contDiffAt.comp z
  apply contDiffAt_pi.mpr
  intro J
  exact (((scalar_smooth H d b ho hf s hs J).contMDiffAt (ho.mem_nhds hx)).comp z hφ).contDiffAt

/-- The coordinate derivative and the connection commutator together give the
transported covariant derivative along a chart coordinate vector. -/
lemma frame_cov (H : Identities o k G T) (hL : IsModel k L) (d : n = M.dim)
    (b : ∀ y : M, Frame M y) {U : Set M} (ho : IsOpen U)
    (hf : FrameOn M U b) (s : Sec E) (hs : E.SectionOn U s)
    (φ : X n → M) (z : X n) (hx : φ z ∈ U)
    (hφ : ContMDiffAt 𝓘(ℝ, X n) M.model ∞ φ z) (hb : orthonormal g (φ z) (b (φ z)))
    (Q : Getzler.Ball n (r n)) (i : Fin n)
    (hw : Q.W i z = SignatureRadial.dual (Q.LC i z)) (hl : Q.L = 0)
    (ha : (Q.LC i z).transpose = -Q.LC i z)
    (h : ∀ a j, Q.LC i z a j = g.g (φ z)
      (leviCivita g (fun y => b y (Fin.cast d j)) (φ z)
        (mfderiv 𝓘(ℝ, X n) M.model φ z (e i))) (b (φ z) (Fin.cast d a)))
    (v : Total n) (hv : Infinitesimal (Q.LC i z) (pull T d (b (φ z)) (s (φ z))) v) :
    let u := fun y => spinFrame T d b L (φ y) (s (φ y))
    spinFrame T d b L (φ z) (covD C.D s (φ z) (mfderiv 𝓘(ℝ, X n) M.model φ z (e i))) =
      Getzler.pd i u z + (Q.conn i z).mulVec (u z) := by
  let f := fun y => pull T d (b (φ y)) (s (φ y))
  let w := mfderiv 𝓘(ℝ, X n) M.model φ z (e i)
  let a := pull T d (b (φ z)) (covD C.D s (φ z) w)
  have hs' (J : Finset (Fin n)) :=
    (scalar_smooth H d b ho hf s hs J).contMDiffAt (ho.mem_nhds hx)
  have hd (J : Finset (Fin n)) :
      Getzler.pd i (fun y => coeff (f y) J) z = coeff (a - v) J := by
    have hh := mfderiv_comp_apply z ((hs' J).mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (by simp)) (e i)
    rw [mfderiv_eq_fderiv] at hh
    exact hh.trans (slot_deriv H d b ho hx hf hb s hs w _ h v hv J.card (J.orderEmbOfFin rfl))
  have hd' := deriv_synthesis hL f z (fun J => ((hs' J).comp z hφ).contDiffAt) i (a-v) hd
  have skew (j l) : Q.LC i z j l = -Q.LC i z l j := congrFun (congrFun ha l) j
  have ht := (hL.infinitesimal _ skew (f z) v).mp hv
  change columns n (L a) = Getzler.pd i (fun y => columns n (L (f y))) z +
    (Q.conn i z).mulVec (columns n (L (f z)))
  rw [hd',conn_apply Q i z hw hl,← ht,map_sub,map_sub,sub_add_cancel]

/-- Expand each orthonormal vector in chart coordinates before applying the
Clifford generators. -/
lemma frame_dirac (H : Identities o k G T) (hL : IsModel k L) (d : n = M.dim)
    (b : ∀ y : M, Frame M y) (s : Sec E) (φ : X n → M) (z : X n)
    (hb : orthonormal g (φ z) (b (φ z))) (Q : Getzler.Ball n (r n))
    (hd : Q.θ z * Q.e z = 1)
    (hp : ∀ i, mfderiv 𝓘(ℝ, X n) M.model φ z (e i) =
      ∑ a, Q.θ z a i • b (φ z) (Fin.cast d a))
    (he : dirac C s (φ z) = ∑ i, C.c (φ z) (b (φ z) i) (covD C.D s (φ z) (b (φ z) i)))
    (hc : ∀ i, let u := fun y => spinFrame T d b L (φ y) (s (φ y))
               spinFrame T d b L (φ z) (covD C.D s (φ z) (mfderiv 𝓘(ℝ, X n) M.model φ z (e i))) =
                 Getzler.pd i u z + (Q.conn i z).mulVec (u z)) :
    spinFrame T d b L (φ z) (dirac C s (φ z)) =
      localD Q (fun y => spinFrame T d b L (φ y) (s (φ y))) z := by
  rw [he,map_sum]
  unfold localD
  apply Fintype.sum_equiv (finCongr d).symm
  intro j
  obtain ⟨a,rfl⟩ := (finCongr d).surjective j
  rw [Equiv.symm_apply_apply]
  have act (u : E.fiber (φ z)) :
      spinFrame T d b L (φ z) (C.c (φ z) (b (φ z) (Fin.cast d a)) u) =
        (generator n a ⊗ₖ (1 : Getzler.Coef (r n))).mulVec (spinFrame T d b L (φ z) u) := by
    simp only [spinFrame,LinearEquiv.trans_apply,columns_left,
      (hL.action _ _ _).mp (pull_action H d _ hb u a)]
  rw [show finCongr d a = Fin.cast d a from rfl,act]
  have hi := inverse_frame d _ _ _ _ hd hp a
  simp only [hi,cov_sum,map_sum,map_smul,Matrix.mulVec_sum,Matrix.mulVec_smul,hc]

lemma grading_one (n : ℕ) : gradingMatrix (fun _ : Fin n => true) = 1 := by
  ext i j
  simp [gradingMatrix,Matrix.diagonal_apply,Matrix.one_apply]

lemma assemble_local {p : M} (R : SignatureRadial.Model g o k p)
    (H : Identities o k G T)
    (L : Total (2*(2*k)) ≃ₗ[ℂ] Mat (2*(2*k))) (hL : IsModel k L)
    (hi : ∀ (A : Rotation (2*(2*k))) u, ∃ v, Infinitesimal A u v)
    (hd : ∀ (s : Sec E) {x : M} (b : Frame M x), orthonormal g x b →
      dirac C s x = ∑ i, C.c x (b i) (covD C.D s x (b i))) :
    ∃ B : LocalSpin G (2*k) (r (2*(2*k))) p,
      B.Q = R.Q ∧ B.s = fun _ => true := by
  obtain ⟨U,ho,hp,hf,hb⟩ := R.frame
  have ht : Tendsto R.chart (𝓝 0) (𝓝 p) := by
    have ht := (R.chart.continuousAt R.mem).tendsto
    rw [R.center] at ht
    exact ht
  have near := ht.eventually (ho.eventually_mem hp)
  refine ⟨{
    Q := R.Q
    s := fun _ => true
    parallel := ?_
    chart := R.chart
    center := R.center
    mem := R.mem
    smooth := R.smooth
    inverse := R.inverse
    metric := R.metric
    frame := spinFrame T R.dim R.b L
    unitary := ?_
    grade := ?_
    action := ?_
  }, rfl, rfl⟩
  · exact Eventually.of_forall fun z i => by rw [grading_one]; exact Commute.one_left _
  · filter_upwards [near] with z hz
    intro u v
    simp only [spinFrame,LinearEquiv.trans_apply,columns_pair,hL.unitary]
    exact pull_pair H R.dim _ (hb _ hz).1 u v
  · filter_upwards [near] with z hz
    intro v
    rw [grading_one]
    simp only [spinFrame,LinearEquiv.trans_apply,columns_left,
      (hL.chirality _ _).mp (pull_grade H R.dim _ (hb _ hz).1 (hb _ hz).2 v)]
  · intro V hv hV s hs
    have hs' : E.SectionOn (V ∩ U) s :=
      fun a i => (hs a i).mono (fun _ h => ⟨h.1.1,h.2⟩)
    have hf' : FrameOn M (V ∩ U) R.b := fun i => (hf i).mono Set.inter_subset_right
    have hh := hv.inter ho
    have h0 : p ∈ V ∩ U := ⟨hV,hp⟩
    have chart (z) (hz : z ∈ R.chart.source) :=
      R.smooth.contMDiffAt (R.chart.open_source.mem_nhds hz)
    refine ⟨frame_smooth H hL R.dim R.b hh hf' s hs' R.chart 0
      (by rw [R.center]; exact h0) (chart _ R.mem), ?_⟩
    filter_upwards [ht.eventually (hh.eventually_mem h0),R.chart.open_source.mem_nhds R.mem,
      R.Q.dual,R.differential,R.connection,R.twist,R.Q.skew] with z hz hm hdu hdf hc hw hsk
    have hon := (hb _ hz.2).1
    apply frame_dirac H hL R.dim R.b s R.chart z hon R.Q hdu hdf (hd s _ hon)
    intro i
    obtain ⟨v,hv'⟩ := hi (R.Q.LC i z) (pull T R.dim (R.b (R.chart z)) (s (R.chart z)))
    exact frame_cov H hL R.dim R.b hh hf' s hs' R.chart z hz (chart z hm) hon R.Q i
      (hw i) R.detLine (hsk i).1 (hc i) v hv'

/-- Local signature realization with left chirality and ungraded dual spinors. -/
theorem realize : realizeType := by
  intro M _ g o k _ _ p R E C G T H
  obtain ⟨L,hL⟩ := SignatureWordModel.wordModel k
  exact assemble_local R H L hL
    (fun A u => ⟨infinit A u, infinit_eval A u⟩)
    (fun s _ b hb => Support.CompatibleDirac.diracOrtho C s b hb)

end IndexGeometry.GEO12.SignatureLocalOperator
