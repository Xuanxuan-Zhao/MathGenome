import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.D0110ExteriorFiber
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.D0110ExteriorDerivative
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC05_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.D0110Radial
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParallelFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.C0303Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HeatNormalRadius

noncomputable section
namespace IndexGeometry.GEO12.D0110Radial
open Geometry Forms Spin Kahler C0504.Direct.Local D01_10 SupertraceDensity Getzler
open scoped _root_.Manifold Topology ContDiff Matrix Matrix.Norms.Elementwise Kronecker
open Filter
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {M : Manifold} {A : ComplexAtlas M} {g : RiemannianMetric M}
  {W : SmoothBundle M ℂ} {h : W.Metric} {D : W.Connection}
  {n r : ℕ}

lemma positiveGrading (r : ℕ) : gradingMatrix (r := r) (fun _ => true) = 1 := by
  simp [gradingMatrix]

def flatBall (ev : Even n) (r : ℕ) : Ball n r where
  even := ev
  θ _ := 1
  e _ := 1
  LC _ _ := 0
  W _ _ := 0
  L _ _ := 0
  smooth := ⟨contDiffAt_const, contDiffAt_const, fun _ =>
    ⟨contDiffAt_const,contDiffAt_const,contDiffAt_const⟩⟩
  origin := rfl
  dual := by simp
  skew := by simp
  torsion := by simp [pd]
  radial := by simp

section Point

private def pointChart (hd : M.dim = 0) (hn : n = 0) (x : M) :
    OpenPartialHomeomorph (X n) M where
  toFun _ := x
  invFun _ := 0
  source := Set.univ
  target := {x}
  map_source' := by intro; simp
  map_target' := by intro; simp
  left_inv' := by
    have : IsEmpty (Fin n) := hn ▸ inferInstanceAs (IsEmpty (Fin 0))
    intro y _
    exact Subsingleton.elim _ _
  right_inv' := by intro y hy; exact Eq.symm hy
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const
  open_source := isOpen_univ
  open_target := by
    have : IsEmpty (Fin M.dim) := hd ▸ inferInstanceAs (IsEmpty (Fin 0))
    have e : {x} = (extChartAt M.model x).source := by
      ext y
      constructor
      · rintro (rfl : y = x)
        exact mem_extChartAt_source _
      · intro hy
        exact (extChartAt M.model x).injOn hy (mem_extChartAt_source x)
          (Subsingleton.elim _ _)
    rw [e]
    exact isOpen_extChartAt_source _

private def pointAdapted (A : ComplexAtlas M) (g : RiemannianMetric M)
    (hd : M.dim = 0) : Adapted A g where
  U := Set.univ
  opened := isOpen_univ
  b := basis
  smooth i := by have := i.isLt; omega
  onb x _ := Matrix.ext fun i _ => by have := i.isLt; omega
  pair _ _ j := by have := j.isLt; omega

@[instance_reducible] private def onlyDegree (hn : A.n = 0) : Unique (Fin (A.n+1)) where
  default := ⟨0,by omega⟩
  uniq j := Fin.ext (show j.val = 0 by omega)

private def vacuum (A : ComplexAtlas M) (W : SmoothBundle M ℂ) (x : M) :
    ↥(Total.Fiber A W 0 x) ≃ₗ[ℂ] W.fiber x := by
  letI := Module.restrictScalars ℝ ℂ (W.fiber x)
  refine {
    toFun := fun u => u.val 0
    invFun := fun w => ⟨AlternatingMap.constOfIsEmpty ℝ _ (Fin 0) w,
      fun _ i => Fin.elim0 i⟩
    left_inv := ?_
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  intro u
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  exact congrArg u.val (Subsingleton.elim 0 v)

private def ground (T : CanonicalExterior A g h D) (hn : A.n = 0) (x : M) :
    T.E.fiber x ≃ₗ[ℂ] W.fiber x :=
  letI := onlyDegree hn
  (T.identify x).trans ((LinearEquiv.piUnique ℂ
    (fun j : Fin (A.n+1) => ↥(Total.Fiber A W j.val x))).trans (vacuum A W x))

private lemma ground_metric (T : CanonicalExterior A g h D) (hn : A.n = 0)
    (x : M) (u v : T.E.fiber x) :
    T.K.h.h x u v = h.h x (ground T hn x u) (ground T hn x v) := by
  have hd : M.dim = 0 := by rw [A.dimension,hn,mul_zero]
  let := onlyDegree hn
  rw [T.metric x (basis x) (pointAdapted A g hd |>.onb x trivial), Total.pair,
    Fintype.sum_unique]
  change (Nat.factorial 0 : ℂ)⁻¹ * (∑ t : Fin 0 → Fin M.dim,
    h.h x ((T.identify x u default).val (basis x ∘ t))
      ((T.identify x v default).val (basis x ∘ t))) = _
  rw [Fintype.sum_unique, Nat.factorial_zero, Nat.cast_one,inv_one,one_mul]
  rw [show basis x ∘ (default : Fin 0 → Fin M.dim) = 0 from Subsingleton.elim _ _]
  rfl

private lemma ground_grade (T : CanonicalExterior A g h D) (hn : A.n = 0)
    (x : M) (u : T.E.fiber x) : T.G.gamma x u = u := by
  apply (T.identify x).injective
  funext j
  rw [T.parity,show (-1 : ℂ)^j.val = 1 by rw [show j.val = 0 by omega,pow_zero],one_smul]

lemma unitary_coordinates (h : W.Metric) (x : M) (B : Module.Basis (Fin W.rank) ℂ (W.fiber x))
    (hb : ∀ i j, h.h x (B i) (B j) = if i = j then 1 else 0) (u v : W.fiber x) :
    h.h x u v = ∑ i, B.equivFun u i * star (B.equivFun v i) := by
  let L (v : W.fiber x) : W.fiber x →ₗ[ℂ] ℂ :=
    { toFun := fun u => h.h x u v
      map_add' := fun a b => h.add x a b v
      map_smul' := fun c a => h.linear x c a v }
  have expand (a b : W.fiber x) : h.h x a b = ∑ i, B.equivFun a i * h.h x (B i) b := by
    have e := congrArg (L b) (B.sum_repr a)
    rw [map_sum] at e
    simp only [map_smul,smul_eq_mul] at e
    exact e.symm
  rw [expand]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.hermitian, expand v]
  simp [hb]

@[instance_reducible] private def emptyWord (hn : n = 0) : Unique (Word n) where
  default := ∅
  uniq I := by
    apply Finset.ext
    intro i
    have := i.isLt
    omega

private lemma pointFrame (T : CanonicalExterior A g h D) (hn : A.n = 0)
    (x : M) (b : W.fiber x ≃ₗ[ℂ] (Fin W.rank → ℂ))
    (hb : ∀ u v, h.h x u v = ∑ i, b u i * star (b v i)) :
    ∃ F : T.E.fiber x ≃ₗ[ℂ] SupertraceDensity.Fiber (2*A.n) W.rank,
      ∀ u v, T.K.h.h x u v = ∑ i, F u i * star (F v i) := by
  let := emptyWord (show 2*A.n = 0 by omega)
  let e := Equiv.uniqueProd (Fin W.rank) (Word (2*A.n))
  refine ⟨((ground T hn x).trans b).trans (LinearEquiv.funCongrLeft ℂ ℂ e), ?_⟩
  intro u v
  rw [ground_metric T hn,hb]
  exact (e.sum_comp (fun i => b (ground T hn x u) i * star (b (ground T hn x v) i))).symm

private lemma pointSpin (T : CanonicalExterior A g h D) (hn : A.n = 0)
    (x : M) (F : ∀ y, T.E.fiber y ≃ₗ[ℂ] SupertraceDensity.Fiber (2*A.n) W.rank)
    (hf : ∀ u v, T.K.h.h x u v = ∑ i, F x u i * star (F x v i)) :
    ∃ B : LocalSpin T.G A.n W.rank x,
      B.s = (fun _ => true) ∧ CanonicalCurvature A g D x B.Q := by
  have hd : M.dim = 0 := by rw [A.dimension,hn,mul_zero]
  have hz : 2*A.n = 0 := by omega
  have : IsEmpty (Fin M.dim) := hd ▸ inferInstanceAs (IsEmpty (Fin 0))
  have : IsEmpty (Fin (2*A.n)) := hz ▸ inferInstanceAs (IsEmpty (Fin 0))
  let Q := flatBall (even_two_mul A.n) W.rank
  let C := pointChart hd hz x
  refine ⟨{ Q := Q
            s := fun _ => true
            parallel := by simp [positiveGrading]
            chart := C
            center := rfl
            mem := Set.mem_univ _
            smooth := contMDiffOn_const
            inverse := contMDiffOn_const
            metric := ?_
            frame := F
            unitary := Eventually.of_forall fun _ => hf
            grade := ?_
            action := ?_ },rfl,pointAdapted A g hd,trivial,1,1,one_mul _,one_mul _,?_⟩
  · apply Eventually.of_forall
    intro z u v
    dsimp only
    rw [show u = 0 from Subsingleton.elim (α := X (2*A.n)) u 0,map_zero,map_zero,LinearMap.zero_apply,
      Fintype.sum_empty]
  · apply Eventually.of_forall
    intro z u
    have ev : volumeMatrix (2*A.n) = 1 := by simp [hz,volumeMatrix]
    rw [ground_grade T hn, ev, positiveGrading, Matrix.one_kronecker_one, Matrix.one_mulVec]
  · intro U _ _ f _
    refine ⟨contDiffAt_const (c := F x (f x)),Eventually.of_forall fun z => ?_⟩
    simp [dirac,contraction,SupertraceDensity.localD]
  · exact fun i => isEmptyElim i

end Point
lemma fiber_unitary (h : W.Metric) (x : M) :
    ∃ b : W.fiber x ≃ₗ[ℂ] (Fin W.rank → ℂ),
      ∀ u v, h.h x u v = ∑ i, b u i * star (b v i) := by
  obtain ⟨⟨s,hs⟩,hb⟩ := ParallelFrames.fiberFrames h x
  obtain ⟨B,hB⟩ := hb s hs
  exact ⟨B.equivFun,unitary_coordinates h x B (fun i j => by rw [hB,hB,hs])⟩

/-- The construction in complex dimension zero, including the zero bundle. -/
theorem canonicalLocalSpin_zero (T : CanonicalExterior A g h D) (hn : A.n = 0) (x : M) :
    ∃ B : LocalSpin T.G A.n W.rank x,
      B.s = (fun _ => true) ∧ CanonicalCurvature A g D x B.Q := by
  have frames (y : M) : ∃ F : T.E.fiber y ≃ₗ[ℂ] SupertraceDensity.Fiber (2*A.n) W.rank,
      ∀ u v, T.K.h.h y u v = ∑ i, F u i * star (F v i) := by
    obtain ⟨b,hb⟩ := fiber_unitary h y
    exact pointFrame T hn y b hb
  exact pointSpin T hn x (fun y => (frames y).choose) (frames x).choose_spec


open KahlerLift

/-- Realification in interlaced order, transported to the normal coordinate labels. -/
def pairedMap {d : ℕ} (ev : Even d) (e : Fin d ≃ Fin n) :
    CM d →L[ℝ] Rotation n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B => (realify ev B).submatrix e.symm e.symm
    map_add' := by
      intro B C
      ext i j
      simp only [Matrix.submatrix_apply,realify,Matrix.of_apply,Matrix.add_apply,
        Complex.add_re,Complex.add_im]
      split_ifs <;> simp [add_comm]
    map_smul' := by
      intro c B
      ext i j
      simp only [Matrix.submatrix_apply,realify,Matrix.of_apply,Matrix.smul_apply,
        RingHom.id_apply,Complex.smul_re,Complex.smul_im]
      split_ifs <;> simp }

lemma pairedMap_skew {d : ℕ} (ev : Even d) (e : Fin d ≃ Fin n)
    (B : CM d) (hb : Bᴴ = -B) : (pairedMap ev e B)ᵀ = -pairedMap ev e B := by
  apply Matrix.ext
  intro i j
  change realify ev B (e.symm j) (e.symm i) = -realify ev B (e.symm i) (e.symm j)
  generalize e.symm i = a
  generalize e.symm j = b
  let k (p : Fin d) : Fin (d/2) := ⟨p.val/2,by obtain ⟨m,hm⟩ := ev; omega⟩
  have h := congrArg (fun C : CM d => C (k a) (k b)) hb
  simp only [Matrix.conjTranspose_apply,Matrix.neg_apply] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_re,Complex.conj_im,Complex.neg_re,
    Complex.neg_im,neg_inj,k] at hr hi
  simp only [realify, Matrix.of_apply, hr, hi]
  split_ifs <;> first | omega | simp

def detMap (d : ℕ) : CM d →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap _ ℝ ℂ)

lemma pd_map {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (L : V →L[ℝ] U)
    (i : Fin n) {f : X n → V} (hf : ContDiffAt ℝ ∞ f 0) :
    pd i (L ∘ f) 0 = L (pd i f 0) := by
  unfold pd
  rw [(L.hasFDerivAt.comp 0 (hf.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

lemma pd_skew {f : X n → Coef r} (hf : ContDiffAt ℝ ∞ f 0)
    (hs : ∀ᶠ x in 𝓝 0, (f x)ᴴ = -f x) (i : Fin n) :
    (pd i f 0)ᴴ = -pd i f 0 := by
  let L : Coef r →L[ℝ] Coef r := LinearMap.toContinuousLinearMap {
    toFun := fun B => Bᴴ
    map_add' := Matrix.conjTranspose_add
    map_smul' := by intro c B; simp }
  have e : L ∘ f =ᶠ[𝓝 0] -f := hs
  change L (pd i f 0) = _
  rw [← pd_map L i hf]
  unfold pd
  rw [e.fderiv_eq, fderiv_neg]
  rfl

/-- The two unitary connections before passing to real frames and determinant.
The coframe columns are the components of the coordinate vectors. -/
structure UnitaryGauge (d n r : ℕ) (ev : Even d) (e : Fin d ≃ Fin n) where
  even : Even n
  θ : X n → Rotation n
  dualFrame : X n → Rotation n
  B : Fin n → X n → CM d
  C : Fin n → X n → Coef r
  smoothθ : ContDiffAt ℝ ∞ θ 0
  smoothDual : ContDiffAt ℝ ∞ dualFrame 0
  smoothB : ∀ i, ContDiffAt ℝ ∞ (B i) 0
  smoothC : ∀ i, ContDiffAt ℝ ∞ (C i) 0
  origin : θ 0 = 1
  dual : ∀ᶠ x in 𝓝 0, θ x * dualFrame x = 1
  skew : ∀ᶠ x in 𝓝 0, ∀ i, (B i x)ᴴ = -B i x ∧ (C i x)ᴴ = -C i x
  torsion : ∀ᶠ x in 𝓝 0, ∀ i j b,
    pd i θ x b j + (∑ a, pairedMap ev e (B i x) b a * θ x a j) =
    pd j θ x b i + (∑ a, pairedMap ev e (B j x) b a * θ x a i)
  radial : ∀ᶠ x in 𝓝 0, (θ x).mulVec x = x ∧
    (∑ i, x i • B i x) = 0 ∧ (∑ i, x i • C i x) = 0

namespace UnitaryGauge
variable {d : ℕ} {ev : Even d} {e : Fin d ≃ Fin n} (U : UnitaryGauge d n r ev e)

def ball : Ball n r where
  even := U.even
  θ := U.θ
  e := U.dualFrame
  LC i := pairedMap ev e ∘ U.B i
  W := U.C
  L i := detMap d ∘ U.B i
  smooth := ⟨U.smoothθ,U.smoothDual,fun i =>
    ⟨(pairedMap ev e).contDiff.contDiffAt.comp 0 (U.smoothB i), U.smoothC i,
     (detMap d).contDiff.contDiffAt.comp 0 (U.smoothB i)⟩⟩
  origin := U.origin
  dual := U.dual
  skew := by
    filter_upwards [U.skew] with x hx
    intro i
    refine ⟨pairedMap_skew ev e _ (hx i).1,(hx i).2,?_⟩
    change star (U.B i x).trace = -(U.B i x).trace
    rw [← Matrix.trace_conjTranspose,(hx i).1,Matrix.trace_neg]
  torsion := U.torsion
  radial := by
    filter_upwards [U.radial] with x hx
    refine ⟨hx.1,?_,hx.2.2,?_⟩
    · simpa only [map_sum,map_smul,map_zero,Function.comp_apply] using congrArg (pairedMap ev e) hx.2.1
    · simpa only [map_sum,map_smul,map_zero,Function.comp_apply] using congrArg (detMap d) hx.2.1

def curl (i j : Fin n) := pd i (U.B j) 0 - pd j (U.B i) 0

lemma curl_skew (i j : Fin n) : (U.curl i j)ᴴ = -U.curl i j := by
  have h (i j : Fin n) := pd_skew (U.smoothB j) (U.skew.mono fun _ hx => (hx j).1) i
  rw [curl,Matrix.conjTranspose_sub,h,h,neg_sub_neg,neg_sub]

lemma curl_real (i j : Fin n) :
    (pd i (U.ball.LC j) 0 - pd j (U.ball.LC i) 0).submatrix e e =
    realify ev (U.curl i j) := by
  change (pd i (pairedMap ev e ∘ U.B j) 0 - pd j (pairedMap ev e ∘ U.B i) 0).submatrix e e = _
  rw [pd_map _ _ (U.smoothB j),pd_map _ _ (U.smoothB i),← map_sub]
  apply Matrix.ext
  intro a b
  change realify ev (U.curl i j) (e.symm (e a)) (e.symm (e b)) = _
  rw [e.symm_apply_apply,e.symm_apply_apply]

lemma curl_line (i j : Fin n) :
    pd i (U.ball.L j) 0 - pd j (U.ball.L i) 0 = (U.curl i j).trace := by
  change pd i (detMap d ∘ U.B j) 0 - pd j (detMap d ∘ U.B i) 0 = _
  rw [pd_map _ _ (U.smoothB j),pd_map _ _ (U.smoothB i),← map_sub]
  rfl

end UnitaryGauge

/-- Column sections used in the definition of the characteristic matrix. -/
def columnSection (W : SmoothBundle M ℂ) (x : M) (k : Fin W.rank) : Sec W :=
  fun y => (W.coord x y).symm (Pi.single k 1)

lemma column_smooth (W : SmoothBundle M ℂ) (x : M) (k : Fin W.rank) :
    W.SectionOn (W.patch x) (columnSection W x k) :=
  fun a i => (W.transition a x (Pi.single k 1) i).mono fun _ hy => ⟨hy.2,hy.1⟩

lemma matrix_column (D : W.Connection) (x : M) (u v : Tangent M x) (k : Fin W.rank) :
    (Characteristic.bundleMatrix D x u v).mulVec (Pi.single k 1) =
      W.coord x x (bundleCurvature D (extend x u) (extend x v) (columnSection W x k) x) := by
  rw [Matrix.mulVec_single_one]
  funext i
  let z := W.coord x x (bundleCurvature D (extend x u) (extend x v) (columnSection W x k) x) i
  change (z.re : ℂ) + Complex.I * z.im = z
  rw [mul_comm,Complex.re_add_im]

/-- The coefficient comparison only needs the action of curvature on the
original chart columns. The conjugating matrices are independent of i and j. -/
theorem curvature_of_columns (D : W.Connection) (x : M)
    (E : Adapted A g) (hx : x ∈ E.U)
    (U : UnitaryGauge M.dim (2*A.n) W.rank
      (A.dimension.symm ▸ even_two_mul A.n) (finCongr A.dimension))
    (F : W.fiber x ≃ₗ[ℂ] (Fin W.rank → ℂ))
    (ht : ∀ i j, U.curl (finCongr A.dimension i) (finCongr A.dimension j) =
      tangentArray E x i j)
    (hw : ∀ i j : Fin M.dim, ∀ k,
      let e := finCongr A.dimension
      (pd (e i) (U.C (e j)) 0 - pd (e j) (U.C (e i)) 0).mulVec
        (F (columnSection W x k x)) =
      F (bundleCurvature D (extend x (E.b x i)) (extend x (E.b x j))
        (columnSection W x k) x)) :
    CanonicalCurvature A g D x U.ball := by
  let f := (W.coord x x).symm.trans F
  let P := LinearMap.toMatrix' f.toLinearMap
  let T := LinearMap.toMatrix' f.symm.toLinearMap
  have hp : P * T = 1 := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec]
    simp [P,T,LinearMap.toMatrix'_mulVec]
  have ht' : T * P = 1 := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec]
    simp [P,T,LinearMap.toMatrix'_mulVec]
  refine ⟨E,hx,P,T,hp,ht',?_⟩
  intro i j
  dsimp only
  rw [← ht i j]
  refine ⟨U.curl_skew _ _,U.curl_real _ _,U.curl_line _ _,?_⟩
  suffices eq : (pd (finCongr A.dimension i) (U.ball.W (finCongr A.dimension j)) 0 -
      pd (finCongr A.dimension j) (U.ball.W (finCongr A.dimension i)) 0) * P =
      P * Characteristic.bundleMatrix D x (E.b x i) (E.b x j) by
    rw [← eq,mul_assoc,hp,mul_one]
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,matrix_column]
  simp only [P,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe,f,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact hw i j k

abbrev V (r : ℕ) := Fin r → ℂ

def matrixOp (r : ℕ) : Coef r →L[ℝ] V r →L[ℝ] V r :=
  LinearMap.toContinuousLinearMap {
    toFun := fun B => LinearMap.toContinuousLinearMap (B.mulVecLin.restrictScalars ℝ)
    map_add' := fun B C => ContinuousLinearMap.ext fun v => Matrix.add_mulVec B C v
    map_smul' := fun c B => ContinuousLinearMap.ext fun v => Matrix.smul_mulVec c B v }

def nablaCoord (C : Fin n → X n → Coef r) (i : Fin n) (s : X n → V r) (x : X n) :=
  pd i s x + (C i x).mulVec (s x)

lemma radial_center {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Fin n → X n → Y} (hc : ∀ i, ContDiffAt ℝ ∞ (C i) 0)
    (hr : ∀ᶠ x in 𝓝 0, ∑ i, x i • C i x = 0) (i : Fin n) : C i 0 = 0 := by
  have h : (fun x : X n => ∑ j, x j • C j x) =ᶠ[𝓝 0] (fun _ => 0) := hr
  have e := congrArg (fun L : X n →L[ℝ] Y => L (Pi.single i 1)) (h.fderiv_eq (𝕜 := ℝ))
  have hd (j) := (hc j).differentiableAt (by simp)
  have hp (j : Fin n) : DifferentiableAt ℝ (fun x : X n => x j) 0 := differentiableAt_apply _ _
  rw [fderiv_fun_sum (A := fun j (x : X n) => x j • C j x)
    (fun j _ => (hp j).smul (hd j))] at e
  simp [fderiv_fun_smul (hp _) (hd _),
    fderiv_apply, Pi.single_apply,ite_smul] at e
  exact e

lemma second_coord {C : Fin n → X n → Coef r} (hc : ∀ i, ContDiffAt ℝ ∞ (C i) 0)
    (hz : ∀ i, C i 0 = 0) {s : X n → V r} (hs : ContDiffAt ℝ ∞ s 0)
    (i j : Fin n) :
    nablaCoord C i (nablaCoord C j s) 0 =
      fderiv ℝ (fderiv ℝ s) 0 (Pi.single i 1) (Pi.single j 1) +
      (pd i (C j) 0).mulVec (s 0) := by
  let L := matrixOp r
  let a := L ∘ C j
  have ha : DifferentiableAt ℝ a 0 :=
    (L.contDiff.contDiffAt.comp 0 (hc j)).differentiableAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ s) 0 :=
    (hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hu := hs.differentiableAt (by simp)
  rw [nablaCoord,hz,Matrix.zero_mulVec,add_zero]
  change fderiv ℝ (fun x => fderiv ℝ s x (Pi.single j 1) + a x (s x)) 0 (Pi.single i 1) = _
  have hj : DifferentiableAt ℝ (fun _ : X n => Pi.single j 1 : X n → X n) 0 :=
    differentiableAt_const _
  rw [fderiv_fun_add (hD.clm_apply hj) (ha.clm_apply hu),
    fderiv_clm_apply hD hj, fderiv_clm_apply ha hu]
  have h0 : a 0 = 0 := by simp [a,hz]
  simp only [h0, fderiv_fun_const,Pi.zero_apply, _root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,_root_.zero_apply,map_zero,zero_add]
  rw [← show L (pd i (C j) 0) = fderiv ℝ a 0 (Pi.single i 1) from (pd_map L i (hc j)).symm]
  rfl

theorem radial_commutator {C : Fin n → X n → Coef r} (hc : ∀ i, ContDiffAt ℝ ∞ (C i) 0)
    (hr : ∀ᶠ x in 𝓝 0, ∑ i, x i • C i x = 0)
    {s : X n → V r} (hs : ContDiffAt ℝ ∞ s 0) (i j : Fin n) :
    nablaCoord C i (nablaCoord C j s) 0 - nablaCoord C j (nablaCoord C i s) 0 =
      (pd i (C j) 0 - pd j (C i) 0).mulVec (s 0) := by
  rw [second_coord hc (radial_center hc hr) hs,second_coord hc (radial_center hc hr) hs,
    hs.isSymmSndFDerivAt (by simp) (Pi.single i 1) (Pi.single j 1),
    add_sub_add_left_eq_sub,Matrix.sub_mulVec]

/-- Differentiate covariant derivatives evaluated on moving coordinate vectors.
The derivative of the vector argument contributes precisely the bracket term. -/
lemma moving_direction {N : X n → X n →L[ℝ] V r} {Y : X n → X n}
    (hN : DifferentiableAt ℝ N 0) (hY : DifferentiableAt ℝ Y 0) (i j : Fin n)
    (hy : Y 0 = Pi.single j 1) :
    pd i (fun z => N z (Y z)) 0 =
      N 0 (pd i Y 0) + pd i (fun z => N z (Pi.single j 1)) 0 := by
  have hj : DifferentiableAt ℝ (fun _ : X n => Pi.single j 1 : X n → X n) 0 :=
    differentiableAt_const _
  unfold pd
  rw [fderiv_clm_apply hN hY,fderiv_clm_apply hN hj,hy]
  simp

theorem moving_commutator {C : Fin n → X n → Coef r} (hc : ∀ i, ContDiffAt ℝ ∞ (C i) 0)
    (hr : ∀ᶠ x in 𝓝 0, ∑ i, x i • C i x = 0)
    {s : X n → V r} (hs : ContDiffAt ℝ ∞ s 0)
    {N : X n → X n →L[ℝ] V r} (hN : DifferentiableAt ℝ N 0)
    (he : ∀ k, (fun z => N z (Pi.single k 1)) =ᶠ[𝓝 0] nablaCoord C k s)
    {Y Z : X n → X n} (hY : DifferentiableAt ℝ Y 0) (hZ : DifferentiableAt ℝ Z 0)
    (i j : Fin n) (hy : Y 0 = Pi.single i 1) (hz : Z 0 = Pi.single j 1) :
    pd i (fun z => N z (Z z)) 0 - pd j (fun z => N z (Y z)) 0 -
      N 0 (pd i Z 0 - pd j Y 0) =
      (pd i (C j) 0 - pd j (C i) 0).mulVec (s 0) := by
  rw [moving_direction hN hZ i j hz,moving_direction hN hY j i hy,map_sub,
    ← radial_commutator hc hr hs i j]
  have eq (i j : Fin n) : pd i (fun z => N z (Pi.single j 1)) 0 =
      nablaCoord C i (nablaCoord C j s) 0 := by
    rw [nablaCoord,radial_center hc hr i,Matrix.zero_mulVec,add_zero]
    unfold pd
    rw [(he j).fderiv_eq]
  rw [eq i j,eq j i,add_sub_add_comm,add_sub_cancel_left]

section Transfer

variable {S : Type} {x : M} {E : Adapted A g}

def direction (E : Adapted A g) (x : M) (i : Fin M.dim) :=
  extend x (E.b x i)

/-- Local first derivative identities needed on a single test section and
its first covariant derivatives. Y denotes the chart components of the
constant extensions from the original manifold chart. -/
structure ChartRule (E : Adapted A g) (x : M) (C : Fin (2*A.n) → X (2*A.n) → Coef r)
    (op : TangentField M → S → S) (read : S → X (2*A.n) → V r) (s : S) where
  Y : Fin M.dim → X (2*A.n) → X (2*A.n)
  smoothY : ∀ i, DifferentiableAt ℝ (Y i) 0
  initial : ∀ i, Y i 0 = Pi.single (finCongr A.dimension i) 1
  N : X (2*A.n) → X (2*A.n) →L[ℝ] V r
  smoothN : DifferentiableAt ℝ N 0
  smooth : ContDiffAt ℝ ∞ (read s) 0
  coordinate : ∀ k, (fun z => N z (Pi.single k 1)) =ᶠ[𝓝 0] nablaCoord C k (read s)
  moving : ∀ i, read (op (direction E x i) s) =ᶠ[𝓝 0] fun z => N z (Y i z)
  center : ∀ i j, read (op (direction E x i) (op (direction E x j) s)) 0 =
    pd (finCongr A.dimension i) (read (op (direction E x j) s)) 0
  bracket_at : ∀ i j, read (op (bracket (direction E x i) (direction E x j)) s) 0 =
    N 0 (pd (finCongr A.dimension i) (Y j) 0 - pd (finCongr A.dimension j) (Y i) 0)

lemma ChartRule.commutator {C : Fin (2*A.n) → X (2*A.n) → Coef r}
    {op : TangentField M → S → S} {read : S → X (2*A.n) → V r} {s : S}
    (R : ChartRule E x C op read s)
    (hc : ∀ i, ContDiffAt ℝ ∞ (C i) 0)
    (hr : ∀ᶠ z in 𝓝 0, ∑ i, z i • C i z = 0) (i j : Fin M.dim) :
    let e := finCongr A.dimension
    let a := direction E x i
    let b := direction E x j
    (pd (e i) (C (e j)) 0 - pd (e j) (C (e i)) 0).mulVec (read s 0) =
      read (op a (op b s)) 0 - read (op b (op a s)) 0 -
        read (op (bracket a b) s) 0 := by
  dsimp only
  rw [R.center,R.center,R.bracket_at,
    ← moving_commutator hc hr R.smooth R.smoothN R.coordinate (R.smoothY i)
      (R.smoothY j) _ _ (R.initial i) (R.initial j)]
  unfold pd
  rw [(R.moving j).fderiv_eq,(R.moving i).fderiv_eq]

def tangentRead (E : Adapted A g) (p : X (2*A.n) → M) (s : TangentField M)
    (z : X (2*A.n)) : V (M.dim/2) := fun a => coord E (p z) a (s (p z))

lemma axis_column (hx : x ∈ E.U) (k : Idx M) :
    (fun a => coord E x a (axisE E k x)) = Pi.single k 1 := by
  have onb (i j : Fin M.dim) : g.g x (E.b x i) (E.b x j) = if i = j then 1 else 0 := by
    have he := congrArg (fun B : Rotation M.dim => B i j) (E.onb x hx)
    exact he.trans Matrix.one_apply
  funext i
  have hne : second i ≠ first k := by
    intro e
    have := congrArg Fin.val e
    simp only [first,second] at this
    omega
  have he : first i = first k ↔ i = k := by
    simp [first,Fin.ext_iff]
  simp [coord,axisE,onb,hne,he,Pi.single_apply,apply_ite Complex.ofReal]

theorem curvature_of_chart (D : W.Connection) (hx : x ∈ E.U)
    (U : UnitaryGauge M.dim (2*A.n) W.rank
      (A.dimension.symm ▸ even_two_mul A.n) (finCongr A.dimension))
    (p : X (2*A.n) → M) (hp : p 0 = x)
    (F : ∀ y, W.fiber y ≃ₗ[ℂ] V W.rank)
    (ht : ∀ k, ChartRule E x U.B (nabla g) (tangentRead E p) (axisE E k))
    (hw : ∀ k, ChartRule E x U.C (bundleNabla D)
      (fun s z => F (p z) (s (p z))) (columnSection W x k)) :
    CanonicalCurvature A g D x U.ball := by
  subst x
  apply curvature_of_columns D (p 0) E hx U (F (p 0))
  · intro i j
    apply Matrix.ext_of_mulVec_single
    intro k
    have e := (ht k).commutator U.smoothB (U.radial.mono fun _ h => h.2.1) i j
    dsimp only at e
    unfold tangentRead at e
    rw [axis_column hx] at e
    rw [UnitaryGauge.curl,e,Matrix.mulVec_single_one]
    funext a
    simp only [Pi.sub_apply,Matrix.col,Matrix.transpose_apply,tangentArray,Matrix.of_apply,curvature,direction,coord,
      map_sub,Complex.ofReal_sub,mul_sub]
    abel
  · intro i j k
    have e := (hw k).commutator U.smoothC (U.radial.mono fun _ h => h.2.2) i j
    dsimp only at e
    simp only [direction] at e
    simp only [bundleCurvature,map_sub]
    exact e

end Transfer
end IndexGeometry.GEO12.D0110Radial

namespace IndexGeometry.GEO12.D0110Radial.Rays
open Set Filter Heat.Radial.C0303
open scoped ContDiff Topology
variable {H Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
set_option maxHeartbeats 800000
abbrev Phase (H Y : Type) := H × H × Y
variable (B : H → H →L[ℝ] Y →L[ℝ] Y) (w : Y)

def field (q : Phase H Y) : Phase H Y := (0,q.1,B q.2.1 q.1 q.2.2)
def start (v : H) : Phase H Y := (v,0,w)

lemma field_smooth {q : Phase H Y} (hb : ContDiffAt ℝ ∞ B q.2.1) :
    ContDiffAt ℝ ∞ (field B) q :=
  contDiffAt_const.prodMk (contDiffAt_fst.prodMk
    (((hb.comp q contDiffAt_snd.fst).clm_apply contDiffAt_fst).clm_apply contDiffAt_snd.snd))

def scale (a : ℝ) : Phase H Y →L[ℝ] Phase H Y :=
  (a • ContinuousLinearMap.fst ℝ H (H × Y)).prod (ContinuousLinearMap.snd ℝ H (H × Y))

lemma reparam {q : ℝ → Phase H Y} {a t : ℝ}
    (hd : HasDerivAt q (field B (q (a*t))) (a*t)) :
    HasDerivAt (fun s => scale a (q (a*s))) (field B (scale a (q (a*t)))) t := by
  have h := (scale (H := H) (Y := Y) a).hasFDerivAt.comp_hasDerivAt t
    (hd.scomp t ((hasDerivAt_id' t).const_mul a))
  simpa [Function.comp_def,scale,field] using h

lemma agree {q p : ℝ → Phase H Y} {b : ℝ} (hb : 0 ≤ b) (he : q 0 = p 0)
    (hq : ∀ t ∈ Icc 0 b, HasDerivAt q (field B (q t)) t)
    (hp : ∀ t ∈ Icc 0 b, HasDerivAt p (field B (p t)) t)
    (hs : ∀ t ∈ Icc 0 b, ContDiffAt ℝ ∞ B (q t).2.1) : q b = p b := by
  refine propagate isPreconnected_Icc (fun s => q s = p s) ?_
    (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) he
  intro t ht
  by_cases e : q t = p t
  · have eq := unique_germ (field B) q p ht e ((field_smooth B (hs t ht)).of_le (by simp))
      (eventually_mem_nhdsWithin.mono fun s h => (hq s h).hasDerivWithinAt)
      (eventually_mem_nhdsWithin.mono fun s h => (hp s h).hasDerivWithinAt)
    exact eq.mono fun s h => iff_of_true h e
  · exact (eventually_different (hq t ht).continuousAt.continuousWithinAt
      (hp t ht).continuousAt.continuousWithinAt e).mono fun s h => iff_of_false h e

lemma positions {q : ℝ → Phase H Y} {l b : ℝ} (h0 : 0 ∈ Ioo l b)
    {v : H} (he : q 0 = start w v)
    (hq : ∀ t ∈ Ioo l b, HasDerivAt q (field B (q t)) t) :
    ∀ t ∈ Ioo l b, (q t).1 = v ∧ (q t).2.1 = t • v := by
  have const {f : ℝ → H} (h : ∀ t ∈ Ioo l b, HasDerivAt f 0 t) (t) (ht : t ∈ Ioo l b) :
      f t = f 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs => (h s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (h s hs).deriv) ht h0
  have hv (t) (ht : t ∈ Ioo l b) : (q t).1 = v := by
    have h := const (f := fun s => (q s).1) (fun s hs =>
      (ContinuousLinearMap.fst ℝ H (H × Y)).hasFDerivAt.comp_hasDerivAt s (hq s hs)) t ht
    rw [he] at h
    exact h
  intro t ht
  refine ⟨hv t ht,?_⟩
  have h := const (f := fun s => (q s).2.1 - s • v) (fun s hs => by
    have hd : HasDerivAt (fun u => (q u).2.1) (q s).1 s :=
      ((ContinuousLinearMap.fst ℝ H Y).comp (ContinuousLinearMap.snd ℝ H (H × Y))).hasFDerivAt.comp_hasDerivAt s (hq s hs)
    simpa [hv s hs] using! hd.sub ((hasDerivAt_id' s).smul_const v)) t ht
  simpa [he,start,sub_eq_zero] using h

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ Y]

/-- Smooth radial parallel sections. The autonomous equation keeps the
initial velocity as a variable, so fixed-time smoothness suffices. -/
theorem radial_solution {D : Set H} (ho : IsOpen D) (h0 : (0 : H) ∈ D)
    (hb : ContDiffOn ℝ ∞ B D) :
    ∃ f : H → Y, f 0 = w ∧ ∀ᶠ x in 𝓝 0,
      ContDiffAt ℝ ∞ f x ∧ fderiv ℝ f x x = B x x (f x) := by
  let S : Set (Phase H Y) := {z | z.2.1 ∈ D}
  have hs : IsOpen S := ho.preimage continuous_snd.fst
  obtain ⟨Φ,T,U,hT,hU,hΦ⟩ := chart_flow (field B) S hs
    (fun z hz => (field_smooth B (hb.contDiffAt (ho.mem_nhds hz))).contDiffWithinAt)
    (start w 0) h0
  obtain ⟨l,b,h0',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  obtain ⟨a,ha,hb'⟩ := exists_between h0'.2
  have ha' : a ∈ Ioo l b := ⟨h0'.1.trans ha,hb'⟩
  have sub : Icc 0 a ⊆ Ioo l b := Icc_subset_Ioo h0'.1 hb'
  let q := fun (v : H) (s : ℝ) => Φ s (start w v)
  have solve (v : H) (hv : start w v ∈ U) (s) (hs' : s ∈ Ioo l b) :
      HasDerivAt (q v) (field B (q v s)) s := ((hΦ _ hv).2 s (hsub hs')).2.1
  have sm (v : H) (hv : start w v ∈ U) (s) (hs' : s ∈ Ioo l b) :
      ContDiffAt ℝ ∞ B (q v s).2.1 :=
    hb.contDiffAt (ho.mem_nhds ((hΦ _ hv).2 s (hsub hs')).1)
  let f := fun x : H => (q (a⁻¹ • x) a).2.2
  refine ⟨f,?_,?_⟩
  · have hu : start w 0 ∈ U := mem_of_mem_nhds hU
    have eq := agree B (q := q 0) (p := fun _ => start w 0) ha.le (hΦ _ hu).1
      (fun t ht => solve 0 hu t (sub ht))
      (fun t _ => by simpa [field,start] using! hasDerivAt_const t (start w (0 : H)))
      (fun t ht => sm 0 hu t (sub ht))
    simp [f,eq,start]
  · have hinit : ContDiff ℝ ∞ (fun x : H => start w (a⁻¹ • x)) := by
      unfold start
      fun_prop
    have hnear : ∀ᶠ x : H in 𝓝 0, start w (a⁻¹ • x) ∈ interior U :=
      hinit.continuous.continuousAt (isOpen_interior.mem_nhds (by
        simpa using mem_interior_iff_mem_nhds.mpr hU))
    filter_upwards [hnear] with x hx
    let v := a⁻¹ • x
    have hv : start w v ∈ U := interior_subset hx
    have hd : ContDiffAt ℝ ∞ f x :=
      ((((hΦ _ hv).2 a (hsub ha')).2.2.comp x hinit.contDiffAt).snd.snd)
    refine ⟨hd,?_⟩
    have e : (fun t : ℝ => f (t • x)) =ᶠ[𝓝 1] (fun t => (q v (t*a)).2.2) := by
      have ht : ∀ᶠ t : ℝ in 𝓝 1, t*a ∈ Ioo l b :=
        (continuousAt_id.mul_const a) (isOpen_Ioo.mem_nhds (by simpa using ha'))
      have hu : ∀ᶠ t : ℝ in 𝓝 1, start w (t • v) ∈ U := by
        have hc : Continuous (fun t : ℝ => start w (t • v)) := by unfold start; fun_prop
        exact hc.continuousAt (by simpa using mem_interior_iff_mem_nhds.mp hx)
      filter_upwards [ht,hu] with t ht hu
      have sub' (s : ℝ) (h : s ∈ Icc 0 a) : t*s ∈ Ioo l b := by
        have hm := (convex_Ioo l b : Convex ℝ (Ioo l b)).mapsTo_lineMap h0' ht
        have hsa : s/a ∈ Icc (0:ℝ) 1 := ⟨div_nonneg h.1 ha.le,(div_le_one ha).mpr h.2⟩
        have eq : AffineMap.lineMap (0:ℝ) (t*a) (s/a) = t*s := by
          simp only [AffineMap.lineMap_apply,smul_eq_mul,vsub_eq_sub,vadd_eq_add,sub_zero,add_zero]
          field_simp
        exact eq ▸ hm hsa
      have he := agree B (q := q (t • v)) (p := fun s => scale t (q v (t*s))) ha.le
        (by unfold q; rw [mul_zero,(hΦ _ hu).1,(hΦ _ hv).1]; rfl)
        (fun s h => solve _ hu s (sub h))
        (fun s h => reparam B (solve v hv _ (sub' s h)))
        (fun s h => sm _ hu s (sub h))
      change (q (a⁻¹ • t • x) a).2.2 = _
      rw [smul_comm,show a⁻¹ • x = v from rfl,he]
      rfl
    have hu := positions B w h0' (q := q v) (v := v) (hΦ _ hv).1 (solve v hv) a ha'
    have pos : (q v a).2.1 = x := hu.2.trans (smul_inv_smul₀ ha.ne' x)
    have hl : HasDerivAt (fun t : ℝ => f (t • x)) (fderiv ℝ f x x) 1 := by
      have dx : HasFDerivAt f (fderiv ℝ f x) ((1 : ℝ) • x) := by
        rw [one_smul]
        exact (hd.differentiableAt (by simp)).hasFDerivAt
      simpa [Function.comp_def] using dx.comp_hasDerivAt 1 ((hasDerivAt_id' (1:ℝ)).smul_const x)
    have hr : HasDerivAt (fun t : ℝ => (q v (t*a)).2.2) (B x x (f x)) 1 := by
      have hq : HasDerivAt (q v) (field B (q v a)) (1*a) := by
        rw [one_mul]
        exact solve v hv a ha'
      have e' := ((ContinuousLinearMap.snd ℝ H Y).comp
        (ContinuousLinearMap.snd ℝ H (H × Y))).hasFDerivAt.comp_hasDerivAt 1
          (hq.scomp 1 ((hasDerivAt_id' (1:ℝ)).mul_const a))
      have mul : a • B x v (q v a).2.2 = B x x (f x) := by
        rw [← _root_.smul_apply,← map_smul, show a • v = x from smul_inv_smul₀ ha.ne' x]
      simpa [Function.comp_def,field,hu.1,pos,mul] using e'
    exact hl.unique (hr.congr_of_eventuallyEq e)

end IndexGeometry.GEO12.D0110Radial.Rays
namespace IndexGeometry.GEO12.D0110Radial.Rays
open Set Filter
open scoped ContDiff Topology
variable {H Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma radial_constant {f : H → Y}
    (hf : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ f x ∧ fderiv ℝ f x x = 0) :
    ∀ᶠ x in 𝓝 0, f x = f 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hf
  filter_upwards [Metric.ball_mem_nhds (0 : H) hr] with x hx
  let u := fun t : ℝ => f (t • x)
  have hu (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt u (fderiv ℝ f (t • x) x) t ∧ t • fderiv ℝ f (t • x) x = 0 := by
    obtain ⟨hd,hz⟩ := hs ((convex_ball (0:H) r).smul_mem_of_zero_mem (Metric.mem_ball_self hr) hx ht)
    refine ⟨?_,by rw [← map_smul]; exact hz⟩
    simpa [Function.comp_def,u] using
      hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).smul_const x)
  have hc : ContinuousOn u (Icc 0 1) := fun t ht => (hu t ht).1.continuousAt.continuousWithinAt
  obtain ⟨a,ha⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := u) (s := Ioo (0:ℝ) 1)
    (fun t ht => (hu t (Ioo_subset_Icc_self ht)).1.differentiableAt.differentiableWithinAt)
    (fun t ht => by
      obtain ⟨h,h'⟩ := hu t (Ioo_subset_Icc_self ht)
      rw [h.deriv]
      exact (smul_eq_zero.mp h').resolve_left ht.1.ne')
  have eq : EqOn u (fun _ => a) (Ioo 0 1) := fun _ ht => ha _ ht
  have ext := eq.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one])
  simpa [u] using (ext (right_mem_Icc.mpr zero_le_one)).trans
    (ext (left_mem_Icc.mpr zero_le_one)).symm

/-- Extension of a finite orthonormal family by parallel transport for a
variable metric. Compatibility is tested on pairs of smooth local sections. -/
theorem radial_orthonormal [FiniteDimensional ℝ H] [FiniteDimensional ℝ Y]
    {ι : Type} [Fintype ι] [DecidableEq ι] {D : Set H} (ho : IsOpen D) (h0 : (0 : H) ∈ D)
    (B : H → H →L[ℝ] Y →L[ℝ] Y) (hb : ContDiffOn ℝ ∞ B D)
    (metric : H → Y → Y → ℂ)
    (compatible : ∀ (x : H), x ∈ D → ∀ f g : H → Y,
      ContDiffAt ℝ ∞ f x → ContDiffAt ℝ ∞ g x →
      DifferentiableAt ℝ (fun t => metric t (f t) (g t)) x ∧
      ∀ v, fderiv ℝ (fun t => metric t (f t) (g t)) x v =
        metric x (fderiv ℝ f x v - B x v (f x)) (g x) +
        metric x (f x) (fderiv ℝ g x v - B x v (g x)))
    (zero_left : ∀ x ∈ D, ∀ v, metric x 0 v = 0)
    (zero_right : ∀ x ∈ D, ∀ v, metric x v 0 = 0)
    (w : ι → Y) (hw : ∀ i j, metric 0 (w i) (w j) = if i = j then 1 else 0) :
    ∃ f : ι → H → Y, (∀ i, f i 0 = w i) ∧ ∀ᶠ x in 𝓝 0, ∀ i,
      ContDiffAt ℝ ∞ (f i) x ∧ fderiv ℝ (f i) x x = B x x (f i x) ∧
      ∀ j, metric x (f i x) (f j x) = if i = j then 1 else 0 := by
  choose f hinit hf using fun i => radial_solution B (w i) ho h0 hb
  refine ⟨f,hinit,eventually_all.mpr fun i => ?_⟩
  refine ((hf i).mono fun x h => h.1).and (((hf i).mono fun x h => h.2).and ?_)
  apply eventually_all.mpr
  intro j
  have he : ∀ᶠ x in 𝓝 0, metric x (f i x) (f j x) = metric 0 (f i 0) (f j 0) := by
    apply radial_constant (f := fun z => metric z (f i z) (f j z))
    filter_upwards [ho.mem_nhds h0,hf i,hf j] with x hx hi hj
    obtain ⟨hd,e⟩ := compatible x hx (f i) (f j) hi.1 hj.1
    exact ⟨hd,by rw [e,hi.2,hj.2,sub_self,sub_self,zero_left x hx,zero_right x hx,add_zero]⟩
  simpa only [hinit,hw] using he

end IndexGeometry.GEO12.D0110Radial.Rays

namespace IndexGeometry.GEO12.D0110Radial
open Geometry Getzler Set Filter VectorField
open scoped _root_.Manifold Topology ContDiff
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

structure Patch (M : Manifold) (n : ℕ) where
  e : OpenPartialHomeomorph (X n) M
  mem : 0 ∈ e.source
  smooth : ContMDiffOn 𝓘(ℝ,X n) M.model ∞ e e.source
  inverse : ContMDiffOn M.model 𝓘(ℝ,X n) ∞ e.symm e.target

namespace Patch
variable {M : Manifold} {n : ℕ} (P : Patch M n) {z : X n} {U : Set M}
  {Y Z : TangentField M}

lemma diff : P.e.MDifferentiable 𝓘(ℝ,X n) M.model :=
  ⟨P.smooth.mdifferentiableOn (by simp), P.inverse.mdifferentiableOn (by simp)⟩

abbrev push (z : X n) : X n →L[ℝ] Tangent M (P.e z) :=
  mfderiv 𝓘(ℝ,X n) M.model P.e z

def axis (v : X n) : TangentField M :=
  mpullback M.model 𝓘(ℝ,X n) P.e.symm (fun _ => v)

def back (Y : TangentField M) (z : X n) : X n :=
  mpullback 𝓘(ℝ,X n) M.model P.e Y z

lemma axis_eq (hz : z ∈ P.e.source) (v : X n) : P.axis v (P.e z) = P.push z v := by
  have hi : (mfderiv M.model 𝓘(ℝ,X n) P.e.symm (P.e z)).IsInvertible :=
    ⟨P.diff.symm.mfderiv (P.e.map_source hz),rfl⟩
  exact hi.inverse_apply_eq.mpr ((P.diff.mfderiv hz).symm_apply_apply v).symm

lemma back_eq (hz : z ∈ P.e.source) (Y : TangentField M) :
    P.push z (P.back Y z) = Y (P.e z) := by
  have hi : (P.push z).IsInvertible := ⟨P.diff.mfderiv hz,rfl⟩
  exact (hi.inverse_apply_eq.mp (show (P.push z).inverse (Y (P.e z)) = P.back Y z from rfl)).symm

lemma back_axis (hz : z ∈ P.e.source) (v : X n) : P.back (P.axis v) z = v :=
  (P.diff.mfderiv hz).injective ((P.back_eq hz _).trans (P.axis_eq hz v))

lemma axis_smooth (v : X n) : VectorFieldOn M P.e.target (P.axis v) := by
  intro y hy
  have hc : ContMDiffAt 𝓘(ℝ,X n) (𝓘(ℝ,X n)).tangent ∞
      (fun x => (⟨x,v⟩ : TangentBundle 𝓘(ℝ,X n) (X n))) (P.e.symm y) := by
    apply (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ,X n)) (n := ∞)).contMDiffAt.comp (P.e.symm y) (I := 𝓘(ℝ,X n)) (f := fun x : X n => (show ModelProd (X n) (X n) from (x,v)))
    convert! (contMDiffAt_id (I := 𝓘(ℝ,X n)) (x := P.e.symm y) (n := ∞)).prodMk (contMDiffAt_const (I' := 𝓘(ℝ,X n)) (c := v))
    all_goals rw [chartedSpaceSelf_prod] ; rfl
  exact (ContMDiffAt.mpullback_vectorField_preimage (V := fun _ => v) hc
    (P.inverse.contMDiffAt (P.e.open_target.mem_nhds hy))
    ⟨P.diff.symm.mfderiv hy,rfl⟩ (by simp)).contMDiffWithinAt

lemma back_smooth (hz : z ∈ P.e.source) (ho : IsOpen U) (hu : P.e z ∈ U)
    (hy : VectorFieldOn M U Y) : ContDiffAt ℝ ∞ (P.back Y) z := by
  have ht := ContMDiffAt.mpullback_vectorField_preimage (V := Y)
    (hy.contMDiffAt (ho.mem_nhds hu)) (P.smooth.contMDiffAt (P.e.open_source.mem_nhds hz))
    ⟨P.diff.mfderiv hz,rfl⟩ (m := ∞) (by simp)
  exact contMDiffAt_iff_contDiffAt.mp
    ((contMDiff_snd_tangentBundle_modelSpace (X n) 𝓘(ℝ,X n) (n := ∞)).contMDiffAt.comp z ht)

lemma back_bracket (hz : z ∈ P.e.source) (ho : IsOpen U) (hu : P.e z ∈ U)
    (hy : VectorFieldOn M U Y) (hw : VectorFieldOn M U Z) :
    P.back (bracket Y Z) z =
      fderiv ℝ (P.back Z) z (P.back Y z) - fderiv ℝ (P.back Y) z (P.back Z z) := by
  have : IsManifold M.model (minSmoothness ℝ 2) M := M.regular.of_le (by simp)
  have eq := mpullback_mlieBracket (V := Y) (W := Z)
    ((hy.contMDiffAt (ho.mem_nhds hu)).mdifferentiableAt (by simp))
    ((hw.contMDiffAt (ho.mem_nhds hu)).mdifferentiableAt (by simp))
    (P.smooth.contMDiffAt (P.e.open_source.mem_nhds hz)) (by simp)
  rw [mlieBracket,mlieBracketWithin_eq_lieBracketWithin,
    lieBracketWithin_univ] at eq
  exact eq

lemma axis_bracket (hz : z ∈ P.e.source) (u v : X n) :
    bracket (P.axis u) (P.axis v) (P.e z) = 0 := by
  have he (w : X n) : P.back (P.axis w) =ᶠ[𝓝 z] (fun _ => w) :=
    eventuallyEq_of_mem (P.e.open_source.mem_nhds hz) fun _ hx => P.back_axis hx w
  rw [← P.back_eq hz (bracket (P.axis u) (P.axis v)), P.back_bracket hz P.e.open_target (P.e.map_source hz)
    (P.axis_smooth u) (P.axis_smooth v), (he v).fderiv_eq,(he u).fderiv_eq]
  simp

lemma origin : P.e 0 ∈ P.e.target := P.e.map_source P.mem

lemma near (ho : IsOpen U) (hx : P.e 0 ∈ U) :
    ∀ᶠ z in 𝓝 0, z ∈ P.e.source ∧ P.e z ∈ U :=
  (P.e.open_source.eventually_mem P.mem).and
    ((P.e.continuousAt P.mem).eventually (ho.eventually_mem hx))

lemma preimage_open (ho : IsOpen U) : IsOpen (P.e.source ∩ P.e ⁻¹' U) :=
  P.e.isOpen_inter_preimage ho

lemma pull_scalar {K : Type} [RCLike K] {u : M → K}
    (hz : z ∈ P.e.source) (ho : IsOpen U) (hu : P.e z ∈ U) (hf : ScalarOn M U u) :
    ContDiffAt ℝ ∞ (u ∘ P.e) z :=
  contMDiffAt_iff_contDiffAt.mp ((hf.contMDiffAt (ho.mem_nhds hu)).comp z
    (P.smooth.contMDiffAt (P.e.open_source.mem_nhds hz)))

lemma pull_deriv {K : Type} [RCLike K] {u : M → K}
    (hz : z ∈ P.e.source) (ho : IsOpen U) (hu : P.e z ∈ U) (hf : ScalarOn M U u) (v : X n) :
    fderiv ℝ (u ∘ P.e) z v = @id K (mfderiv M.model 𝓘(ℝ,K) u (P.e z) (P.push z v)) := by
  have e := mfderiv_comp z ((hf.contMDiffAt (ho.mem_nhds hu)).mdifferentiableAt (by simp))
    (P.diff.mdifferentiableAt hz)
  rw [mfderiv_eq_fderiv] at e
  exact congrArg (fun L : X n →L[ℝ] K => L v) e

lemma return_deriv {K : Type} [RCLike K] {u : X n → K}
    (hz : z ∈ P.e.source) (hf : ContDiffAt ℝ ∞ u z) (v : X n) :
    @id K (mfderiv M.model 𝓘(ℝ,K) (u ∘ P.e.symm) (P.e z) (P.push z v)) =
      fderiv ℝ u z v := by
  have h : ContMDiffAt 𝓘(ℝ,X n) 𝓘(ℝ,K) ∞ u (P.e.symm (P.e z)) := by
    rw [P.e.left_inv hz]
    exact contMDiffAt_iff_contDiffAt.mpr hf
  have e := mfderiv_comp z
    ((h.comp _ (P.inverse.contMDiffAt (P.e.open_target.mem_nhds
      (P.e.map_source hz)))).mdifferentiableAt (by simp)) (P.diff.mdifferentiableAt hz)
  have eq : (u ∘ P.e.symm) ∘ P.e =ᶠ[𝓝 z] u :=
    eventuallyEq_of_mem (P.e.open_source.mem_nhds hz) fun _ hx => congrArg u (P.e.left_inv hx)
  rw [mfderiv_eq_fderiv, eq.fderiv_eq] at e
  exact congrArg (fun L : X n →L[ℝ] K => L v) e.symm

lemma coefficients_smooth {W : SmoothBundle M ℂ} {s : Sec W} (a : M)
    (hz : z ∈ P.e.source) (ho : IsOpen U) (hu : P.e z ∈ U)
    (ha : P.e z ∈ W.patch a) (hs : W.SectionOn U s) :
    ContDiffAt ℝ ∞ (fun t => W.coord a (P.e t) (s (P.e t))) z :=
  contDiffAt_pi.mpr fun i => P.pull_scalar hz (ho.inter (W.opened a)) ⟨hu,ha⟩ (hs a i)

lemma compat {W : SmoothBundle M ℂ} {D : W.Connection} {h : W.Metric}
    (hc : Spin.Unitary h D) (ho : IsOpen U) {s t : Sec W}
    (hs : W.SectionOn U s) (ht : W.SectionOn U t)
    (hz : z ∈ P.e.source) (hu : P.e z ∈ U) (v : X n) :
    fderiv ℝ (fun x => h.h (P.e x) (s (P.e x)) (t (P.e x))) z v =
    h.h (P.e z) (covD D s (P.e z) (P.push z v)) (t (P.e z)) +
    h.h (P.e z) (s (P.e z)) (covD D t (P.e z) (P.push z v)) :=
  (P.pull_deriv hz ho hu (h.smooth U ho s t hs ht) v).trans
    (hc U ho s t hs ht _ hu _)

lemma expand (v : X n) : ∑ i, v i • (Pi.single i 1 : X n) = v := by
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

lemma push_expand (z v : X n) :
    ∑ i, v i • P.push z (Pi.single i 1) = P.push z v := by
  simp only [← map_smul,← map_sum,expand]

end Patch

variable {M : Manifold} {W : SmoothBundle M ℂ} {n : ℕ}
  {h : W.Metric} {D : W.Connection} {P : Patch M n}
open scoped Matrix Matrix.Norms.Elementwise

structure BundleFrame (P : Patch M n) (h : W.Metric) where
  U : Set M
  opened : IsOpen U
  center : P.e 0 ∈ U
  sub : U ⊆ P.e.target
  s : Fin W.rank → Sec W
  smooth : ∀ i, W.SectionOn U (s i)
  F : ∀ x, W.fiber x ≃ₗ[ℂ] (Fin W.rank → ℂ)
  eval : ∀ y ∈ U, ∀ v i, F y v i = h.h y v (s i y)
  column : ∀ y ∈ U, ∀ i, F y (s i y) = Pi.single i 1
  unitary : ∀ y ∈ U, ∀ v w, h.h y v w = ∑ i, F y v i * star (F y w i)

namespace BundleFrame

variable (B : BundleFrame P h) {z : X n} {U : Set M}

def read (s : Sec W) (z : X n) := B.F (P.e z) (s (P.e z))

def coeff (D : W.Connection) (i : Fin n) (z : X n) : Coef W.rank :=
  Matrix.of fun j k => B.F (P.e z)
    (covD D (B.s k) (P.e z) (P.push z (Pi.single i 1))) j

lemma h_eval {y : M} (hy : y ∈ B.U) (v : W.fiber y) (k : Fin W.rank) :
    h.h y (B.s k y) v = star (B.F y v k) := by
  rw [B.eval y hy,h.hermitian]

lemma gram {y : M} (hy : y ∈ B.U) (i j : Fin W.rank) :
    h.h y (B.s i y) (B.s j y) = if j = i then 1 else 0 := by
  rw [← B.eval y hy, B.column y hy,Pi.single_apply]

lemma read_smooth (hz : z ∈ P.e.source) (hb : P.e z ∈ B.U)
    (ho : IsOpen U) (hu : P.e z ∈ U) {s : Sec W} (hs : W.SectionOn U s) :
    ContDiffAt ℝ ∞ (B.read s) z := by
  apply contDiffAt_pi.mpr
  intro i
  have e : (fun t => B.read s t i) =ᶠ[𝓝 z] fun t => h.h (P.e t) (s (P.e t)) (B.s i (P.e t)) :=
    ((P.e.continuousAt hz).eventually (B.opened.eventually_mem hb)).mono fun t ht =>
      B.eval _ ht _ _
  have H : W.SectionOn (U ∩ B.U) s :=
    fun a k => (hs a k).mono fun _ h => ⟨h.1.1,h.2⟩
  have K : W.SectionOn (U ∩ B.U) (B.s i) :=
    fun a k => (B.smooth i a k).mono fun _ h => ⟨h.1.2,h.2⟩
  exact (P.pull_scalar hz (ho.inter B.opened) ⟨hu,hb⟩
    (h.smooth _ (ho.inter B.opened) _ _ H K)).congr_of_eventuallyEq e

lemma coeff_smooth (D : W.Connection) (i : Fin n) :
    ContDiffAt ℝ ∞ (B.coeff D i) 0 := by
  have H (k : Fin W.rank) := B.read_smooth P.mem B.center B.opened B.center
    (D.smooth _ B.opened _ (P.axis (Pi.single i 1)) (B.smooth k)
      ((P.axis_smooth _).mono B.sub))
  let L : (Fin W.rank → Fin W.rank → ℂ) →L[ℝ] Coef W.rank :=
    LinearMap.toContinuousLinearMap { toFun := Matrix.of, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply L.contDiff.contDiffAt.comp 0 (f := fun z j k => B.coeff D i z j k)
  apply contDiffAt_pi.mpr
  intro j
  apply contDiffAt_pi.mpr
  intro k
  apply (contDiffAt_pi.mp (H k) j).congr_of_eventuallyEq
  filter_upwards [P.e.open_source.mem_nhds P.mem] with z hz
  simp only [read,coeff,Matrix.of_apply,P.axis_eq hz,covD]

lemma skew (hc : Spin.Unitary h D) (hz : z ∈ P.e.source) (hb : P.e z ∈ B.U)
    (i : Fin n) : (B.coeff D i z)ᴴ = - B.coeff D i z := by
  ext j k
  have e := P.compat hc B.opened (B.smooth k) (B.smooth j) hz hb (Pi.single i 1)
  have eq : (fun x => h.h (P.e x) (B.s k (P.e x)) (B.s j (P.e x))) =ᶠ[𝓝 z]
      (fun _ => if j = k then 1 else 0) :=
    ((P.e.continuousAt hz).eventually (B.opened.eventually_mem hb)).mono fun _ hy => B.gram hy _ _
  rw [eq.fderiv_eq, fderiv_fun_const,Pi.zero_apply,_root_.zero_apply,
    ← B.eval _ hb, B.h_eval hb] at e
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e.symm)

lemma coordinate (hc : Spin.Unitary h D) (hz : z ∈ P.e.source) (hb : P.e z ∈ B.U)
    (ho : IsOpen U) (hu : P.e z ∈ U) {s : Sec W} (hs : W.SectionOn U s) (i : Fin n) :
    B.F (P.e z) (covD D s (P.e z) (P.push z (Pi.single i 1))) =
      pd i (B.read s) z + (B.coeff D i z).mulVec (B.read s z) := by
  have H : W.SectionOn (U ∩ B.U) s :=
    fun a k => (hs a k).mono fun _ h => ⟨h.1.1,h.2⟩
  have K (j) : W.SectionOn (U ∩ B.U) (B.s j) :=
    fun a k => (B.smooth j a k).mono fun _ h => ⟨h.1.2,h.2⟩
  funext j
  have e := P.compat hc (ho.inter B.opened) H (K j) hz ⟨hu,hb⟩ (Pi.single i 1)
  have eq : (fun t => B.read s t j) =ᶠ[𝓝 z] fun t => h.h (P.e t) (s (P.e t)) (B.s j (P.e t)) :=
    ((P.e.continuousAt hz).eventually (B.opened.eventually_mem hb)).mono fun t ht =>
      B.eval _ ht _ _
  rw [← eq.fderiv_eq,fderiv_apply ((B.read_smooth hz hb ho hu hs).differentiableAt
    (by simp)),ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    ← B.eval _ hb,B.unitary _ hb] at e
  have he (k) : star (B.F (P.e z) (covD D (B.s j) (P.e z)
      (P.push z (Pi.single i 1))) k) = -B.coeff D i z j k :=
    congrArg (fun C : Coef W.rank => C j k) (B.skew hc hz hb i)
  rw [Pi.add_apply,pd,e,Matrix.mulVec,dotProduct]
  simp only [he,mul_neg,Finset.sum_neg_distrib,read]
  simp [mul_comm]

def Radial (D : W.Connection) : Prop :=
  ∀ᶠ z in 𝓝 0, ∀ k, covD D (B.s k) (P.e z) (P.push z z) = 0

lemma radial_coeff (hr : B.Radial D) :
    ∀ᶠ z in 𝓝 0, ∑ i, z i • B.coeff D i z = 0 := by
  filter_upwards [hr] with z hz
  apply Matrix.ext
  intro j k
  have e := congrArg (fun v => B.F (P.e z) (covD D (B.s k) (P.e z) v) j) (P.push_expand z z)
  simp only [hz k,map_zero,Pi.zero_apply] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply,coeff,Matrix.of_apply]
  have sm (c : ℝ) (v : RestrictScalars ℝ ℂ (W.fiber (P.e z))) :
      B.F (P.e z) (c • v) = (c : ℂ) • B.F (P.e z) v :=
    map_smul (B.F (P.e z)) (c : ℂ) (@id (W.fiber (P.e z)) v)
  simpa only [covD,map_sum,map_smul,sm,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Complex.real_smul,Matrix.zero_apply] using e

lemma radial_pair (hc : Spin.Unitary h D)
    (ho : IsOpen U) (hu : P.e 0 ∈ U) {s t : Sec W}
    (hs : W.SectionOn U s) (ht : W.SectionOn U t)
    (hr : ∀ᶠ z in 𝓝 0, covD D s (P.e z) (P.push z z) = 0)
    (hr' : ∀ᶠ z in 𝓝 0, covD D t (P.e z) (P.push z z) = 0) :
    ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ (fun z => h.h (P.e z) (s (P.e z)) (t (P.e z))) x ∧
      fderiv ℝ (fun z => h.h (P.e z) (s (P.e z)) (t (P.e z))) x x = 0 := by
  have zero (y : M) (v : W.fiber y) : h.h y 0 v = 0 := by simpa using h.linear y 0 v v
  filter_upwards [P.near ho hu,hr,hr'] with x hx h1 h2
  refine ⟨(P.pull_scalar hx.1 ho hx.2 (h.smooth U ho _ _ hs ht)).differentiableAt (by simp),?_⟩
  rw [P.compat hc ho hs ht hx.1 hx.2,h1,h2,zero,h.hermitian,zero,star_zero,add_zero]

end BundleFrame

lemma adjoint_unitary (h : W.Metric) {y : M} (b : Module.Basis (Fin W.rank) ℂ (W.fiber y))
    (hb : ∀ u v, h.h y u v = ∑ i, b.equivFun u i * star (b.equivFun v i))
    (v : W.fiber y) (i : Fin W.rank) :
    b.equivFun v i = h.h y v (b i) := by
  rw [hb]
  simp [Module.Basis.equivFun_self]

lemma unitary_of_tests {h : W.Metric} {D : W.Connection}
    (tests : ∀ U, IsOpen U → ∀ s t, W.SectionOn U s → W.SectionOn U t →
      ∀ y ∈ U, ∀ (L : ℂ →L[ℝ] ℝ) (v : Tangent M y),
      d (fun x => L (h.h x (s x) (t x))) y v =
        L (h.h y (covD D s y v) (t y)) + L (h.h y (s y) (covD D t y v))) :
    Spin.Unitary h D := by
  intro U ho s t hs ht y hy v
  have e (L : ℂ →L[ℝ] ℝ) :
      L (Spin.diff (fun x => h.h x (s x) (t x)) y v) =
        L (h.h y (covD D s y v) (t y) + h.h y (s y) (covD D t y v)) := by
    rw [map_add,← tests U ho s t hs ht y hy]
    have he := mfderiv_comp y (L.differentiableAt.mdifferentiableAt)
      (((h.smooth U ho s t hs ht).contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,L.fderiv] at he
    exact congrArg (fun T : Tangent M y →L[ℝ] ℝ => T v) he.symm
  exact Complex.ext (e Complex.reCLM) (e Complex.imCLM)

lemma unitary_local (hc : Integration.Compatible D h) : Spin.Unitary h D :=
  unitary_of_tests fun _ ho _ _ hs ht _ hx => ParallelFrames.localCompatible hc ho hx hs ht

namespace Patch
open ParallelFrames
variable (P : Patch M n)

def array (D : W.Connection) (a : M) (z : X n) : Arr n W.rank :=
  fun i j k => entry D a (P.axis (Pi.single i 1)) j k (P.e z)

lemma array_smooth (D : W.Connection) (a : M) :
    ContDiffOn ℝ ∞ (P.array D a) (P.e.source ∩ P.e ⁻¹' W.patch a) := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  apply contDiffOn_pi.mpr
  intro k z hz
  have e := entrySmooth D (P.e.open_target.inter (W.opened a))
    (show P.e.target ∩ W.patch a ⊆ W.patch a from inter_subset_right)
    ((P.axis_smooth (Pi.single i 1)).mono inter_subset_left) j k
  exact (P.pull_scalar hz.1 (P.e.open_target.inter (W.opened a))
    ⟨P.e.map_source hz.1,hz.2⟩ e).contDiffWithinAt

lemma array_apply (D : W.Connection) (a : M) {z : X n} (hz : z ∈ P.e.source)
    (v : X n) (w : CY W.rank) (k : Fin W.rank) :
    fieldMap (P.array D a z) v w k = -∑ l, w l * coeff D a (P.e z) (P.push z v) k l := by
  change op (P.array D a z) v w k = _
  rw [op_apply]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have sm (c : ℝ) (u : RestrictScalars ℝ ℂ (W.fiber (P.e z))) :
      W.coord a (P.e z) (c • u) = (c : ℂ) • W.coord a (P.e z) u :=
    map_smul (W.coord a (P.e z)) (c : ℂ) (@id (W.fiber (P.e z)) u)
  rw [← P.push_expand z v]
  simp only [array,entry,coeff,covD,P.axis_eq hz,map_sum,map_smul,sm,Pi.smul_apply,
    Finset.sum_apply,smul_eq_mul,Complex.real_smul,Finset.mul_sum,mul_left_comm]

lemma extend_radially (D : W.Connection) (w : W.fiber (P.e 0)) :
    ∃ (s : Sec W) (U : Set M), IsOpen U ∧ P.e 0 ∈ U ∧ W.SectionOn U s ∧ s (P.e 0) = w ∧
      ∀ᶠ z in 𝓝 0, covD D s (P.e z) (P.push z z) = 0 := by
  let a := P.e 0
  have hfield : ContDiffOn ℝ ∞ (fieldMap ∘ P.array D a) (P.e.source ∩ P.e ⁻¹' W.patch a) := by
    refine contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun u =>
      contDiffOn_pi.mpr fun k => ?_
    have ha := P.array_smooth D a
    change ContDiffOn ℝ ∞ (fun z => -(∑ i, v i • ∑ l, u l * P.array D a z i k l)) _
    apply ContDiffOn.neg
    refine ContDiffOn.sum fun i _ => (contDiffOn_const (c := v i)).smul ?_
    refine ContDiffOn.sum fun l _ => (contDiffOn_const (c := u l)).mul ?_
    exact contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp ha i) k) l
  obtain ⟨f,hf,hsol⟩ := Rays.radial_solution (fieldMap ∘ P.array D a)
    (W.coord a a w) (P.preimage_open (W.opened a)) ⟨P.mem,W.covers a⟩
      hfield
  obtain ⟨O,hs,ho,h0⟩ := mem_nhds_iff.mp hsol
  let U := (P.e.target ∩ P.e.symm ⁻¹' O) ∩ W.patch a
  have hu : IsOpen U := (P.e.symm.isOpen_inter_preimage ho).inter (W.opened a)
  have ha : P.e 0 ∈ U := ⟨⟨P.origin,show P.e.symm (P.e 0) ∈ O by rwa [P.e.left_inv P.mem]⟩,
    W.covers a⟩
  let g := fun i => (fun z => f z i) ∘ P.e.symm
  have hg (i) : ScalarOn M U (g i) := by
    apply ContMDiffOn.comp (t := O) _ (P.inverse.mono (fun _ hx => hx.1.1)) (fun _ hx => hx.1.2)
    exact contMDiffOn_iff_contDiffOn.mpr fun z hz =>
      (contDiffAt_pi.mp (hs hz).1 i).contDiffWithinAt
  obtain ⟨sm,eq⟩ := covAssemble D hu (show U ⊆ W.patch a from inter_subset_right) g hg
  refine ⟨assemble W a g,U,hu,ha,sm,?_,?_⟩
  · apply (W.coord a (P.e 0)).injective
    funext i
    rw [assemble_coord]
    simp only [g,Function.comp_apply,P.e.left_inv P.mem,hf,a]
  · filter_upwards [P.near hu ha,hsol] with z hz hd
    apply (W.coord a (P.e z)).injective
    funext i
    rw [eq _ hz.2,map_zero,Pi.zero_apply]
    simp only [g,Function.comp_apply,P.e.left_inv hz.1]
    have e := congrFun hd.2 i
    rw [Function.comp_apply,P.array_apply D a hz.1] at e
    erw [P.return_deriv hz.1 (contDiffAt_pi.mp hd.1 i) z,
      fderiv_apply (hd.1.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply,e,neg_add_cancel]

theorem radial_frame (hc : Integration.Compatible D h) :
    ∃ B : BundleFrame P h, B.Radial D := by
  classical
  obtain ⟨w,hw⟩ := (fiberFrames h (P.e 0)).1
  choose s U ho hu hs he hr using fun k => P.extend_radially D (w k)
  let O := ⋂ k, U k
  have hopen : IsOpen O := isOpen_iInter_of_finite ho
  have h0 : P.e 0 ∈ O := mem_iInter.mpr hu
  have hsm (k) : W.SectionOn O (s k) :=
    fun a i => (hs k a i).mono fun _ hx => ⟨mem_iInter.mp hx.1 k,hx.2⟩
  have hor : ∀ᶠ z in 𝓝 0, ∀ i j, h.h (P.e z) (s i (P.e z)) (s j (P.e z)) =
      if i = j then 1 else 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hh := Rays.radial_constant (f := fun z => h.h (P.e z) (s i (P.e z)) (s j (P.e z)))
      (BundleFrame.radial_pair (unitary_local hc) hopen h0 (hsm i) (hsm j) (hr i) (hr j))
    simpa only [he,hw] using hh
  obtain ⟨V,hv,hvo,hv0⟩ := mem_nhds_iff.mp hor
  let R := (P.e.target ∩ P.e.symm ⁻¹' V) ∩ O
  have ro : IsOpen R := (P.e.symm.isOpen_inter_preimage hvo).inter hopen
  have r0 : P.e 0 ∈ R :=
    ⟨⟨P.origin,show P.e.symm (P.e 0) ∈ V by rwa [P.e.left_inv P.mem]⟩,h0⟩
  have ortho (y : M) (hy : y ∈ R) (i j) :
      h.h y (s i y) (s j y) = if i = j then 1 else 0 := by
    have hh := hv hy.1.2 i j
    rw [P.e.right_inv hy.1.1] at hh
    exact hh
  choose b hb using fun y (hy : y ∈ R) => (fiberFrames h y).2 (fun k => s k y) (ortho y hy)
  let F := fun y => if hy : y ∈ R then (b y hy).equivFun else W.coord y y
  have un (y : M) (hy : y ∈ R) := unitary_coordinates h y (b y hy)
    (fun i j => by rw [hb,hb,ortho y hy])
  refine ⟨{ U := R, opened := ro, center := r0, sub := fun _ hx => hx.1.1
            s := s, smooth := fun k a i => (hsm k a i).mono fun _ hx => ⟨hx.1.2,hx.2⟩
            F := F, eval := ?_, column := ?_, unitary := ?_ },?_⟩
  · intro y hy v i
    simp only [F,dite_eq_left hy,adjoint_unitary h _ (un y hy),hb]
  · intro y hy i
    simp only [F,dite_eq_left hy,← hb y hy i]
    funext j
    simp [Module.Basis.equivFun_self,Pi.single_apply,eq_comm]
  · intro y hy
    simpa only [F,dite_eq_left hy] using un y hy
  · exact eventually_all.mpr hr
end Patch

open C0504.Direct.Local Forms Transport.Native

variable {A : ComplexAtlas M} {g : RiemannianMetric M}

def Based (P : Patch M (2*A.n)) (E : Adapted A g) : Prop :=
  ∀ i, P.push 0 (Pi.single (finCongr A.dimension i) 1) = E.b (P.e 0) i

section Rule

variable {P : Patch M (2*A.n)} {E : Adapted A g} {S : Type} {r : ℕ}

/-- Transfer a connection to the original extensions used in the curvature
definition by pulling back their vector arguments. -/
def chartRuleOfFrame (hb : Based P E)
    (C : Fin (2*A.n) → X (2*A.n) → Coef r)
    (op : TangentField M → S → S) (read : S → X (2*A.n) → V r)
    (N : S → X (2*A.n) → X (2*A.n) →L[ℝ] V r)
    (s : S) (reg : S → Prop)
    (h0 : ∀ i, C i 0 = 0)
    (hs : reg s)
    (hop : ∀ Y : TangentField M, ∀ O, IsOpen O → P.e 0 ∈ O →
      VectorFieldOn M O Y → reg (op Y s))
    (smooth : ∀ t, reg t → ContDiffAt ℝ ∞ (read t) 0)
    (act : ∀ t, reg t → ∀ i,
      (fun z => N t z (Pi.single i 1)) =ᶠ[𝓝 0] nablaCoord C i (read t))
    (eval : ∀ t, reg t → ∀ Y, ∀ᶠ z in 𝓝 0, read (op Y t) z = N t z (P.back Y z)) :
    ChartRule E (P.e 0) C op read s := by
  let x := P.e 0
  let O := (extChartAt M.model x).source
  have ho : IsOpen O := isOpen_extChartAt_source _
  have hx : P.e 0 ∈ O := mem_extChartAt_source x
  let Y := fun i => direction E x i
  have hy (i) : VectorFieldOn M O (Y i) := extend_smooth x _
  have init (i) : P.back (Y i) 0 = Pi.single (finCongr A.dimension i) 1 := by
    apply (P.diff.mfderiv P.mem).injective
    exact (P.back_eq P.mem _).trans ((extend_self x _).trans (hb i).symm)
  refine {
    Y := fun i => P.back (Y i)
    smoothY := fun i => (P.back_smooth P.mem ho hx (hy i)).differentiableAt (by simp)
    initial := init
    N := N s
    smoothN := ?_
    smooth := smooth s hs
    coordinate := act s hs
    moving := fun i => eval s hs (Y i)
    center := ?_
    bracket_at := ?_ }
  · suffices H : ContDiffAt ℝ ∞ (N s) 0 from H.differentiableAt (by simp)
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro v
    have e : (fun z => N s z v) =ᶠ[𝓝 0] read (op (P.axis v) s) := by
      filter_upwards [P.e.open_source.mem_nhds P.mem,eval s hs (P.axis v)] with z hz hev
      rw [hev,P.back_axis hz]
    exact ((smooth _ (hop _ _ P.e.open_target P.origin (P.axis_smooth v))).congr_of_eventuallyEq
      e).contDiffWithinAt
  · intro i j
    have e := (act _ (hop _ O ho hx (hy j)) (finCongr A.dimension i)).self_of_nhds
    rw [nablaCoord,h0,Matrix.zero_mulVec,add_zero] at e
    exact (eval _ (hop _ O ho hx (hy j)) (Y i)).self_of_nhds.trans ((congrArg (N (op (Y j) s) 0) (init i)).trans e)
  · intro i j
    rw [(eval _ hs _).self_of_nhds,P.back_bracket P.mem ho hx (hy i) (hy j)]
    rw [init,init]
    rfl

def BundleFrame.deriv (B : BundleFrame P h) (D : W.Connection) (s : Sec W) (z : X (2*A.n)) :
    X (2*A.n) →L[ℝ] V W.rank :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => B.F (P.e z) (covD D s (P.e z) (P.push z v))
    map_add' := by intros; simp [covD]
    map_smul' := by
      intro c v
      simp only [covD,map_smul,RingHom.id_apply]
      exact (map_smul (B.F (P.e z)) (c : ℂ) (covD D s (P.e z) (P.push z v))).trans
        (by ext; simp [Complex.real_smul,covD]) }

def BundleFrame.chartRule (B : BundleFrame P h) (hr : B.Radial D)
    (hc : Spin.Unitary h D) (hb : Based P E)
    {s : Sec W} {U : Set M} (ho : IsOpen U) (hx : P.e 0 ∈ U) (hs : W.SectionOn U s) :
    ChartRule E (P.e 0) (B.coeff D) (bundleNabla D) B.read s := by
  let reg := fun t : Sec W => ∃ O : Set M, IsOpen O ∧ P.e 0 ∈ O ∧ W.SectionOn O t
  refine chartRuleOfFrame hb _ _ _ (B.deriv D) _ reg
    (radial_center (B.coeff_smooth D) (B.radial_coeff hr)) ⟨U,ho,hx,hs⟩ ?_ ?_ ?_ ?_
  · intro Y O hO hm hY
    exact ⟨U ∩ O,ho.inter hO,⟨hx,hm⟩,D.smooth _ (ho.inter hO) s Y
      (fun a i => (hs a i).mono fun _ hy => ⟨hy.1.1,hy.2⟩) (hY.mono inter_subset_right)⟩
  · rintro t ⟨O,hO,hm,ht⟩
    exact B.read_smooth P.mem B.center hO hm ht
  · rintro t ⟨O,hO,hm,ht⟩ i
    filter_upwards [P.near B.opened B.center,P.near hO hm] with z hz hu
    exact B.coordinate hc hz.1 hz.2 hO hu.2 ht i
  · intro t _ Y
    filter_upwards [P.e.open_source.mem_nhds P.mem] with z hz
    change B.F _ (covD D t (P.e z) (Y (P.e z))) =
      B.F _ (covD D t (P.e z) (P.push z (P.back Y z)))
    rw [P.back_eq hz]
end Rule
end IndexGeometry.GEO12.D0110Radial

namespace IndexGeometry.GEO12.D0110Radial
open Geometry Getzler Set Filter Heat.Radial.C0303 Forms C0504.Direct.Local
open scoped _root_.Manifold Topology ContDiff
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {W : SmoothBundle M ℂ} {n : ℕ}
  {g : RiemannianMetric M} {A : ComplexAtlas M}

namespace Patch

def IsNormal (P : Patch M n) (g : RiemannianMetric M) : Prop :=
  ∀ z ∈ P.e.source, ∃ c : ℝ → M, geodesic g c Geometry.unitInterval ∧
    ∀ t ∈ Geometry.unitInterval, t • z ∈ P.e.source → P.e (t • z) = c t

def initialMap (E : Adapted A g) (x : M) : X (2*A.n) ≃L[ℝ] Model M :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finCongr A.dimension)).toContinuousLinearEquiv.trans
    (frameMap (E.b x))

lemma initialMap_axis (E : Adapted A g) (x : M) (i : Fin M.dim) :
    initialMap E x (Pi.single (finCongr A.dimension i) 1) = (show Model M from E.b x i) := by
  have eq : (LinearEquiv.funCongrLeft ℝ ℝ (finCongr A.dimension))
      (Pi.single (finCongr A.dimension i) 1) = Pi.single i 1 := by
    funext j
    change (Pi.single (finCongr A.dimension i) 1 : X (2*A.n)) (finCongr A.dimension j) = _
    simp [Pi.single_apply]
  change frameMap (E.b x) ((LinearEquiv.funCongrLeft ℝ ℝ (finCongr A.dimension))
    (Pi.single (finCongr A.dimension i) 1)) = _
  rw [eq]
  change (E.b x).equivFun.symm (Pi.single i 1) = _
  simp [Module.Basis.equivFun_symm_apply,Pi.single_apply,ite_smul]

theorem normal_from_data (L : Heat.Data W) (E : Adapted A L.g) (x : M) :
    ∃ P : Patch M (2*A.n), P.e 0 = x ∧ Based P E ∧ P.IsNormal L.g := by
  obtain ⟨ρ,⟨N⟩⟩ := Heat.Radial.normal_exists L
  let R := initialMap E x
  let e := R.toHomeomorph.toOpenPartialHomeomorph.trans (N.e x)
  have src (z) : z ∈ e.source ↔ R z ∈ (N.e x).source := and_iff_right trivial
  have h0 : 0 ∈ e.source := (src 0).mpr (by rw [map_zero]; exact zero_mem N x)
  have hf : ContMDiffOn 𝓘(ℝ,X (2*A.n)) M.model ∞ e e.source := by
    exact (N.smooth x).comp (contMDiffOn_iff_contDiffOn.mpr R.contDiff.contDiffOn)
      (fun z hz => (src z).mp hz)
  have hi : ContMDiffOn M.model 𝓘(ℝ,X (2*A.n)) ∞ e.symm e.target := by
    exact (contMDiffOn_iff_contDiffOn.mpr (R.symm.contDiff.contDiffOn (s := univ))).comp
      ((N.inverse x).mono (show e.target ⊆ (N.e x).target from fun _ hy => hy.1))
      (fun _ _ => trivial)
  let P : Patch M (2*A.n) := ⟨e,h0,hf,hi⟩
  have hc : P.e 0 = x := by
    change N.e x (R 0) = x
    rw [map_zero,center_eq N x]
  refine ⟨P,hc,?_,?_⟩
  · intro i
    have md := mfderiv_comp (0 : X (2*A.n))
      ((normal_differentiable N x).mdifferentiableAt ((src 0).mp h0))
      (R.differentiableAt.mdifferentiableAt)
    rw [mfderiv_eq_fderiv,R.hasFDerivAt.fderiv] at md
    have hd (v : X (2*A.n)) : (show Model M from P.push 0 v) = R v := by
      have he := congrArg (fun T : X (2*A.n) →L[ℝ] Model M => T v) md
      refine he.trans ?_
      change (show Model M from mfderiv 𝓘(ℝ,Model M) M.model (N.e x) (R 0) (R v)) = R v
      rw [map_zero]
      exact derivative_zero N x _
    exact (hd _).trans ((initialMap_axis E x i).trans
      (congrArg (fun y => (show Model M from E.b y i)) hc.symm))
  · intro z hz
    obtain ⟨c,hg,hc0,_⟩ := path_exists N x (R z) ((src z).mp hz)
    refine ⟨c,hg,?_⟩
    intro t ht ht'
    change N.e x (R (t • z)) = _
    have hm := (src _).mp ht'
    rw [map_smul] at hm ⊢
    exact radial_path N x (R z) hg hc0 t ht hm

theorem normal_exists (C : Spin.CliffordModule g W) (hd : 1 ≤ M.dim)
    (E : Adapted A g) (x : M) :
    ∃ P : Patch M (2*A.n), P.e 0 = x ∧ Based P E ∧ P.IsNormal g := by
  let L : Heat.Data W := {
    closed := C.closed
    dim := hd
    g := g
    h := C.h
    D := C.D
    metric := C.unitary
    V := fun _ => LinearMap.id
    smooth := fun _ _ _ hs => hs
    symmetric := fun _ _ _ => rfl }
  exact normal_from_data L E x

local notation "J" => Geometry.unitInterval

open TensorCalculus Transport.Native


lemma ray_velocity {P : Patch M n} {z : X n} {c : ℝ → M}
    (he : ∀ t ∈ J, P.e (t • z) = c t) {t : ℝ} (ht : t ∈ J)
    (hz : t • z ∈ P.e.source) :
    (show Model M from velocity c J t) = (show Model M from P.push (t • z) z) := by
  let f := fun s : ℝ => s • z
  have hf : HasDerivAt f z t := by simpa using! (hasDerivAt_id' t).smul_const z
  have hd := mdifferentiableWithinAt_iff_differentiableWithinAt.mpr
    (hf.differentiableAt.differentiableWithinAt (s := J))
  have hm := mfderiv_comp_mfderivWithin t (P.diff.mdifferentiableAt hz) hd
    (unitUnique ht).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin] at hm
  have eq : c =ᶠ[𝓝[J] t] P.e ∘ f := eventually_mem_nhdsWithin.mono fun _ hs => (he _ hs).symm
  have h := eq.mfderivWithin_eq_of_mem (I := 𝓘(ℝ,ℝ)) (I' := M.model) ht
  have e := congrArg (fun T : ℝ →L[ℝ] Model M => T 1) (h.trans hm)
  have h1 : fderivWithin ℝ f J t 1 = z := hf.hasDerivWithinAt.derivWithin (unitUnique ht)
  change (show Model M from velocity c J t) = P.push (t • z) (fderivWithin ℝ f J t 1) at e
  erw [h1] at e
  exact e

lemma radial_projection {P : Patch M n} (hn : P.IsNormal g)
    {U : Set M} (ho : IsOpen U) (hu : P.e 0 ∈ U) {Y : TangentField M}
    (hy : VectorFieldOn M U Y)
    (hr : ∀ᶠ z in 𝓝 0, leviCivita g Y (P.e z) (P.push z z) = 0) :
    ∀ᶠ z in 𝓝 0, g.g (P.e z) (P.push z z) (Y (P.e z)) =
      g.g (P.e 0) (P.push 0 z) (Y (P.e 0)) := by
  obtain ⟨r,hpos,hs⟩ := Metric.mem_nhds_iff.mp ((P.near ho hu).and hr)
  filter_upwards [Metric.ball_mem_nhds (0 : X n) hpos] with z hz
  have ray (t) (ht : t ∈ J) := hs ((convex_ball (0 : X n) r).smul_mem_of_zero_mem
    (Metric.mem_ball_self hpos) hz ht)
  obtain ⟨c,hc,he⟩ := hn z (hs hz).1.1
  have eq (t) (ht : t ∈ J) := he t ht (ray t ht).1.1
  have vel (t) (ht : t ∈ J) := ray_velocity eq ht (ray t ht).1.1
  let u := fun t => g.g (c t) (velocity c J t) (Y (c t))
  have du (t) (ht : t ∈ J) : HasDerivWithinAt u
      (g.g (c t) (velocity c J t) (leviCivita g Y (c t) (velocity c J t))) J t :=
    test_velocity hc ht ho (eq t ht ▸ (ray t ht).1.2) hy
  have uz (t) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt u 0 t := by
    have h : t ∈ J := Ioo_subset_Icc_self ht
    have hder := (du t h).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have ht' : leviCivita g Y (c t) (velocity c J t) = 0 := by
      change (show Model M from leviCivita g Y (c t) (velocity c J t)) = 0
      have hr' := (ray t h).2
      let L := leviLinear g (diff_of_smooth ho (ray t h).1.2 hy)
      change L (P.push (t • z) (t • z)) = 0 at hr'
      rw [map_smul,map_smul] at hr'
      have heq := (smul_eq_zero.mp hr').resolve_left ht.1.ne'
      let F : M → Model M → Model M := fun y v => leviCivita g Y y v
      change F (c t) (velocity c J t) = _
      exact (congrArg₂ F (eq t h).symm (vel t h)).trans heq
    rw [ht',map_zero] at hder
    exact hder
  obtain ⟨a,ha⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := u) (s := Ioo (0:ℝ) 1)
    (fun t ht => (uz t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (uz t ht).deriv)
  have hconst : EqOn u (fun _ => a) (Ioo 0 1) := fun _ ht => ha _ ht
  have eqc := hconst.of_subset_closure (t := J)
    (fun t ht => (du t ht).continuousWithinAt) continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one]; exact Subset.rfl)
  have eval (t) (ht : t ∈ J) :
      g.g (P.e (t • z)) (P.push (t • z) z) (Y (P.e (t • z))) = a := by
    let F : M → Model M → ℝ := fun y v => g.g y v (Y y)
    have h : F (c t) (velocity c J t) = a := eqc ht
    exact (congrArg₂ F (eq t ht) (vel t ht).symm).trans h
  have hh := (eval 1 (right_mem_Icc.mpr zero_le_one)).trans
    (eval 0 (left_mem_Icc.mpr zero_le_one)).symm
  rw [one_smul,zero_smul] at hh
  exact hh
end Patch
end IndexGeometry.GEO12.D0110Radial
namespace IndexGeometry.GEO12.D0110Radial
open Bundle Geometry Getzler Set Filter Transport.Native TensorCalculus
open scoped _root_.Manifold Topology ContDiff
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {n : ℕ} {g : RiemannianMetric M}
namespace Patch
variable (P : Patch M n)

def axes (i : Fin n) := P.axis (Pi.single i 1)

def connectionArray (g : RiemannianMetric M) (z : X n) : X n →L[ℝ] X n →L[ℝ] X n :=
  LinearMap.toContinuousLinearMap.comp
    (LinearMap.mk₂ ℝ
      (fun (v w : X n) => -∑ i, v i • ∑ j, w j • P.back (nabla g (P.axes i) (P.axes j)) z)
      (by intros; simp [add_smul,Finset.sum_add_distrib,add_comm])
      (by intros; simp [Finset.smul_sum,mul_smul])
      (by intros; simp [add_smul,Finset.sum_add_distrib,smul_add,add_comm])
      (by intros; simp [Finset.smul_sum,smul_smul,mul_left_comm])) |>.toContinuousLinearMap

lemma connection_smooth (g : RiemannianMetric M) :
    ContDiffOn ℝ ∞ (P.connectionArray g) P.e.source := by
  refine contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w => ?_
  change ContDiffOn ℝ ∞ (fun z => -∑ i, v i • ∑ j, w j •
    P.back (nabla g (P.axes i) (P.axes j)) z) _
  refine ContDiffOn.neg (ContDiffOn.sum fun i _ => (contDiffOn_const (c := v i)).smul
    (ContDiffOn.sum fun j _ => (contDiffOn_const (c := w j)).smul ?_))
  intro z hz
  exact (P.back_smooth hz P.e.open_target (P.e.map_source hz)
    (nabla_smooth g P.e.open_target (P.axis_smooth _) (P.axis_smooth _))).contDiffWithinAt

lemma connection_push (g : RiemannianMetric M) {z : X n} (hz : z ∈ P.e.source) (v w : X n) :
    P.push z (P.connectionArray g z v w) =
      -∑ j, w j • leviCivita g (P.axes j) (P.e z) (P.push z v) := by
  change P.push z (-∑ i, v i • ∑ j, w j • P.back (nabla g (P.axes i) (P.axes j)) z) = _
  simp only [map_neg,map_sum,map_smul,P.back_eq hz,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  let L := leviLinear g (diff_of_smooth P.e.open_target (P.e.map_source hz)
    (P.axis_smooth (Pi.single j 1)))
  have h := congrArg L (P.push_expand z v)
  rw [map_sum] at h
  simp only [map_smul] at h
  rw [← show ∑ i, v i • L (P.push z (Pi.single i 1)) =
      leviCivita g (P.axes j) (P.e z) (P.push z v) from h, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm]
  simp only [nabla,axes,P.axis_eq hz]
  rfl

lemma sum_rule (g : RiemannianMetric M) {U : Set M} (ho : IsOpen U) (hu : U ⊆ P.e.target)
    (f : Fin n → M → ℝ) (hf : ∀ i, ScalarOn M U (f i))
    (x : M) (hx : x ∈ U) (v : Tangent M x) (s : Finset (Fin n)) :
    leviCivita g (fun y => ∑ i ∈ s, f i y • P.axes i y) x v =
      ∑ i ∈ s, (d (f i) x v • P.axes i x + f i x • leviCivita g (P.axes i) x v) := by
  have hY (i) : VectorFieldOn M U (P.axes i) := (P.axis_smooth _).mono hu
  have hF (i) : VectorFieldOn M U (f i • P.axes i) := (hf i).smul_section (hY i)
  have h (Y Z : TangentField M) (hy : VectorFieldOn M U Y) (hz : VectorFieldOn M U Z) :
      leviCivita g (Y + Z) x v = leviCivita g Y x v + leviCivita g Z x v := by
    simpa only [nabla,extend_self] using nabla_add_right g (diff_extend v)
      (diff_of_smooth ho hx hy) (diff_of_smooth ho hx hz)
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : VectorFieldOn M U (0 : TangentField M) := contMDiffOn_zeroSection _ _
    have e := h _ _ h0 h0
    rw [zero_add] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  | insert i s hi ih =>
    have hs : VectorFieldOn M U (fun y => ∑ j ∈ s, f j y • P.axes j y) :=
      ContMDiffOn.sum_section fun j _ => hF j
    have e := nabla_leibniz g (diff_scalar_on ho hx (hf i)) (diff_extend v)
      (diff_of_smooth ho hx (hY i))
    simp only [nabla,act,extend_self] at e
    simp only [Finset.sum_insert hi]
    exact (h _ _ (hF i) hs).trans (congrArg₂ (· + ·) e ih)

def Parallel (g : RiemannianMetric M) (Y : TangentField M) :=
  ∀ᶠ z in 𝓝 0, leviCivita g Y (P.e z) (P.push z z) = 0

lemma extend_tangent (g : RiemannianMetric M) (w : Tangent M (P.e 0)) :
    ∃ (Y : TangentField M) (U : Set M), IsOpen U ∧ P.e 0 ∈ U ∧
      VectorFieldOn M U Y ∧ Y (P.e 0) = w ∧ P.Parallel g Y := by
  let v : X n := (P.diff.mfderiv P.mem).symm w
  obtain ⟨f,hf,hs⟩ := Rays.radial_solution (P.connectionArray g) v
    P.e.open_source P.mem (P.connection_smooth g)
  obtain ⟨O,hO,ho,h0⟩ := mem_nhds_iff.mp hs
  let U := P.e.target ∩ P.e.symm ⁻¹' O
  have hu : IsOpen U := P.e.symm.isOpen_inter_preimage ho
  have ha : P.e 0 ∈ U :=
    ⟨P.origin,show P.e.symm (P.e 0) ∈ O by rwa [P.e.left_inv P.mem]⟩
  let b := fun i => (fun z => f z i) ∘ P.e.symm
  have hb (i) : ScalarOn M U (b i) := by
    apply ContMDiffOn.comp (t := O) _ (P.inverse.mono inter_subset_left) (fun _ hx => hx.2)
    exact contMDiffOn_iff_contDiffOn.mpr fun z hz =>
      (contDiffAt_pi.mp (hO hz).1 i).contDiffWithinAt
  let Y := fun y => ∑ i, b i y • P.axes i y
  have hy : VectorFieldOn M U Y := ContMDiffOn.sum_section fun i _ =>
    (hb i).smul_section ((P.axis_smooth _).mono inter_subset_left)
  refine ⟨Y,U,hu,ha,hy,?_,?_⟩
  · simp only [Y,b,Function.comp_apply,P.e.left_inv P.mem,hf,axes,P.axis_eq P.mem,P.push_expand]
    exact (P.diff.mfderiv P.mem).apply_symm_apply w
  · filter_upwards [P.near hu ha,hs] with z hz hd
    have de (i) : d (b i) (P.e z) (P.push z z) = fderiv ℝ f z z i := by
      have he := P.return_deriv hz.1 (contDiffAt_pi.mp hd.1 i) z
      rw [fderiv_apply (hd.1.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply] at he
      exact he
    change leviCivita g (fun y => ∑ i, b i y • P.axes i y) (P.e z) (P.push z z) = 0
    rw [P.sum_rule g hu inter_subset_left b hb _ hz.2,Finset.sum_add_distrib]
    simp only [de,b,Function.comp_apply,P.e.left_inv hz.1]
    have eq (i) : P.axes i (P.e z) = P.push z (Pi.single i 1) := P.axis_eq hz.1 _
    simp only [eq,P.push_expand,hd.2,P.connection_push g hz.1,neg_add_cancel]

lemma parallel_pair {U : Set M} (ho : IsOpen U) (hu : P.e 0 ∈ U)
    {Y Z : TangentField M} (hy : VectorFieldOn M U Y) (hz : VectorFieldOn M U Z)
    (hr : P.Parallel g Y) (hr' : P.Parallel g Z) :
    ∀ᶠ z in 𝓝 0, g.g (P.e z) (Y (P.e z)) (Z (P.e z)) =
      g.g (P.e 0) (Y (P.e 0)) (Z (P.e 0)) := by
  apply Rays.radial_constant (f := fun z => g.g (P.e z) (Y (P.e z)) (Z (P.e z)))
  filter_upwards [P.near ho hu,hr,hr'] with z h h1 h2
  have hf := g.smooth U ho _ _ hy hz
  refine ⟨(P.pull_scalar h.1 ho h.2 hf).differentiableAt (by simp),?_⟩
  refine (P.pull_deriv h.1 ho h.2 hf z).trans ?_
  let O := P.e.target ∩ U
  have he := compatible M g O (P.e.open_target.inter ho) (P.axis z) Y Z
    ((P.axis_smooth z).mono inter_subset_left) (hy.mono inter_subset_right)
    (hz.mono inter_subset_right) _ ⟨P.e.map_source h.1,h.2⟩
  simp only [nabla,P.axis_eq h.1,h1,h2,map_zero,add_zero] at he
  exact he

theorem tangent_frame (g : RiemannianMetric M) {b : Frame M (P.e 0)}
    (hb : orthonormal g (P.e 0) b) :
    ∃ (F : ∀ y, Frame M y) (U : Set M), IsOpen U ∧ P.e 0 ∈ U ∧ FrameOn M U F ∧
      (∀ y ∈ U, orthonormal g y (F y)) ∧ F (P.e 0) = b ∧
      ∀ i, P.Parallel g (fun y => F y i) := by
  classical
  choose Y U ho hu hs he hr using fun i => P.extend_tangent g (b i)
  let O := ⋂ i, U i
  have hopen : IsOpen O := isOpen_iInter_of_finite ho
  have h0 : P.e 0 ∈ O := mem_iInter.mpr hu
  have hsm (i) : VectorFieldOn M O (Y i) := (hs i).mono (iInter_subset _ i)
  have hor : ∀ᶠ z in 𝓝 0, ∀ i j, g.g (P.e z) (Y i (P.e z)) (Y j (P.e z)) =
      if i = j then 1 else 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h := P.parallel_pair hopen h0 (hsm i) (hsm j) (hr i) (hr j)
    have e : g.g (P.e 0) (b i) (b j) = if i = j then 1 else 0 :=
      (congrArg (fun C : Spin.Rotation M.dim => C i j) hb).trans Matrix.one_apply
    simpa only [he,e] using h
  obtain ⟨V,hv,hvo,hv0⟩ := mem_nhds_iff.mp hor
  let R := (P.e.target ∩ P.e.symm ⁻¹' V) ∩ O
  have ro : IsOpen R := (P.e.symm.isOpen_inter_preimage hvo).inter hopen
  have r0 : P.e 0 ∈ R :=
    ⟨⟨P.origin,show P.e.symm (P.e 0) ∈ V by rwa [P.e.left_inv P.mem]⟩,h0⟩
  have ortho (y : M) (hy : y ∈ R) (i j) :
      g.g y (Y i y) (Y j y) = if i = j then 1 else 0 := by
    have hh := hv hy.1.2 i j
    rw [P.e.right_inv hy.1.1] at hh
    exact hh
  have lin (y : M) (hy : y ∈ R) : LinearIndependent ℝ (fun i => Y i y) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have e := congrArg (g.g y (Y i y)) hc
    simpa [map_sum,ortho y hy] using e
  let B (y : M) (hy : y ∈ R) : Frame M y :=
    Module.Basis.mk (lin y hy) ((lin y hy).span_eq_top_of_card_eq_finrank'
      (by rw [Module.finrank_eq_card_basis (basis y)])).ge
  let F := fun y => if hy : y ∈ R then B y hy else basis y
  have ef (y) (hy : y ∈ R) (i) : F y i = Y i y := by simp [F,hy,B]
  refine ⟨F,R,ro,r0,?_,?_,?_,?_⟩
  · intro i
    apply ((hsm i).mono (show R ⊆ O from inter_subset_right)).congr
    intro y hy
    simp only [ef y hy]
  · intro y hy
    exact Matrix.ext fun i j => by simp [gram,ef y hy,ortho y hy,Matrix.one_apply]
  · exact DFunLike.ext _ _ fun i => (ef _ r0 i).trans (he i)
  · intro i
    filter_upwards [P.near ro r0,hr i] with z hz hrz
    have heq : (fun y => F y i) =ᶠ[𝓝 (P.e z)] Y i :=
      eventuallyEq_of_mem (ro.mem_nhds hz.2) fun y hy => ef y hy i
    have e := nabla_congr g (P.axis z) heq
    rw [nabla,nabla,P.axis_eq hz.1] at e
    exact e.trans hrz

lemma parallel_unique {U : Set M} (ho : IsOpen U) (hu : P.e 0 ∈ U)
    {Y Z : TangentField M} (hy : VectorFieldOn M U Y) (hz : VectorFieldOn M U Z)
    (hr : P.Parallel g Y) (hr' : P.Parallel g Z) (h0 : Y (P.e 0) = Z (P.e 0)) :
    ∀ᶠ z in 𝓝 0, Y (P.e z) = Z (P.e z) := by
  filter_upwards [P.parallel_pair ho hu hy hy hr hr,P.parallel_pair ho hu hy hz hr hr',
    P.parallel_pair ho hu hz hz hr' hr'] with z hy' hm hz'
  apply sub_eq_zero.mp
  by_contra hn
  have hp := g.positive _ _ hn
  simp only [map_sub,LinearMap.sub_apply] at hp
  rw [g.symm _ (Z _) (Y _),hy',hm,hz',h0] at hp
  simp at hp

end Patch

open C0504.Direct.Local Forms Kahler

variable {A : ComplexAtlas M} {P : Patch M (2*A.n)}

def ParallelAdapted (P : Patch M (2*A.n)) (E : Adapted A g) :=
  Based P E ∧ P.e 0 ∈ E.U ∧ ∀ i, P.Parallel g (fun y => E.b y i)

lemma adapted_radial {E : Adapted A g} (hb : Based P E) (hx : P.e 0 ∈ E.U)
    (js : ∀ {U : Set M}, IsOpen U → ∀ Y : TangentField M, VectorFieldOn M U Y →
      VectorFieldOn M U (fun y => complexStructure A y (Y y)))
    (jp : ∀ {U : Set M}, IsOpen U → ∀ Y : TangentField M, VectorFieldOn M U Y →
      ∀ y ∈ U, ∀ v, leviCivita g (fun x => complexStructure A x (Y x)) y v =
        complexStructure A y (leviCivita g Y y v)) :
    ∃ F : Adapted A g, ParallelAdapted P F := by
  obtain ⟨b,U,ho,hu,hs,hon,h0,hr⟩ := P.tangent_frame g (E.onb _ hx)
  have eq : ∀ᶠ z in 𝓝 0, ∀ j : Idx M,
      b (P.e z) (second j) = complexStructure A (P.e z) (b (P.e z) (first j)) := by
    apply eventually_all.mpr
    intro j
    refine P.parallel_unique ho hu (hs (second j)) (js ho _ (hs (first j))) (hr _) ?_ ?_
    · filter_upwards [P.near ho hu,hr (first j)] with z hz he
      rw [jp ho _ (hs (first j)) _ hz.2,he,map_zero]
    · rw [h0]
      exact E.pair _ hx _
  obtain ⟨V,hv,hvo,hv0⟩ := mem_nhds_iff.mp eq
  let R := (P.e.target ∩ P.e.symm ⁻¹' V) ∩ U
  have ro : IsOpen R := (P.e.symm.isOpen_inter_preimage hvo).inter ho
  have r0 : P.e 0 ∈ R :=
    ⟨⟨P.origin,show P.e.symm (P.e 0) ∈ V by rwa [P.e.left_inv P.mem]⟩,hu⟩
  have pair (y) (hy : y ∈ R) (j : Idx M) :
      b y (second j) = complexStructure A y (b y (first j)) := by
    have hh := hv hy.1.2 j
    rw [P.e.right_inv hy.1.1] at hh
    exact hh
  exact ⟨⟨R,ro,b,fun i => (hs i).mono inter_subset_right,
    fun y hy => hon y hy.2,pair⟩,fun i => (hb i).trans (by rw [← h0]),r0,hr⟩

open Spin KahlerLift
open scoped Matrix Matrix.Norms.Elementwise

lemma matrix_smooth {K : Type} [RCLike K] {m : ℕ}
    {f : X n → Matrix (Fin m) (Fin m) K} {z : X n}
    (hf : ∀ i j, ContDiffAt ℝ ∞ (fun t => f t i j) z) : ContDiffAt ℝ ∞ f z := by
  let L : (Fin m → Fin m → K) →L[ℝ] Matrix (Fin m) (Fin m) K :=
    LinearMap.toContinuousLinearMap { toFun := Matrix.of, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  apply L.contDiff.contDiffAt.comp z (f := fun z i j => f z i j)
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hf i)

lemma pd_entry {f : X n → Rotation n} {z : X n} (hf : ContDiffAt ℝ ∞ f z)
    (i j k : Fin n) : pd i f z j k = pd i (fun t => f t j k) z := by
  let L : Rotation n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := fun C => C j k
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change L (pd i f z) = pd i (L ∘ f) z
  unfold pd
  rw [(L.hasFDerivAt.comp z (hf.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

namespace Coframe
variable (P : Patch M (2*A.n)) (E : Adapted A g)
local notation "I₀" => Fin (2*A.n)
local notation "ι" => finCongr A.dimension

def vec (a : I₀) : TangentField M := fun y => E.b y ((ι).symm a)

def forms (z : X (2*A.n)) : Rotation (2*A.n) :=
  Matrix.of fun a i => g.g (P.e z) (vec E a (P.e z)) (P.axes i (P.e z))

def dual (z : X (2*A.n)) : Rotation (2*A.n) :=
  Matrix.of fun i a => P.back (vec E a) z i

def tangentConn (i : I₀) (z : X (2*A.n)) : CM M.dim :=
  conn E (P.e z) (P.axes i (P.e z))

lemma orth {y : M} (hy : y ∈ E.U) (a b : I₀) :
    g.g y (vec E a y) (vec E b y) = if a = b then 1 else 0 := by
  have he := congrArg (fun T : Rotation M.dim => T ((ι).symm a) ((ι).symm b)) (E.onb y hy)
  simpa [orthonormal,gram,Matrix.one_apply,vec] using he

lemma decompose {y : M} (hy : y ∈ E.U) (u : Tangent M y) :
    ∑ a, g.g y (vec E a y) u • vec E a y = u := by
  let b := (E.b y).reindex ι
  have eq (i) : b i = vec E i y := Module.Basis.reindex_apply _ _ _
  have hv := b.sum_repr u
  simp only [eq] at hv
  have comp (a) : b.repr u a = g.g y (vec E a y) u := by
    have h := congrArg (g.g y (vec E a y)) hv
    simpa [map_sum,orth E hy] using h
  simpa only [comp] using hv

lemma forms_apply {z : X (2*A.n)} (hz : z ∈ P.e.source) (v : X (2*A.n)) (a : I₀) :
    (forms P E z).mulVec v a = g.g (P.e z) (vec E a (P.e z)) (P.push z v) := by
  have e := congrArg (g.g (P.e z) (vec E a (P.e z))) (P.push_expand z v)
  simpa [forms,Matrix.mulVec,dotProduct,Patch.axes,P.axis_eq hz,mul_comm] using e

lemma metric {z : X (2*A.n)} (hz : z ∈ P.e.source) (he : P.e z ∈ E.U) (u v : X (2*A.n)) :
    g.g (P.e z) (P.push z u) (P.push z v) =
      ∑ a, (forms P E z).mulVec u a * (forms P E z).mulVec v a := by
  have h := congrArg (fun w => g.g (P.e z) w (P.push z v)) (decompose E he (P.push z u))
  simpa only [forms_apply P E hz,map_sum,LinearMap.sum_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul] using h.symm

lemma duality {z : X (2*A.n)} (hz : z ∈ P.e.source) (he : P.e z ∈ E.U) :
    forms P E z * dual P E z = 1 := by
  apply Matrix.ext
  intro a b
  change (forms P E z).mulVec (P.back (vec E b) z) a = _
  rw [forms_apply P E hz,P.back_eq hz,orth E he,Matrix.one_apply]

lemma center (hb : Based P E) (he : P.e 0 ∈ E.U) : forms P E 0 = 1 := by
  apply Matrix.ext
  intro a b
  have eq : P.axes b (P.e 0) = vec E b (P.e 0) := by
    rw [Patch.axes,P.axis_eq P.mem,vec]
    simpa using hb ((ι).symm b)
  rw [forms, Matrix.of_apply,eq,orth E he,Matrix.one_apply]

lemma smooth {z : X (2*A.n)} (hz : z ∈ P.e.source) (he : P.e z ∈ E.U) :
    ContDiffAt ℝ ∞ (forms P E) z := by
  apply matrix_smooth
  intro a i
  have ho := E.opened.inter P.e.open_target
  exact P.pull_scalar hz ho ⟨he,P.e.map_source hz⟩
    (g.smooth _ ho (vec E a) (P.axes i)
      ((E.smooth _).mono inter_subset_left) ((P.axis_smooth _).mono inter_subset_right))

lemma dual_smooth (he : P.e 0 ∈ E.U) : ContDiffAt ℝ ∞ (dual P E) 0 := by
  apply matrix_smooth
  intro i a
  exact contDiffAt_pi.mp (P.back_smooth P.mem E.opened he (E.smooth ((ι).symm a))) i

lemma radial_forms (hn : P.IsNormal g) (hr : ParallelAdapted P E) :
    ∀ᶠ z in 𝓝 0, (forms P E z).mulVec z = z := by
  have hh (a : I₀) := P.radial_projection hn E.opened hr.2.1
    (E.smooth ((ι).symm a)) (hr.2.2 _)
  filter_upwards [P.e.open_source.mem_nhds P.mem,eventually_all.mpr hh] with z hz h
  funext a
  erw [forms_apply P E hz,g.symm,h a,g.symm,← forms_apply P E P.mem,
    center P E hr.1 hr.2.1,Matrix.one_mulVec]

variable {z : X (2*A.n)}
lemma pair_deriv {U : Set M} {Y Z : TangentField M} (hz : z ∈ P.e.source)
    (ho : IsOpen U) (hu : P.e z ∈ U) (hy : VectorFieldOn M U Y) (ht : VectorFieldOn M U Z)
    (i : I₀) :
    pd i (fun t => g.g (P.e t) (Y (P.e t)) (Z (P.e t))) z =
      g.g (P.e z) (nabla g (P.axes i) Y (P.e z)) (Z (P.e z)) +
      g.g (P.e z) (Y (P.e z)) (nabla g (P.axes i) Z (P.e z)) := by
  refine (P.pull_deriv hz ho hu (g.smooth _ ho Y Z hy ht) (Pi.single i 1)).trans ?_
  have he := compatible M g _ (P.e.open_target.inter ho) (P.axes i) Y Z
    ((P.axis_smooth _).mono inter_subset_left) (hy.mono inter_subset_right)
    (ht.mono inter_subset_right) _ ⟨P.e.map_source hz,hu⟩
  simp only [d,Patch.axes,P.axis_eq hz] at he ⊢
  exact he

local notation "ε₀" => dimEven A
lemma corr (hk : IsKahler A g) (hz : z ∈ P.e.source) (he : P.e z ∈ E.U) (i j b : I₀) :
    pd i (forms P E) z b j +
      (∑ a, pairedMap ε₀ ι (tangentConn P E i z) b a * forms P E z a j) =
    g.g (P.e z) (vec E b (P.e z)) (nabla g (P.axes i) (P.axes j) (P.e z)) := by
  have hp (a : I₀) : pairedMap ε₀ ι (tangentConn P E i z) b a =
      -g.g (P.e z) (vec E a (P.e z)) (nabla g (P.axes i) (vec E b) (P.e z)) :=
    (realMatrix hk he ε₀ (fun k => leviCivita g (fun y => E.b y k) (P.e z) (P.axes i (P.e z)))
      (pairD hk he _) ((ι).symm b) ((ι).symm a)).trans (realSkew he _ _ _)
  have eq := congrArg (g.g (P.e z) (nabla g (P.axes i) (vec E b) (P.e z)))
    (decompose E he (P.axes j (P.e z)))
  rw [map_sum] at eq
  rw [pd_entry (smooth P E hz he)]
  simp only [hp,forms,Matrix.of_apply]
  erw [pair_deriv P (g := g) (Y := vec E b) (Z := P.axes j) hz (E.opened.inter P.e.open_target)
    ⟨he,P.e.map_source hz⟩ ((E.smooth _).mono inter_subset_left)
    ((P.axis_smooth _).mono inter_subset_right) i]
  rw [← eq,add_right_comm,← Finset.sum_add_distrib]
  apply add_eq_right.mpr
  apply Finset.sum_eq_zero
  intro a _
  rw [map_smul,smul_eq_mul,g.symm _ _ (vec E a _)]
  ring


lemma read_smooth {U : Set M} {Y : TangentField M} (hz : z ∈ P.e.source)
    (he : P.e z ∈ E.U) (ho : IsOpen U) (hu : P.e z ∈ U) (hy : VectorFieldOn M U Y) :
    ContDiffAt ℝ ∞ (tangentRead E P.e Y) z := by
  have sm (a : Fin M.dim) := P.pull_scalar hz (E.opened.inter ho) ⟨he,hu⟩
    (g.smooth _ (E.opened.inter ho) _ Y ((E.smooth a).mono inter_subset_left)
      (hy.mono inter_subset_right))
  apply contDiffAt_pi.mpr
  intro i
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (sm (first i))).add
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z (sm (second i))))

lemma conn_smooth (he : P.e 0 ∈ E.U) (i : I₀) :
    ContDiffAt ℝ ∞ (tangentConn P E i) 0 := by
  apply matrix_smooth
  intro j k
  exact contDiffAt_pi.mp (read_smooth P E P.mem he (E.opened.inter P.e.open_target)
    ⟨he,P.origin⟩ (nabla_smooth g (E.opened.inter P.e.open_target)
      ((P.axis_smooth (Pi.single i 1)).mono inter_subset_right)
      ((E.smooth (first k)).mono inter_subset_left))) j

def asLinear (y : M) (j : Idx M) : Tangent M y →ₗ[ℝ] ℂ where
  toFun := coord E y j
  map_add' := by intros; simp [coord,mul_add]; ring
  map_smul' := by intros; simp [coord,Complex.real_smul]; ring

lemma conn_radial (hr : ParallelAdapted P E) :
    ∀ᶠ z in 𝓝 0, ∑ i, z i • tangentConn P E i z = 0 := by
  filter_upwards [P.near E.opened hr.2.1,eventually_all.mpr hr.2.2] with z hz h
  apply Matrix.ext
  intro j k
  let L := (asLinear E (P.e z) j).comp
    (leviLinear g (diff_of_smooth E.opened hz.2 (E.smooth (first k))))
  have eq := congrArg L (P.push_expand z z)
  rw [map_sum] at eq
  simp only [map_smul] at eq
  simp only [Matrix.sum_apply,Matrix.smul_apply,tangentConn,conn,Matrix.of_apply,
    Patch.axes,P.axis_eq hz.1]
  refine eq.trans ?_
  change asLinear E _ j (leviCivita g (fun y => E.b y (first k)) (P.e z) (P.push z z)) = 0
  rw [h,map_zero]

variable {W : SmoothBundle M ℂ} {h : W.Metric} {D : W.Connection}

def gauge (hk : IsKahler A g) (hn : P.IsNormal g) (hr : ParallelAdapted P E)
    (hc : Integration.Compatible D h) (B : BundleFrame P h) (hB : B.Radial D) :
    UnitaryGauge M.dim (2*A.n) W.rank ε₀ ι where
  even := even_two_mul _
  θ := forms P E
  dualFrame := dual P E
  B := tangentConn P E
  C := B.coeff D
  smoothθ := smooth P E P.mem hr.2.1
  smoothDual := dual_smooth P E hr.2.1
  smoothB := conn_smooth P E hr.2.1
  smoothC := B.coeff_smooth D
  origin := center P E hr.1 hr.2.1
  dual := (P.near E.opened hr.2.1).mono fun _ hz => duality P E hz.1 hz.2
  skew := by
    filter_upwards [P.near E.opened hr.2.1,P.near B.opened B.center] with z hz hb
    exact fun i => ⟨connSkew hk hz.2 _,B.skew (unitary_local hc) hb.1 hb.2 i⟩
  torsion := by
    filter_upwards [P.near E.opened hr.2.1] with z hz
    intro i j b
    rw [corr P E hk hz.1 hz.2,corr P E hk hz.1 hz.2]
    have eq := torsionFree M g _ P.e.open_target (P.axes i) (P.axes j)
      (P.axis_smooth _) (P.axis_smooth _) _ (P.e.map_source hz.1)
    erw [P.axis_bracket hz.1] at eq
    rw [sub_eq_zero.mp eq]
  radial := (radial_forms P E hn hr).and ((conn_radial P E hr).and (B.radial_coeff hB))

def deriv (Y : TangentField M) (z : X (2*A.n)) : X (2*A.n) →L[ℝ] V (M.dim/2) := by
  classical
  exact if hy : DiffField (P.e z) Y then
    (LinearMap.pi fun k => (asLinear E (P.e z) k).comp (leviLinear g hy)).toContinuousLinearMap.comp
      (P.push z)
    else 0

lemma coordinate (hk : IsKahler A g) {U : Set M} {Y : TangentField M} (hz : z ∈ P.e.source)
    (he : P.e z ∈ E.U) (ho : IsOpen U) (hu : P.e z ∈ U) (hy : VectorFieldOn M U Y) (i : I₀) :
    deriv P E Y z (Pi.single i 1) = nablaCoord (tangentConn P E) i (tangentRead E P.e Y) z := by
  let y := P.e z
  let v := P.axes i y
  let f := fun k (t : X (2*A.n)) => g.g (P.e t) (E.b (P.e t) k) (Y (P.e t))
  have sm (k) : DifferentiableAt ℝ (f k) z :=
    (P.pull_scalar hz (E.opened.inter ho) ⟨he,hu⟩ (g.smooth _ (E.opened.inter ho) _ _
      ((E.smooth k).mono inter_subset_left) (hy.mono inter_subset_right))).differentiableAt (by simp)
  have dp (k) : pd i (f k) z =
      g.g y (leviCivita g (fun t => E.b t k) y v) (Y y) +
        g.g y (E.b y k) (leviCivita g Y y v) :=
    pair_deriv P hz (E.opened.inter ho) ⟨he,hu⟩
      ((E.smooth k).mono inter_subset_left) (hy.mono inter_subset_right) i
  funext j
  have hd : pd i (tangentRead E P.e Y) z j =
      ↑(pd i (f (first j)) z) + Complex.I * ↑(pd i (f (second j)) z) := by
    have eq := congrArg (fun L : X (2*A.n) →L[ℝ] ℂ => L (Pi.single i 1))
      ((makeComplex.hasFDerivAt.comp z
        ((sm (first j)).hasFDerivAt.prodMk (sm (second j)).hasFDerivAt)).fderiv)
    change fderiv ℝ (fun t => tangentRead E P.e Y t j) z (Pi.single i 1) = _ at eq
    rw [fderiv_apply ((read_smooth P E hz he ho hu hy).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply] at eq
    exact eq
  have hsk (k) : star (coord E y k (leviCivita g (axisE E j) y v)) = -conn E y v j k :=
    congrArg (fun C : CM M.dim => C j k) (connSkew hk he v)
  have cp := completeness (x := y) hk he (leviCivita g (axisE E j) y v) (Y y)
  simp only [hsk,neg_mul,Finset.sum_neg_distrib] at cp
  rw [nablaCoord,Pi.add_apply,hd,dp,dp,pairD (x := y) hk he]
  rw [deriv,dite_eq_left (diff_of_smooth ho hu hy)]
  have hv : P.push z (Pi.single i 1) = v := (P.axis_eq hz _).symm
  simp only [ContinuousLinearMap.comp_apply,hv]
  change coord E y j (leviCivita g Y y v) = _ + ∑ k, conn E y v j k * coord E y k (Y y)
  rw [← neg_neg (∑ k, conn E y v j k * coord E y k (Y y)),cp]
  simp only [coord,Complex.ofReal_add]
  rw [show (fun t => E.b t (first j)) = axisE E j from rfl]
  ring

def chartRule (hk : IsKahler A g) (hr : ParallelAdapted P E) (j : Idx M) :
    ChartRule E (P.e 0) (tangentConn P E) (nabla g) (tangentRead E P.e) (axisE E j) := by
  let reg := fun t : TangentField M => ∃ O : Set M, IsOpen O ∧ P.e 0 ∈ O ∧ VectorFieldOn M O t
  refine chartRuleOfFrame hr.1 _ _ _ (deriv P E) _ reg
    (radial_center (conn_smooth P E hr.2.1) (conn_radial P E hr))
    ⟨E.U,E.opened,hr.2.1,E.smooth _⟩ ?_ ?_ ?_ ?_
  · intro Y O ho hm hy
    exact ⟨O ∩ E.U,ho.inter E.opened,⟨hm,hr.2.1⟩,nabla_smooth g (ho.inter E.opened)
      (hy.mono inter_subset_left) ((E.smooth _).mono inter_subset_right)⟩
  · rintro t ⟨O,ho,hm,ht⟩
    exact read_smooth P E P.mem hr.2.1 ho hm ht
  · rintro t ⟨O,ho,hm,ht⟩ i
    filter_upwards [P.near E.opened hr.2.1,P.near ho hm] with z hz hu
    exact coordinate P E hk hz.1 hz.2 ho hu.2 ht i
  · rintro t ⟨O,ho,hm,ht⟩ Y
    filter_upwards [P.near ho hm] with z hz
    rw [deriv,dite_eq_left (diff_of_smooth ho hz.2 ht),ContinuousLinearMap.comp_apply,P.back_eq hz.1]
    rfl

open D01_10
theorem curvature (hk : IsKahler A g) (hn : P.IsNormal g) (hr : ParallelAdapted P E)
    (hc : Integration.Compatible D h) (B : BundleFrame P h) (hB : B.Radial D) :
    CanonicalCurvature A g D (P.e 0) (gauge P E hk hn hr hc B hB).ball := by
  apply curvature_of_chart D hr.2.1 _ P.e rfl B.F
  · exact chartRule P E hk hr
  · exact fun k => B.chartRule hB (unitary_local hc) hr.1 (W.opened _) (W.covers _)
      (column_smooth _ _ k)

theorem exists_frames {L : SmoothBundle M ℂ} (K : CliffordModule g L) (hd : 1 ≤ M.dim)
    (hk : IsKahler A g) (hc : Integration.Compatible D h) (x : M) :
    ∃ (P : Patch M (2*A.n)) (E : Adapted A g) (B : BundleFrame P h),
      P.e 0 = x ∧ P.IsNormal g ∧ ParallelAdapted P E ∧ B.Radial D := by
  obtain ⟨F,hf⟩ := adaptedExists hk x
  obtain ⟨P,hx,hp,hn⟩ := Patch.normal_exists K hd F x
  obtain ⟨E,he⟩ := adapted_radial hp (by rwa [hx])
    (fun ho _ hY => smoothJ A ho hY) (fun ho _ hY _ hy v => parallelJ A g hk ho hY hy v)
  obtain ⟨B,hb⟩ := P.radial_frame hc
  exact ⟨P,E,B,hx,hn,he,hb⟩
end Coframe
end IndexGeometry.GEO12.D0110Radial
namespace IndexGeometry.GEO12.D0110Radial.Coframe
open Geometry Forms Spin Kahler C0504.Direct.Local D01_10 SupertraceDensity Getzler
open Filter Support.CompatibleDirac
open scoped _root_.Manifold Topology ContDiff Matrix Matrix.Norms.Elementwise Kronecker
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {A : ComplexAtlas M} {g : RiemannianMetric M}
  {W : SmoothBundle M ℂ} {h : W.Metric} {D : W.Connection}
  (T : CanonicalExterior A g h D) (P : Patch M (2*A.n)) (E : Adapted A g)
  (Q : Ball (2*A.n) W.rank)
local notation "I₀" => Fin (2*A.n)
local notation "V₀" => SupertraceDensity.Fiber (2*A.n) W.rank

structure ExteriorFrame where
  F : ∀ y, T.E.fiber y ≃ₗ[ℂ] V₀
  unitary : ∀ᶠ z in 𝓝 0, ∀ v w, T.K.h.h (P.e z) v w =
    ∑ i, F (P.e z) v i * star (F (P.e z) w i)
  grade : ∀ᶠ z in 𝓝 0, ∀ v, F (P.e z) (T.G.gamma (P.e z) v) =
    (volumeMatrix (2*A.n) ⊗ₖ (1 : Coef W.rank)).mulVec (F (P.e z) v)
  clifford : ∀ᶠ z in 𝓝 0, ∀ a v, F (P.e z) (T.K.c (P.e z) (vec E a (P.e z)) v) =
    (generator (2*A.n) a ⊗ₖ (1 : Coef W.rank)).mulVec (F (P.e z) v)
  connection : ∀ U, IsOpen U → P.e 0 ∈ U → ∀ s, T.E.SectionOn U s →
    let u := fun z => F (P.e z) (s (P.e z))
    ContDiffAt ℝ ∞ u 0 ∧ ∀ᶠ z in 𝓝 0, ∀ i,
      F (P.e z) (covD T.K.D s (P.e z) (P.axes i (P.e z))) =
      pd i u z + (Q.conn i z).mulVec (u z)

lemma action (he : P.e 0 ∈ E.U) (hq : Q.e = dual P E) (F : ExteriorFrame T P E Q)
    {U : Set M} (ho : IsOpen U) (hu : P.e 0 ∈ U) {s} (hs : T.E.SectionOn U s) :
    ∀ᶠ z in 𝓝 0, F.F (P.e z) (dirac T.K s (P.e z)) =
      SupertraceDensity.localD Q (fun t => F.F (P.e t) (s (P.e t))) z := by
  filter_upwards [P.near E.opened he,F.clifford,(F.connection U ho hu s hs).2] with z hz hc hD
  rw [diracOrtho T.K s _ (E.onb _ hz.2),map_sum,← Equiv.sum_comp (finCongr A.dimension).symm]
  unfold SupertraceDensity.localD
  apply Finset.sum_congr rfl
  intro a _
  let y := P.e z
  let b := vec E a y
  have eq : ∑ i, Q.e z i a • P.axes i y = b := by
    simp only [hq,dual,Matrix.of_apply,Patch.axes,y,P.axis_eq hz.1,P.push_expand]
    exact P.back_eq hz.1 _
  have ec : covD T.K.D s y b = ∑ i, (Q.e z i a : ℂ) • covD T.K.D s y (P.axes i y) := by
    rw [← eq]
    simp only [covD,map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro i _
    exact (Complex.coe_smul _ (covD T.K.D s y (P.axes i y))).symm
  change F.F y (T.K.c y b (covD T.K.D s y b)) = _
  rw [ec,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,← hD]
  exact congrArg (fun w : V₀ => (Q.e z i a : ℂ) • w) (hc a _)

theorem of_frame (hk : IsKahler A g) (hn : P.IsNormal g) (hr : ParallelAdapted P E)
    (hc : Integration.Compatible D h) (B : BundleFrame P h) (hB : B.Radial D)
    (F : ExteriorFrame T P E (gauge P E hk hn hr hc B hB).ball) :
    ∃ L : LocalSpin T.G A.n W.rank (P.e 0),
      L.s = (fun _ => true) ∧ CanonicalCurvature A g D (P.e 0) L.Q := by
  refine ⟨{ Q := (gauge P E hk hn hr hc B hB).ball
            s := fun _ => true
            parallel := by simp [positiveGrading]
            chart := P.e
            center := rfl
            mem := P.mem
            smooth := P.smooth
            inverse := P.inverse
            metric := (P.near E.opened hr.2.1).mono fun _ hz => metric P E hz.1 hz.2
            frame := F.F
            unitary := F.unitary
            grade := by rw [positiveGrading]; exact F.grade
            action := fun U ho hu s hs => ⟨(F.connection U ho hu s hs).1,
              action T P E _ hr.2.1 rfl F ho hu hs⟩ },rfl,curvature P E hk hn hr hc B hB⟩
end IndexGeometry.GEO12.D0110Radial.Coframe
namespace IndexGeometry.GEO12.D0110Radial.Coframe
open Geometry Forms Spin Kahler C0504.Direct.Local D01_10 SupertraceDensity Getzler
open Filter Support.CompatibleDirac
open scoped _root_.Manifold Topology ContDiff Matrix Matrix.Norms.Elementwise Kronecker
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {M : Manifold} {A : ComplexAtlas M} {g : RiemannianMetric M}
  {W : SmoothBundle M ℂ} {h : W.Metric} {D : W.Connection}
  (T : CanonicalExterior A g h D) (P : Patch M (2*A.n)) (E : Adapted A g)
  (Q : Ball (2*A.n) W.rank)
local notation "I₀" => Fin (2*A.n)
local notation "V₀" => SupertraceDensity.Fiber (2*A.n) W.rank

lemma trivialFiber (hr : W.rank = 0) (y : M) : Subsingleton (T.E.fiber y) := by
  have : IsEmpty (Fin W.rank) := hr ▸ inferInstanceAs (IsEmpty (Fin 0))
  have hw : Subsingleton (W.fiber y) := (W.coord y y).injective.subsingleton
  constructor
  intro u v
  apply (T.identify y).injective
  funext j
  apply Subtype.ext
  apply AlternatingMap.ext
  intro t
  exact hw.elim _ _

def trivialFrame (hr : W.rank = 0) : ExteriorFrame T P E Q := by
  have : IsEmpty (Fin W.rank) := hr ▸ inferInstanceAs (IsEmpty (Fin 0))
  have h0 := trivialFiber T hr
  refine {
    F := fun y => { toFun := fun _ => 0, invFun := fun _ => 0
                    left_inv := fun _ => (h0 y).elim _ _
                    right_inv := fun _ => Subsingleton.elim _ _
                    map_add' := fun _ _ => Subsingleton.elim _ _
                    map_smul' := fun _ _ => Subsingleton.elim _ _ }
    unitary := ?_
    grade := Eventually.of_forall fun _ _ => Subsingleton.elim _ _
    clifford := Eventually.of_forall fun _ _ _ => Subsingleton.elim _ _
    connection := fun _ _ _ _ _ => ⟨contDiffAt_const,
      Eventually.of_forall fun _ _ => Subsingleton.elim _ _⟩ }
  apply Eventually.of_forall
  intro z u v
  rw [Fintype.sum_empty]
  simpa only [zero_mul,(h0 (P.e z)).elim ((0 : ℂ) • u) u] using
    T.K.h.linear (P.e z) 0 u v

theorem canonicalLocalSpin_rank_zero (hk : IsKahler A g) (hc : Integration.Compatible D h)
    (hr : W.rank = 0) (x : M) :
    ∃ L : LocalSpin T.G A.n W.rank x,
      L.s = (fun _ => true) ∧ CanonicalCurvature A g D x L.Q := by
  by_cases ha : A.n = 0
  · exact canonicalLocalSpin_zero T ha x
  have hd : 1 ≤ M.dim := by rw [A.dimension]; omega
  obtain ⟨P,E,B,hx,hn,he,hb⟩ := exists_frames T.K hd hk hc x
  subst x
  exact of_frame T P E hk hn he hc B hb (trivialFrame T P E _ hr)
end IndexGeometry.GEO12.D0110Radial.Coframe
namespace IndexGeometry.GEO12.D0110Radial.UnitaryGauge
open Getzler Spin KahlerLift Matrix
open scoped Kronecker Matrix
set_option maxHeartbeats 800000
variable {d n r : ℕ}

def reindexCM (h : d = n) (B : CM d) : CM n := h ▸ B

lemma reindex_skew (h : d = n) {B : CM d} (hb : Bᴴ = -B) :
    (reindexCM h B)ᴴ = -reindexCM h B := by
  subst n
  exact hb

variable {ev : Even d} (h : d = n) (U : UnitaryGauge d n r ev (finCongr h))

lemma conn_eq (i : Fin n) (x : X n) :
    U.ball.conn i x = (1 : Mat n) ⊗ₖ U.C i x +
      liftedForm U.even (reindexCM h (U.B i x)) ⊗ₖ (1 : Coef r) := by
  subst n
  have e (a b : Fin d) : U.ball.LC i x b a = realify ev (U.B i x) b a := rfl
  have t : U.ball.L i x = (U.B i x).trace := rfl
  have w : U.ball.W i x = U.C i x := rfl
  ext ⟨I,k⟩ ⟨J,l⟩
  simp only [Ball.conn,e,t,w,liftedForm,reindexCM,Matrix.add_apply,Matrix.kroneckerMap_apply,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,add_mul,Finset.sum_mul,Finset.mul_sum]
  ring_nf

lemma conn_vacuum (i : Fin n) (x : X n) (I : Word n) (k l : Fin r) :
    U.ball.conn i x (I,k) (∅,l) = if I = ∅ then U.C i x k l else 0 := by
  rw [conn_eq h U]
  simp [Matrix.kroneckerMap_apply,Matrix.one_apply,KahlerLift.vacuum,ite_mul]

lemma conn_wedge (i : Fin n) (x : X n) (hb : (U.B i x)ᴴ = -U.B i x) (j : Fin (n/2)) :
    U.ball.conn i x * (creation n j ⊗ₖ (1 : Coef r)) -
      (creation n j ⊗ₖ (1 : Coef r)) * U.ball.conn i x =
      wedgeColumn (reindexCM h (U.B i x)) j ⊗ₖ (1 : Coef r) := by
  rw [conn_eq h U,add_mul,mul_add,← mul_kronecker_mul,← mul_kronecker_mul,
      ← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,one_mul,one_mul,mul_one,
      add_sub_add_left_eq_sub,← wedgeComm U.even _ (reindex_skew h hb)]
  ext
  simp [Matrix.kroneckerMap_apply,sub_mul]
end IndexGeometry.GEO12.D0110Radial.UnitaryGauge
namespace IndexGeometry.GEO12.D0110Radial
open Geometry Forms Spin Kahler C0504.Direct.Local D01_10 SupertraceDensity Getzler
open Set Filter
open scoped _root_.Manifold Topology ContDiff Matrix Matrix.Norms.Elementwise Kronecker

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {M : Manifold} {A : ComplexAtlas M} {g : RiemannianMetric M}
  {W : SmoothBundle M ℂ} {h : W.Metric} {D : W.Connection}

namespace Coframe

private lemma transport_matrix {d n : ℕ} (e : d = n) (B : KahlerLift.CM d) :
    UnitaryGauge.reindexCM e B = cast (congrArg KahlerLift.CM e) B := by
  subst n
  rfl

/-- Extend the pointwise exterior identifications to the common frame patch.
The vacuum and Clifford equations determine their derivatives there. -/
theorem exterior_frame (hm : Closed M) (hk : IsKahler A g) (H : HolomorphicBundle A W)
    (hc : Integration.Compatible D h) (hD : Represents H D (fun a => form A (gramH H h a)))
    (T : CanonicalExterior A g h D) (ha : 0 < A.n) (hw : 0 < W.rank)
    (P : Patch M (2*A.n)) (E : Adapted A g) (hn : P.IsNormal g) (hr : ParallelAdapted P E)
    (B : BundleFrame P h) (hB : B.Radial D) :
    Nonempty (ExteriorFrame T P E (gauge P E hk hn hr hc B hB).ball) := by
  classical
  let O := E.U ∩ B.U
  have ho : IsOpen O := E.opened.inter B.opened
  have h0 : P.e 0 ∈ O := ⟨hr.2.1,B.center⟩
  have point (y : M) :
      ∃ F : T.E.fiber y ≃ₗ[ℂ] SupertraceDensity.Fiber (2*A.n) W.rank, y ∈ O →
        (∀ u k, F u (∅,k) = B.F y (D01_10.Total.component 0 y (T.identify y u) 0) k) ∧
        (∀ a u, F (T.K.c y (vec E a y) u) =
          (generator (2*A.n) a ⊗ₖ (1 : Coef W.rank)).mulVec (F u)) ∧
        (∀ v w, T.K.h.h y v w = ∑ i, F v i * star (F w i)) ∧
        (∀ u, F (T.G.gamma y u) =
          (volumeMatrix (2*A.n) ⊗ₖ (1 : Coef W.rank)).mulVec (F u)) := by
    by_cases hy : y ∈ O
    · obtain ⟨F,hF⟩ := D0110ExteriorFiber.exteriorFiber hm A g hk H h D hc hD T E ha hw
        y hy.1 (B.F y) (B.unitary y hy.2)
      exact ⟨F,fun _ => hF⟩
    · obtain ⟨E',he'⟩ := adaptedExists hk y
      obtain ⟨b,hb⟩ := fiber_unitary h y
      obtain ⟨F,_⟩ := D0110ExteriorFiber.exteriorFiber hm A g hk H h D hc hD T E' ha hw
        y he' b hb
      exact ⟨F,fun he => (hy he).elim⟩
  choose F hF using point
  refine ⟨{
    F := F
    unitary := (P.near ho h0).mono fun _ hz => (hF _ hz.2).2.2.1
    grade := (P.near ho h0).mono fun _ hz => (hF _ hz.2).2.2.2
    clifford := (P.near ho h0).mono fun _ hz => (hF _ hz.2).2.1
    connection := ?_ }⟩
  let V := P.e.source ∩ P.e ⁻¹' O
  have hv : IsOpen V := P.preimage_open ho
  have hv0 : (0 : X (2*A.n)) ∈ V := ⟨P.mem,h0⟩
  have coeff (U : Set M) (hu : IsOpen U) (_ : U ⊆ O) (t : Sec W) (ht : W.SectionOn U t)
      (z : X (2*A.n)) (hz : z ∈ V) (hy : P.e z ∈ U) :
      ContDiffAt ℝ ∞ (B.read t) z ∧ ∀ i,
        B.F (P.e z) (covD D t (P.e z) (P.push z (Pi.single i 1))) =
          pd i (B.read t) z + (B.coeff D i z).mulVec (B.read t z) :=
    ⟨B.read_smooth hz.1 hz.2.2 hu hy ht,
      B.coordinate (unitary_local hc) hz.1 hz.2.2 hu hy ht⟩
  have der := D0110ExteriorDerivative.exteriorDerivative hm A g hk H h D hc hD T E ha hw
    B.F F O ho inter_subset_left (fun y hy => (hF y hy).1) (fun y hy => (hF y hy).2.1)
    P.e V hv hv0 (P.smooth.mono inter_subset_left) (fun _ hz => hz.2) (B.coeff D) coeff
  intro U hu hx s hs
  have hs' : T.E.SectionOn (U ∩ O) s :=
    fun a i => (hs a i).mono fun _ hy => ⟨hy.1.1,hy.2⟩
  have ds := der (U ∩ O) (hu.inter ho) inter_subset_right s hs'
  refine ⟨(ds 0 hv0 ⟨hx,h0⟩).1,?_⟩
  filter_upwards [P.near (hu.inter ho) ⟨hx,h0⟩] with z hz
  intro i
  have hi := (ds z ⟨hz.1,hz.2.2⟩ hz.2).2 i
  rw [UnitaryGauge.conn_eq A.dimension,transport_matrix]
  change F (P.e z) (covD T.K.D s (P.e z) (P.axes i (P.e z))) = _ +
    ((1 : Spin.Mat (2*A.n)) ⊗ₖ B.coeff D i z +
      KahlerLift.liftedForm (even_two_mul A.n)
        (cast (congrArg KahlerLift.CM A.dimension) (tangentConn P E i z)) ⊗ₖ
          (1 : Coef W.rank)).mulVec (F (P.e z) (s (P.e z)))
  rw [tangentConn,Patch.axes,P.axis_eq hz.1]
  exact hi

end Coframe

/-- Normal spin coordinates for the canonical exterior module, with
ungraded coefficient bundle and the curvature of the induced determinant. -/
theorem canonicalLocalSpin : Specs.IndexGeometry.GEO12.D0110Radial.canonicalLocalSpin := by
  intro M hm A g hk W H h D hc hD T x
  rcases Nat.eq_zero_or_pos A.n with ha | ha
  · exact canonicalLocalSpin_zero T ha x
  rcases Nat.eq_zero_or_pos W.rank with hw | hw
  · exact Coframe.canonicalLocalSpin_rank_zero T hk hc hw x
  have hd : 1 ≤ M.dim := by rw [A.dimension]; omega
  obtain ⟨P,E,B,hx,hn,hr,hB⟩ := Coframe.exists_frames T.K hd hk hc x
  subst x
  obtain ⟨F⟩ := Coframe.exterior_frame hm hk H hc hD T ha hw P E hn hr B hB
  exact Coframe.of_frame T P E hk hn hr hc B hB F

end IndexGeometry.GEO12.D0110Radial
