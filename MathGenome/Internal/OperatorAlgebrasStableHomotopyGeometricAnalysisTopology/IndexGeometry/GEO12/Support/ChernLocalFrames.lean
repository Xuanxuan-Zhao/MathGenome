import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ChernLocalFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParallelFrames
import Batteries.Tactic.OpenPrivate
noncomputable section
open scoped Manifold Matrix ContDiff Topology
open Filter Set
namespace IndexGeometry.GEO12.ChernLocalFrames
open Geometry Characteristic Transport.Native TensorCalculus
open private covSum from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParallelFrames
set_option maxHeartbeats 900000
variable {M : Manifold} {E : SmoothBundle M ℂ} {U V : Set M} {x : M}
variable (D : E.Connection) (b : FrameOn E U) (c : FrameOn E V)

theorem expand (v : E.fiber x) : ∑ j, b.coord x v j • col b j x = v := by
  apply (b.coord x).injective
  funext i
  simp [col,map_sum,Finset.sum_apply,Pi.single_apply]

theorem convertCoord (v : E.fiber x) :
    change b c x *ᵥ c.coord x v = b.coord x v := by
  conv_rhs => rw [← expand c v]
  funext i
  simp [change,Matrix.mulVec,dotProduct,map_sum,Finset.sum_apply,mul_comm]

theorem inverseChange (x : M) : change b c x * change c b x = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.one_mulVec]
  change change b c x *ᵥ c.coord x (col b j x) = _
  rw [convertCoord]
  simp [col]

theorem colSm (ho : V ⊆ U) (j : Fin E.rank) : E.SectionOn V (col b j) :=
  fun p i => (b.smooth j p i).mono (fun _ h => ⟨ho h.1,h.2⟩)

theorem smA (ho : IsOpen V) (hu : V ⊆ U) {X : TangentField M}
    (hX : VectorFieldOn M V X) (i j : Fin E.rank) :
    ScalarOn M V (fun y => A D b y (X y) i j) :=
  b.inverse V ho hu _ (D.smooth V ho _ _ (colSm b hu j) hX) i

def entryL (x : M) (i j : Fin E.rank) : Tangent M x →ₗ[ℝ] ℂ :=
  ((LinearMap.proj i : (Fin E.rank → ℂ) →ₗ[ℂ] ℂ).comp
    (b.coord x).toLinearMap).restrictScalars ℝ |>.comp (D.D (col b j) x)

theorem formula (ho : IsOpen V) (hu : V ⊆ U) {s : Sec E} (hs : E.SectionOn V s)
    (hx : x ∈ V) (v : Tangent M x) (i : Fin E.rank) :
    b.coord x (covD D s x v) i =
      diff (fun y => b.coord y (s y) i) x v + (A D b x v *ᵥ b.coord x (s x)) i := by
  let f (j) (y : M) := b.coord y (s y) j
  let u (j : Fin E.rank) : Sec E := fun y => f j y • col b j y
  have hf (j) : ScalarOn M V (f j) := b.inverse _ ho hu s hs j
  have hs' (j) : E.SectionOn V (u j) := by
    intro p k y hy
    simp only [u,map_smul,Pi.smul_apply,smul_eq_mul]
    exact (((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp y
      ((hf j).contMDiffAt (ho.mem_nhds hy.1))).clm_apply
      ((colSm b hu j p k).contMDiffAt ((ho.inter (E.opened p)).mem_nhds hy))).contMDiffWithinAt
  have e := (covSum D ho u hs' Finset.univ).2 x hx v
  rw [show (fun y => ∑ j, u j y) = s from funext fun y => expand b (s y)] at e
  have term (j) : covD D (u j) x v =
      diff (f j) x v • col b j x + f j x • covD D (col b j) x v :=
    D.leibniz V ho _ _ (hf j) (colSm b hu j) x hx v
  rw [e,map_sum,Finset.sum_apply]
  simp only [term,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib]
  simp [col,Pi.single_apply,A,Matrix.mulVec,dotProduct,f,mul_comm]

abbrev CD (x : M) (f : M → ℂ) := MDifferentiableAt M.model 𝓘(ℝ,ℂ) f x
variable {f g : M → ℂ}

theorem cadd (hf : CD x f) (hg : CD x g) (v : Tangent M x) :
    diff (fun y => f y + g y) x v = diff f x v + diff g x v :=
  congrArg (fun a : Tangent M x →L[ℝ] ℂ => a v) (mvfderiv_add hf hg)

theorem cmul (hf : CD x f) (hg : CD x g) (v : Tangent M x) :
    diff (fun y => f y * g y) x v = diff f x v * g x + f x * diff g x v := by
  have h : HasMFDerivAt M.model 𝓘(ℝ,ℂ) (fun y => f y * g y) x
      (f x • mvfderiv M.model g x + g x • mvfderiv M.model f x) := by
    refine ⟨hf.continuousAt.mul hg.continuousAt, ?_⟩
    convert! hf.hasMFDerivAt.2.mul hg.hasMFDerivAt.2 using 1
    all_goals simp [mvfderiv] <;> rfl
  rw [mul_comm _ (g x), add_comm]
  exact congrArg (fun a : Tangent M x →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) (f x * g x) => a v) h.mfderiv

theorem cdOf (ho : IsOpen V) (hx : x ∈ V) (hf : ScalarOn M V f) : CD x f :=
  (hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)

theorem csum {n : ℕ} (s : Finset (Fin n)) (f : Fin n → M → ℂ)
    (hf : ∀ i, CD x (f i)) (v : Tangent M x) :
    diff (fun y => ∑ i ∈ s, f i y) x v = ∑ i ∈ s, diff (f i) x v := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,diff,mfderiv_const]; rfl
  | @insert i s hi ih =>
    have hh : CD x (fun y => ∑ j ∈ s, f j y) := by
      rw [show (fun y => ∑ j ∈ s, f j y) = ∑ j ∈ s, f j from funext fun y => (Finset.sum_apply ..).symm]
      exact MDifferentiableAt.sum fun j _ => hf j
    simp only [Finset.sum_insert hi,cadd (hf i) hh,ih]

theorem actC (ho : IsOpen V) (hf : ScalarOn M V f)
    {X : TangentField M} (hX : VectorFieldOn M V X) :
    ScalarOn M V (fun y => diff f y (X y)) := by
  intro y hy
  have ht := (hf.contMDiffAt (ho.mem_nhds hy)).contMDiffAt_tangentMap
    (X := (⟨y, X y⟩ : TangentBundle M.model M)) (m := ∞) (by simp)
  exact ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ,ℂ) (n := ∞)).contMDiffAt.comp y
    (ht.comp y (hX.contMDiffAt (ho.mem_nhds hy)))).contMDiffWithinAt

theorem project (hf : CD x f) (L : ℂ →L[ℝ] ℝ) (v : Tangent M x) :
    L (diff f x v) = d (L ∘ f) x v := by
  unfold d
  rw [mfderiv_comp_apply x L.differentiable.differentiableAt.mdifferentiableAt hf,
    mfderiv_eq_fderiv,L.fderiv]
  rfl

theorem commC (ho : IsOpen V) (hx : x ∈ V) (hf : ScalarOn M V f)
    {X Y : TangentField M} (hX : VectorFieldOn M V X) (hY : VectorFieldOn M V Y) :
    diff (fun y => diff f y (Y y)) x (X x) - diff (fun y => diff f y (X y)) x (Y x) =
      diff f x (bracket X Y x) := by
  have aux (L : ℂ →L[ℝ] ℝ) :
      L (diff (fun y => diff f y (Y y)) x (X x) - diff (fun y => diff f y (X y)) x (Y x)) =
      L (diff f x (bracket X Y x)) := by
    have e (Z : TangentField M) : L ∘ (fun y => diff f y (Z y)) =ᶠ[𝓝 x] act Z (L ∘ f) :=
      eventuallyEq_of_mem (ho.mem_nhds hx) fun _ hy => project (cdOf ho hy hf) L _
    rw [map_sub,project (cdOf ho hx (actC ho hf hY)),project (cdOf ho hx (actC ho hf hX)),
      project (cdOf ho hx hf),d_congr (e Y),d_congr (e X)]
    exact act_commute ho hx (L.contMDiff.comp_contMDiffOn hf) hX hY
  exact Complex.ext (aux Complex.reCLM) (aux Complex.imCLM)

theorem coBracket (ho : IsOpen V) (hx : x ∈ V)
    {X Y : TangentField M} (hX : VectorFieldOn M V X) (hY : VectorFieldOn M V Y)
    (i : Fin M.dim) :
    d (fun y => coframe x i y (Y y)) x (X x) -
    d (fun y => coframe x i y (X y)) x (Y x) = coframe x i x (bracket X Y x) := by
  have e := coeff_bracket (show Smooth M M id from contMDiff_id) ho hx hX hY (patch_self id x) i
  have he (Z : TangentField M) : push id Z = Z := by funext y; simp [push,Transport.pushed,mfderiv_id]
  rw [he,he,he] at e
  exact e

theorem dExpand (ho : IsOpen V) (hu : V ⊆ U) (hx : x ∈ V)
    {Y : TangentField M} (hY : VectorFieldOn M V Y) (u : Tangent M x) (i j : Fin E.rank) :
    diff (fun y => A D b y (Y y) i j) x u =
    ∑ k, (coframe x k x (Y x) • diff (fun y => A D b y (coordField x k y) i j) x u +
      d (fun y => coframe x k y (Y y)) x u • A D b x (coordField x k x) i j) := by
  let W := V ∩ (extChartAt M.model x).source
  have hw : IsOpen W := ho.inter (isOpen_extChartAt_source x)
  have hp : x ∈ W := ⟨hx,mem_extChartAt_source x⟩
  let a (k) (y : M) := coframe x k y (Y y)
  let t (k) (y : M) := A D b y (coordField x k y) i j
  have ha (k) : DiffScalar x (a k) := diff_scalar_on hw hp
    (coframe_smooth k W hw inter_subset_right Y (hY.mono inter_subset_left))
  have ht (k) : CD x (t k) := cdOf hw hp (smA D b hw (inter_subset_left.trans hu)
    ((extend_smooth x (basis x k)).mono inter_subset_right) i j)
  have he : (fun y => A D b y (Y y) i j) =ᶠ[𝓝 x] fun y => ∑ k, a k y • t k y := by
    filter_upwards [hw.mem_nhds hp] with y hy
    exact (congrArg (entryL D b y i j) (coframe_span hy.2 (Y y))).symm.trans
      (by rw [map_sum]; simp only [map_smul]; rfl)
  unfold diff
  rw [he.mfderiv_eq]
  refine (csum Finset.univ (fun k y => a k y • t k y)
    (fun k => (ha k).smul (ht k)) u).trans ?_
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun l : Tangent M x →L[ℝ] ℂ => l u) (mvfderiv_smul (ha k) (ht k))

def B (x : M) (u v : Tangent M x) (i j : Fin E.rank) : ℂ :=
  ∑ k, coframe x k x v • diff (fun y => A D b y (coordField x k y) i j) x u

theorem expandExterior (ho : IsOpen V) (hu : V ⊆ U) (hx : x ∈ V)
    {X Y : TangentField M} (hX : VectorFieldOn M V X) (hY : VectorFieldOn M V Y)
    (i j : Fin E.rank) :
    diff (fun y => A D b y (Y y) i j) x (X x) - diff (fun y => A D b y (X y) i j) x (Y x) -
      A D b x (bracket X Y x) i j = B D b x (X x) (Y x) i j - B D b x (Y x) (X x) i j := by
  have he : A D b x (bracket X Y x) i j =
      ∑ k, coframe x k x (bracket X Y x) • A D b x (coordField x k x) i j := by
    exact (congrArg (entryL D b x i j) (coframe_span (mem_extChartAt_source x)
      (bracket X Y x))).symm.trans (by rw [map_sum]; simp only [map_smul]; rfl)
  rw [dExpand D b ho hu hx hY,dExpand D b ho hu hx hX,he]
  unfold B
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← coBracket ho hx hX hY,sub_smul]
  abel

theorem atCenter (hx : x ∈ U) (u v : Tangent M x) (i j : Fin E.rank) :
    dA D b x u v i j = B D b x u v i j - B D b x v u i j := by
  have e := expandExterior D b (b.opened.inter (isOpen_extChartAt_source x)) inter_subset_left
    ⟨hx,mem_extChartAt_source x⟩ ((extend_smooth x u).mono inter_subset_right)
    ((extend_smooth x v).mono inter_subset_right) i j
  have hz : A D b x 0 i j = 0 := map_zero (entryL D b x i j)
  rw [bracket_extend x u v x (mem_extChartAt_source x),hz,sub_zero,extend_self,extend_self] at e
  exact e

theorem exterior (ho : IsOpen V) (hu : V ⊆ U) (hx : x ∈ V)
    {X Y : TangentField M} (hX : VectorFieldOn M V X) (hY : VectorFieldOn M V Y) :
    dA D b x (X x) (Y x) =
      dm (fun y => A D b y (Y y)) x (X x) - dm (fun y => A D b y (X y)) x (Y x) -
        A D b x (bracket X Y x) := by
  ext i j : 1
  exact (atCenter D b (hu hx) _ _ i j).trans (expandExterior D b ho hu hx hX hY i j).symm

theorem linA (x : M) (u v : Tangent M x) (r : ℝ) :
    A D b x (u + r • v) = A D b x u + r • A D b x v := by
  ext i j : 1
  change entryL D b x i j (u + r • v) = _
  rw [map_add,map_smul]
  rfl

theorem linF (hx : x ∈ U) (u v w : Tangent M x) (r : ℝ) :
    F D b x (u + r • v) w = F D b x u w + r • F D b x v w := by
  have e : dA D b x (u + r • v) w = dA D b x u w + r • dA D b x v w := by
    ext i j : 1
    simp only [Matrix.add_apply,Matrix.smul_apply,atCenter D b hx,B,smul_sub,
      Finset.smul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [show ∀ (f : M → ℂ) z, diff f x z = mvfderiv M.model f x z from
      fun _ _ => rfl,map_add,map_smul,smul_add,add_smul,smul_assoc,smul_eq_mul,Complex.real_smul]
    push_cast
    ring
  unfold F
  rw [e,linA,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub]
  abel

theorem swapF (u v : Tangent M x) : F D b x u v = -F D b x v u := by
  unfold F dA
  abel

def dv {r : ℕ} (f : M → Fin r → ℂ) (x : M) (v : Tangent M x) :=
  fun i => diff (fun y => f y i) x v

theorem prodRule {n : ℕ} (P : M → Mat n) (z : M → Fin n → ℂ)
    (hp : ∀ i j, CD x (fun y => P y i j)) (hz : ∀ j, CD x (fun y => z y j))
    (u : Tangent M x) (i : Fin n) :
    CD x (fun y => (P y *ᵥ z y) i) ∧
    diff (fun y => (P y *ᵥ z y) i) x u =
      (dm P x u *ᵥ z x) i + (P x *ᵥ dv z x u) i := by
  let t (j : Fin n) (y : M) := P y i j * z y j
  have ht (j) : CD x (t j) :=
    ((ContinuousLinearMap.mul ℝ ℂ).differentiable.differentiableAt.mdifferentiableAt.comp x
      (hp i j)).clm_apply (hz j)
  constructor
  · change CD x (fun y => ∑ j, t j y)
    rw [show (fun y => ∑ j, t j y) = ∑ j, t j from funext fun y => (Finset.sum_apply ..).symm]
    exact MDifferentiableAt.sum fun j _ => ht j
  refine (csum Finset.univ t ht u).trans ?_
  simp only [Matrix.mulVec,dotProduct,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => cmul (hp i j) (hz j) u

def coords (s : Sec E) (y : M) := b.coord y (s y)

theorem first (ho : IsOpen V) (hu : V ⊆ U) {s : Sec E} (hs : E.SectionOn V s)
    (hx : x ∈ V) (X : TangentField M) :
    b.coord x (bundleNabla D X s x) =
      dv (coords b s) x (X x) + A D b x (X x) *ᵥ coords b s x :=
  funext (formula D b ho hu hs hx _)

theorem second (ho : IsOpen V) (hu : V ⊆ U) {s : Sec E} (hs : E.SectionOn V s)
    (hx : x ∈ V) (X : TangentField M) {Y : TangentField M} (hY : VectorFieldOn M V Y) :
    b.coord x (bundleNabla D X (bundleNabla D Y s) x) =
      dv (fun y => dv (coords b s) y (Y y)) x (X x) +
      (dm (fun y => A D b y (Y y)) x (X x) *ᵥ coords b s x +
        A D b x (Y x) *ᵥ dv (coords b s) x (X x)) +
      A D b x (X x) *ᵥ (dv (coords b s) x (Y x) + A D b x (Y x) *ᵥ coords b s x) := by
  have ht : E.SectionOn V (bundleNabla D Y s) := D.smooth V ho s Y hs hY
  rw [first D b ho hu ht hx,← first D b ho hu hs hx Y]
  apply congrArg₂ (· + ·) _ rfl
  funext i
  let z := coords b s
  let P := fun y => A D b y (Y y)
  have hz (j) : ScalarOn M V (fun y => z y j) := b.inverse V ho hu s hs j
  have h := prodRule P z (fun i j => cdOf ho hx (smA D b ho hu hY i j))
    (fun j => cdOf ho hx (hz j)) (X x) i
  have he : (fun y => coords b (bundleNabla D Y s) y i) =ᶠ[𝓝 x]
      fun y => dv z y (Y y) i + (P y *ᵥ z y) i :=
    eventuallyEq_of_mem (ho.mem_nhds hx) fun _ hy => formula D b ho hu hs hy _ i
  have eqD {p q : M → ℂ} (h : p =ᶠ[𝓝 x] q) : diff p x (X x) = diff q x (X x) := by
    unfold diff
    rw [h.mfderiv_eq]
    rfl
  exact (eqD he).trans ((cadd (cdOf ho hx (actC ho (hz i) hY)) h.1 (X x)).trans
    (congrArg (_ + ·) h.2))

theorem curv (ho : IsOpen V) (hu : V ⊆ U) {s : Sec E} (hs : E.SectionOn V s)
    (hx : x ∈ V) {X Y : TangentField M} (hX : VectorFieldOn M V X)
    (hY : VectorFieldOn M V Y) :
    b.coord x (bundleCurvature D X Y s x) =
      F D b x (X x) (Y x) *ᵥ b.coord x (s x) := by
  have e : dv (fun y => dv (coords b s) y (Y y)) x (X x) -
      dv (fun y => dv (coords b s) y (X y)) x (Y x) = dv (coords b s) x (bracket X Y x) :=
    funext fun i => commC ho hx (b.inverse V ho hu s hs i) hX hY
  unfold bundleCurvature F
  rw [map_sub,map_sub,second D b ho hu hs hx X hY,second D b ho hu hs hx Y hX,
    first D b ho hu hs hx,exterior D b ho hu hx hX hY,← e]
  simp only [coords,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.mulVec_add,Matrix.mulVec_mulVec]
  abel

theorem gauge (hx : x ∈ U) (hy : x ∈ V) (v : Tangent M x) :
    A D c x v = change c b x * A D b x v * change b c x +
      change c b x * dm (change b c) x v := by
  have e : change b c x * A D c x v = dm (change b c) x v + A D b x v * change b c x := by
    ext i j : 1
    change (change b c x *ᵥ c.coord x (covD D (col c j) x v)) i = _
    rw [convertCoord]
    exact formula D b (b.opened.inter c.opened) inter_subset_left (colSm c inter_subset_right j)
      ⟨hx,hy⟩ v i
  rw [Matrix.mul_assoc,← Matrix.mul_add,add_comm,← e,← Matrix.mul_assoc,inverseChange,Matrix.one_mul]

theorem conjugate (hx : x ∈ U) (hy : x ∈ V) (u v : Tangent M x) :
    F D c x u v = change c b x * F D b x u v * change b c x := by
  let W := (U ∩ V) ∩ (extChartAt M.model x).source
  have ho : IsOpen W := (b.opened.inter c.opened).inter (isOpen_extChartAt_source x)
  have hp : x ∈ W := ⟨⟨hx,hy⟩,mem_extChartAt_source x⟩
  have h₁ : W ⊆ U := fun _ h => h.1.1
  have h₂ : W ⊆ V := fun _ h => h.1.2
  have h (s : Sec E) (hs : E.SectionOn W s) {T : Set M} (a : FrameOn E T) (ha : W ⊆ T) :
      a.coord x (bundleCurvature D (extend x u) (extend x v) s x) =
        F D a x u v *ᵥ a.coord x (s x) := by
    simpa only [extend_self] using curv D a ho ha hs hp
      ((extend_smooth x u).mono inter_subset_right) ((extend_smooth x v).mono inter_subset_right)
  apply Matrix.ext_of_mulVec_single
  intro j
  have hc : c.coord x (col c j x) = Pi.single j 1 := by simp [col]
  rw [← hc,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,convertCoord,
    ← h _ (colSm c h₂ j) b h₁,convertCoord,h _ (colSm c h₂ j) c h₂]

theorem skew (h : E.Metric) (hc : Integration.Compatible D h)
    (hb : ∀ x ∈ U, ∀ i j, h.h x (col b i x) (col b j x) = if i = j then 1 else 0)
    (hx : x ∈ U) (v : Tangent M x) : (A D b x v)ᴴ = -A D b x v := by
  have rep (z : E.fiber x) (i : Fin E.rank) : h.h x z (col b i x) = b.coord x z i := by
    let L : E.fiber x →ₗ[ℂ] ℂ :=
      { toFun := fun w => h.h x w (col b i x)
        map_add' := fun _ _ => h.add x _ _ _
        map_smul' := fun _ _ => h.linear x _ _ _ }
    change L z = _
    conv_lhs => rw [← expand b z,map_sum]
    simp [L,h.linear,hb x hx]
  ext i j : 1
  have eqn (L : ℂ →L[ℝ] ℝ) :
      L (A D b x v i j + star (A D b x v j i)) = 0 := by
    have e := ParallelFrames.localCompatible hc b.opened hx
      (colSm b Subset.rfl j) (colSm b Subset.rfl i) L v
    have he : (fun y => L (h.h y (col b j y) (col b i y))) =ᶠ[𝓝 x]
        (fun _ => L (if j = i then 1 else 0)) :=
      eventuallyEq_of_mem (b.opened.mem_nhds hx) fun y hy => congrArg L (hb y hy j i)
    rw [d_congr he,rep,h.hermitian x _ (col b j x),rep] at e
    rw [map_add]
    exact e.symm.trans (by unfold d; rw [mfderiv_const]; rfl)
  have e : A D b x v i j + star (A D b x v j i) = 0 :=
    Complex.ext (eqn Complex.reCLM) (eqn Complex.imCLM)
  exact eq_neg_of_add_eq_zero_right e

theorem originalF (x : M) (u v : Tangent M x) :
    bundleMatrix D x u v = F D (original E x) x u v := by
  let a := original E x
  have ho := a.opened.inter (isOpen_extChartAt_source (I := M.model) x)
  ext i j : 1
  have e := curv D a ho inter_subset_left (colSm a inter_subset_left j)
    ⟨E.covers x,mem_extChartAt_source x⟩
    ((extend_smooth x u).mono inter_subset_right) ((extend_smooth x v).mono inter_subset_right)
  rw [extend_self,extend_self,show a.coord x (col a j x) = Pi.single j 1 by simp [col],
    Matrix.mulVec_single_one] at e
  let z := a.coord x (bundleCurvature D (extend x u) (extend x v) (col a j) x) i
  change (z.re : ℂ) + Complex.I * (z.im : ℂ) = _
  rw [mul_comm,Complex.re_add_im]
  exact congrFun e i

theorem frameLaws : frameLawsType := by
  intro M E U D b
  exact {
    linear := fun x _ => linA D b x
    smooth := fun _ ho hu _ hX => smA D b ho hu hX
    derivative := fun _ ho hu _ hs _ hx => formula D b ho hu hs hx
    overlap := fun c x hx hy => ⟨inverseChange b c x,inverseChange c b x,
      gauge D b c hx hy,conjugate D b c hx hy⟩
    skew := fun h hc hb _ hx => skew D b h hc hb hx
    exterior := fun _ ho hu _ _ hX hY _ hx => exterior D b ho hu hx hX hY
    tensor := fun _ hx u v w r => ⟨linF D b hx u v w r,swapF D b u v⟩
    curvature := fun _ ho hu _ _ hX hY _ hs _ hx => curv D b ho hu hs hx hX hY
    comparison := fun x hx u v => (originalF D x u v).trans
      (conjugate D b (original E x) hx (E.covers x) u v)
  }
end IndexGeometry.GEO12.ChernLocalFrames
