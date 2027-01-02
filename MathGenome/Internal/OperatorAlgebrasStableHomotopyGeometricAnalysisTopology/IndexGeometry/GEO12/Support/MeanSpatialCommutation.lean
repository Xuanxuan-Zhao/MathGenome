import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanSpatialCommutation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow
open IndexGeometry.GEO12.MeanBounds IndexGeometry.GEO12.TensorCalculus
open IndexGeometry.GEO12.Transport.Native Set Filter
namespace IndexGeometry.GEO12.MeanSpatialCommutation
set_option maxHeartbeats 800000
variable {M : Manifold} {m : ℕ} {x : M} {U : Set M} {X Y Z W : TangentField M}
variable (g : RiemannianMetric M) {B : BilinearField M}

def Sym (U : Set M) (B : BilinearField M) :=
  ∀ x ∈ U, ∀ u v, B x u v = B x v u

def ev (B : BilinearField M) (Y Z : TangentField M) (x : M) := B x (Y x) (Z x)

def db (B : BilinearField M) (X Y Z : TangentField M) (x : M) :=
  act X (ev B Y Z) x - ev B (nabla g X Y) Z x - ev B Y (nabla g X Z) x

lemma db_swap (ho : IsOpen U) (hx : x ∈ U) (hs : Sym U B) (X Y Z : TangentField M) :
    db g B X Y Z x = db g B X Z Y x := by
  have e : ev B Y Z =ᶠ[𝓝 x] ev B Z Y :=
    eventuallyEq_of_mem (ho.mem_nhds hx) fun y hy => hs y hy _ _
  unfold db act
  rw [d_congr e]
  unfold ev
  rw [hs x hx (nabla g X Y x), hs x hx (Y x)]
  ring

def lastD (B : BilinearField M) (X Y : TangentField M) (x : M) : Cotangent M x :=
  covectorD g X (fun y => B y (Y y)) x - B x (nabla g X Y x)

lemma db_last (ho : IsOpen U) (hx : x ∈ U) (hb : bilinearOn U B)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    db g B X Y Z x = lastD g B X Y x (Z x) := by
  have ha : CovectorFieldOn M U (fun y => B y (Y y)) :=
    fun V hv hsub A hA => hb V hv hsub _ _ (hY.mono hsub) hA
  rw [lastD, LinearMap.sub_apply, covectorD_eval g ho hx ha hX hZ]
  unfold dualD db act ev
  ring

lemma db_eq (ho : IsOpen U) (hx : x ∈ U) (hb : bilinearOn U B) (hs : Sym U B)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    db g B X Y Z x = bilinearD g B x (X x) (Y x) (Z x) := by
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source (I := M.model) x)
  have hy : x ∈ V := ⟨hx, mem_extChartAt_source x⟩
  have b : bilinearOn V B := fun S o s => hb S o (s.trans inter_subset_left)
  have s : Sym V B := fun y h => hs y h.1
  have e (z) : VectorFieldOn M V (extend x z) := (extend_smooth x z).mono inter_subset_right
  have a : VectorFieldOn M V X := hX.mono inter_subset_left
  have c : VectorFieldOn M V Y := hY.mono inter_subset_left
  rw [db_last g hv hy b a c (hZ.mono inter_subset_left), ← extend_self x (Z x)]
  rw [← db_last g hv hy b a c (e _), db_swap g hv hy s,
    db_last g hv hy b a (e _) c, ← extend_self x (Y x),
    ← db_last g hv hy b a (e _) (e _), db_swap g hv hy s]
  simp only [db, act, ev, nabla, extend_self, bilinearD]
  rfl


lemma db_smooth (ho : IsOpen U) (hb : bilinearOn U B)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) (hZ : VectorFieldOn M U Z) :
    ScalarOn M U (db g B X Y Z) :=
  ((directional_smooth ho (hb U ho Subset.rfl _ _ hY hZ) hX).sub
    (hb U ho Subset.rfl _ _ (nabla_smooth g ho hX hY) hZ)).sub
    (hb U ho Subset.rfl _ _ hY (nabla_smooth g ho hX hZ))

lemma db_field (ho : IsOpen U) (hb : bilinearOn U B) (hs : Sym U B)
    (hX : VectorFieldOn M U X) :
    ∃ C : BilinearField M, bilinearOn U C ∧ ∀ y ∈ U, ∀ u v,
      C y u v = bilinearD g B y (X y) u v := by
  classical
  have aux (y : M) : ∃ C : Tangent M y →ₗ[ℝ] Cotangent M y,
      y ∈ U → ∀ u v, C u v = bilinearD g B y (X y) u v := by
    by_cases hy : y ∈ U
    · let V := U ∩ (extChartAt M.model y).source
      have hv : IsOpen V := ho.inter (isOpen_extChartAt_source (I := M.model) y)
      have hm : y ∈ V := ⟨hy, mem_extChartAt_source y⟩
      have b : bilinearOn V B := fun S o s => hb S o (s.trans inter_subset_left)
      have s : Sym V B := fun z h => hs z h.1
      have e (z) : VectorFieldOn M V (extend y z) := (extend_smooth y z).mono inter_subset_right
      have a : VectorFieldOn M V X := hX.mono inter_subset_left
      let L := fun u => lastD g B X (extend y u) y
      have he (u v : Tangent M y) : db g B X (extend y u) (extend y v) y = L u v := by
        rw [db_last g hv hm b a (e u) (e v), extend_self]
      have sym (u v) : L u v = L v u := by rw [← he, ← he, db_swap g hv hm s]
      refine ⟨{ toFun := L
                map_add' := ?_
                map_smul' := ?_ }, ?_⟩
      · intro u v
        apply LinearMap.ext
        intro w
        change L (u+v) w = L u w + L v w
        rw [sym, map_add, sym w u, sym w v]
      · intro c v
        apply LinearMap.ext
        intro w
        change L (c • v) w = c • L v w
        rw [sym, map_smul, sym w v]
      · intro _ u v
        change L u v = _
        rw [← he, db_eq g hv hm b s a (e u) (e v), extend_self, extend_self]
    · exact ⟨0, fun h => (hy h).elim⟩
  choose C hc using aux
  refine ⟨C, ?_, hc⟩
  intro V hv hsub Y Z hY hZ
  have b : bilinearOn V B := fun S o s => hb S o (s.trans hsub)
  apply (db_smooth g hv b (hX.mono hsub) hY hZ).congr
  intro y hy
  exact (hc y (hsub hy) _ _).trans
    (db_eq g hv hy b (fun z hz => hs z (hsub hz)) (hX.mono hsub) hY hZ).symm

def ddb (B : BilinearField M) (X Y Z W : TangentField M) (x : M) :=
  act X (db g B Y Z W) x - db g B (nabla g X Y) Z W x -
    db g B Y (nabla g X Z) W x - db g B Y Z (nabla g X W) x

lemma twice (ho : IsOpen U) (hx : x ∈ U) (hb : bilinearOn U B)
    (_hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) (hW : VectorFieldOn M U W) :
    act X (db g B Y Z W) x = act X (act Y (ev B Z W)) x -
      act X (ev B (nabla g Y Z) W) x - act X (ev B Z (nabla g Y W)) x := by
  have a : DiffScalar x (act Y (ev B Z W)) :=
    diff_scalar_on ho hx (directional_smooth ho (hb U ho Subset.rfl _ _ hZ hW) hY)
  have b : DiffScalar x (ev B (nabla g Y Z) W) :=
    diff_scalar_on ho hx (hb U ho Subset.rfl _ _ (nabla_smooth g ho hY hZ) hW)
  have c : DiffScalar x (ev B Z (nabla g Y W)) :=
    diff_scalar_on ho hx (hb U ho Subset.rfl _ _ hZ (nabla_smooth g ho hY hW))
  exact (d_sub (a.sub b) c (X x)).trans (congrArg (· - _) (d_sub a b (X x)))

lemma comm (ho : IsOpen U) (hx : x ∈ U) (hb : bilinearOn U B)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) (hW : VectorFieldOn M U W) :
    ddb g B X Y Z W x - ddb g B Y X Z W x =
      -B x (curvature g X Y Z x) (W x) - B x (Z x) (curvature g X Y W x) := by
  have e : db g B (bracket X Y) Z W x =
      db g B (nabla g X Y) Z W x - db g B (nabla g Y X) Z W x := by
    have a := diff_of_smooth ho hx (nabla_smooth g ho hX hY)
    have b := diff_of_smooth ho hx (nabla_smooth g ho hY hX)
    have h (V : TangentField M) (hv : VectorFieldOn M U V) :
        nabla g (bracket X Y) V x = nabla g (nabla g X Y) V x - nabla g (nabla g Y X) V x := by
      rw [← nabla_sub_left g a b (diff_of_smooth ho hx hv)]
      unfold nabla
      exact congrArg (leviCivita g V x) (torsionFree M g U ho _ _ hX hY x hx).symm
    unfold db act ev
    rw [h Z hZ, h W hW, ← torsionFree M g U ho _ _ hX hY x hx]
    have ds (a : M → ℝ) (u v : Tangent M x) : d a x (u-v) = d a x u - d a x v := map_sub (mvfderiv M.model a x) _ _
    simp only [ds, map_sub, LinearMap.sub_apply]
    ring
  have ha : ScalarOn M U (ev B Z W) := hb U ho Subset.rfl _ _ hZ hW
  have ac := act_commute ho hx ha hX hY
  unfold ddb
  rw [twice g ho hx hb hX hY hZ hW, twice g ho hx hb hY hX hZ hW]
  simp only [db, ev, curvature, map_sub, LinearMap.sub_apply] at e ac ⊢
  linarith only [ac,e]
variable {f n : M → Ambient m}
abbrev Reg (U : Set M) (f : M → Ambient m) := ContMDiffOn M.model 𝓘(ℝ, Ambient m) ∞ f U
def D (X : TangentField M) (f : M → Ambient m) (x : M) := differential f x (X x)

lemma regD (ho : IsOpen U) (hf : Reg U f) (hX : VectorFieldOn M U X) : Reg U (D X f) := by
  intro y hy
  have ht := (hf.contMDiffAt (ho.mem_nhds hy)).contMDiffAt_tangentMap
    (X := (⟨y, X y⟩ : TangentBundle M.model M)) (m := ∞) (by simp)
  exact ((contMDiff_snd_tangentBundle_modelSpace (Ambient m) 𝓘(ℝ, Ambient m) (n := ∞)).contMDiffAt.comp y
    (ht.comp y (hX.contMDiffAt (ho.mem_nhds hy)))).contMDiffWithinAt

lemma regPair (hf : Reg U f) (hn : Reg U n) : ScalarOn M U (fun y => ⟪f y,n y⟫_ℝ) :=
  fun y hy => (contDiff_inner (𝕜 := ℝ) (E := Ambient m) (n := ∞)).contMDiff.contMDiffAt.comp_contMDiffWithinAt y
    ((hf.prodMk_space hn) y hy)

lemma pairD (ho : IsOpen U) (hx : x ∈ U) (hf : Reg U f) (hn : Reg U n) (X : TangentField M) :
    act X (fun y => ⟪f y,n y⟫_ℝ) x = ⟪f x,D X n x⟫_ℝ + ⟪D X f x,n x⟫_ℝ := by
  have a := ((hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
  have b := ((hn.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
  have e : HasMFDerivAt M.model 𝓘(ℝ, ℝ) (fun y => ⟪f y,n y⟫_ℝ) x
      ((fderivInnerCLM ℝ (f x,n x)).comp ((mvfderiv M.model f x).prod (mvfderiv M.model n x))) := by
    refine ⟨(regPair hf hn).continuousOn.continuousAt (ho.mem_nhds hx), ?_⟩
    convert! a.2.inner ℝ b.2 using 1
    all_goals simp
    all_goals rfl
  rw [act, d, e.mfderiv]
  rfl

lemma flat (ho : IsOpen U) (hx : x ∈ U) (hf : Reg U f)
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    D X (D Y f) x - D Y (D X f) x = D (bracket X Y) f x := by
  apply ext_inner_right ℝ
  intro w
  have e {a : M → Ambient m} (ha : Reg U a) (Z : TangentField M) (y) (hy : y ∈ U) :
      act Z (fun z => ⟪a z,w⟫_ℝ) y = ⟪D Z a y,w⟫_ℝ := by
    rw [pairD ho hy ha (n := fun _ => w) contMDiffOn_const]
    have z : D Z (fun _ => w) y = 0 := by rw [D,differential,mfderiv_const]; rfl
    rw [z,inner_zero_right,zero_add]
  have a (Z : TangentField M) : act Z (fun z => ⟪f z,w⟫_ℝ) =ᶠ[𝓝 x]
      fun y => ⟪D Z f y,w⟫_ℝ := eventuallyEq_of_mem (ho.mem_nhds hx) (e hf Z)
  have h := act_commute ho hx (regPair hf (n := fun _ => w) contMDiffOn_const) hX hY
  rw [e hf _ x hx] at h
  rw [inner_sub_left, ← e (regD ho hf hY) X x hx, ← e (regD ho hf hX) Y x hx]
  have e' (Z : TangentField M) (v : Tangent M x) : d (act Z (fun z => ⟪f z,w⟫_ℝ)) x v =
      d (fun y => ⟪D Z f y,w⟫_ℝ) x v := by
    unfold d
    rw [(a Z).mfderiv_eq]
    rfl
  exact (congrArg₂ (· - ·) (e' Y (X x)).symm (e' X (Y x)).symm).trans h

lemma dif (f : M → Ambient m) (y : M) (v : Tangent M y) : differential f y v = mvfderiv M.model f y v := rfl
def shape (f n : M → Ambient m) : BilinearField M := fun y =>
  { toFun := fun v =>
      { toFun := fun w => -⟪differential f y w,differential n y v⟫_ℝ
        map_add' := by intros; simp [dif,inner_add_left]; exact add_comm _ _
        map_smul' := by intros; simp [dif,real_inner_smul_left] }
    map_add' := by intros; ext; simp [dif,inner_add_right]; exact add_comm _ _
    map_smul' := by intros; ext; simp [dif,real_inner_smul_right] }

def projForm (f : M → Ambient m) (c : Ambient m) : OneForm M := fun y =>
  { toFun := fun v => ⟪differential f y v,c⟫_ℝ
    map_add' := by intros; simp [dif, inner_add_left]
    map_smul' := by intros; simp [dif, real_inner_smul_left] }

variable (g : RiemannianMetric M)
lemma jet1 (i j u : Tangent M x) :
    jet g f n 1 x ![i,j,u] =
    d (fun y => flowSecondForm f y (n y) (extend x j y) (extend x u y)) x i -
    flowSecondForm f x (n x) (leviCivita g (extend x j) x i) u -
    flowSecondForm f x (n x) j (leviCivita g (extend x u) x i) := by
  simp [jet, MeanBounds.covD, Fin.sum_univ_two, Fin.tail, Function.update, sub_add_eq_sub_sub]

lemma jet2 (i j u v : Tangent M x) :
    jet g f n 2 x ![i,j,u,v] =
    d (fun y => jet g f n 1 y ![extend x j y, extend x u y, extend x v y]) x i -
    jet g f n 1 x ![leviCivita g (extend x j) x i,u,v] -
    jet g f n 1 x ![j,leviCivita g (extend x u) x i,v] -
    jet g f n 1 x ![j,u,leviCivita g (extend x v) x i] := by
  rw [jet]
  let J (y : M) (a b c : Tangent M y) := jet g f n 1 y ![a,b,c]
  have h (y : M) (V : Fin (2+1) → Tangent M y) :
      jet g f n 1 y V = J y (V 0) (V 1) (V 2) := by
    apply congrArg (jet g f n 1 y)
    funext k
    fin_cases k <;> rfl
  simp [MeanBounds.covD, Fin.sum_univ_three, Fin.tail, Function.update, sub_add_eq_sub_sub,h]

open MeanVariation
open private L codim from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
lemma parallelNormal {f : M → Ambient m} (hf : hypersurface f) {x : M}
    {n : Ambient m} (hn : unitNormal f x n) (w : Ambient m)
    (hw : ∀ v, ⟪differential f x v,w⟫_ℝ = 0) : w = ⟪n,w⟫_ℝ • n := by
  let K := (LinearMap.range (L f x))ᗮ
  have memK (u : Ambient m) (hu : ∀ v, ⟪differential f x v,u⟫_ℝ = 0) : u ∈ K := by
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v,rfl⟩
    exact hu v
  let a : K := ⟨n,memK n hn.2⟩
  have ha : a ≠ 0 := by
    intro h
    have e : n = 0 := congrArg Subtype.val h
    simpa [e] using hn.1
  have hv : (⟨w,memK w hw⟩ : K) ∈ Submodule.span ℝ {a} := by
    rw [(finrank_eq_one_iff_of_nonzero a ha).mp (codim hf x)]
    trivial
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hv
  have e : w = c • n := congrArg Subtype.val hc.symm
  rw [e,real_inner_smul_right,real_inner_self_eq_norm_sq,hn.1,one_pow,mul_one]

def Iso (f : M → Ambient m) := ∀ y u v, g.g y u v = ⟪differential f y u,differential f y v⟫_ℝ

lemma normalReg (hf : hypersurface f) (hi : Iso g f)
    (hc : ContinuousAt n x) (hn : ∀ᶠ y in 𝓝 x, unitNormal f y (n y)) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Reg U n ∧ ∀ y ∈ U, unitNormal f y (n y) := by
  let c := n x
  let A := raised g (projForm f c)
  let r := fun y => c - D A f y
  have ha : VectorFieldOn M univ A := by
    apply raised_smooth g isOpen_univ
    intro V hv _ Z hz
    exact regPair (regD hv hf.2.2.1.contMDiffOn hz) (n := fun _ => c) contMDiffOn_const
  have hr : Reg univ r := contMDiffOn_const.sub (regD isOpen_univ hf.2.2.1.contMDiffOn ha)
  have hp : ∀ᶠ y in 𝓝 x, 0 < ⟪n y,c⟫_ℝ := by
    apply (hc.inner (𝕜 := ℝ) (continuousAt_const (y := c))).eventually (lt_mem_nhds ?_)
    change 0 < ⟪n x,n x⟫_ℝ
    rw [real_inner_self_eq_norm_sq, hn.self_of_nhds.1,one_pow]
    exact zero_lt_one
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp (hn.and hp)
  refine ⟨U,ho,hx,?_,fun y hy => (hu hy).1⟩
  intro y hy
  have h (z) (hz : z ∈ U) : r z = ⟪n z,c⟫_ℝ • n z := by
    have a := (hu hz).1
    have e : ∀ v, ⟪differential f z v,r z⟫_ℝ = 0 := by
      intro v
      unfold r D A raised
      rw [inner_sub_right, ← hi, metricDual M]
      exact sub_self _
    rw [parallelNormal hf a _ e]
    congr 1
    unfold r D
    rw [inner_sub_right,real_inner_comm (differential f z _) (n z),a.2,sub_zero]
  have he (z) (hz : z ∈ U) : ‖r z‖ = ⟪n z,c⟫_ℝ := by
    rw [h z hz,norm_smul, (hu hz).1.1, mul_one,Real.norm_of_nonneg (hu hz).2.le]
  have hnz : r y ≠ 0 := norm_pos_iff.mp ((he y hy).symm ▸ (hu hy).2)
  have sm : ContDiffAt ℝ ∞ (fun v : Ambient m => ‖v‖⁻¹ • v) (r y) :=
    ((contDiffAt_id.norm ℝ hnz).inv (norm_ne_zero_iff.mpr hnz)).smul contDiffAt_id
  apply ContMDiffAt.contMDiffWithinAt
  apply (sm.comp_contMDiffAt (contMDiffOn_univ.mp hr y)).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hy] with z hz
  rw [Function.comp_apply, he z hz, h z hz, inv_smul_smul₀ (hu hz).2.ne']

structure Patch (f n : M → Ambient m) (U : Set M) : Prop where
  op : IsOpen U
  hyp : hypersurface f
  iso : Iso g f
  reg : Reg U n
  unit : ∀ y ∈ U, unitNormal f y (n y)

namespace Patch
variable {g} (p : Patch g f n U)
include p

lemma small {V : Set M} (hv : IsOpen V) (hs : V ⊆ U) : Patch g f n V :=
  ⟨hv,p.hyp,p.iso,p.reg.mono hs,fun _ h => p.unit _ (hs h)⟩

lemma df (hX : VectorFieldOn M U X) : Reg U (D X f) :=
  regD p.op p.hyp.2.2.1.contMDiffOn hX

lemma smooth : bilinearOn U (shape f n) := by
  intro V hv hs Y Z hy hz
  exact (regPair ((p.small hv hs).df hz) (regD hv (p.reg.mono hs) hy)).neg

lemma normalPair (hx : x ∈ U) (X : TangentField M) (hY : VectorFieldOn M U Y) :
    ⟪D X (D Y f) x,n x⟫_ℝ = ev (shape f n) X Y x := by
  have e : (fun y => ⟪D Y f y,n y⟫_ℝ) =ᶠ[𝓝 x] (fun _ => 0) :=
    eventuallyEq_of_mem (p.op.mem_nhds hx) fun y hy => (p.unit y hy).2 _
  have h := pairD p.op hx (p.df hY) p.reg X
  rw [act,d_congr e,d,mfderiv_const] at h
  change (0 : ℝ) = _ at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h.symm)

lemma form (hx : x ∈ U) (u v : Tangent M x) :
    flowSecondForm f x (n x) u v = shape f n x u v := by
  have q := p.small (p.op.inter (isOpen_extChartAt_source (I := M.model) x)) inter_subset_left
  have a := q.normalPair (x := x) ⟨hx,mem_extChartAt_source x⟩ (extend x u)
    ((extend_smooth x v).mono inter_subset_right)
  simp only [ev,D,extend_self] at a
  exact a

def residual (g : RiemannianMetric M) (f : M → Ambient m) (X Y : TangentField M) (x : M) :=
  D X (D Y f) x - D (nabla g X Y) f x

lemma swap (hx : x ∈ U) (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    residual g f X Y x = residual g f Y X x := by
  have a := flat p.op hx p.hyp.2.2.1.contMDiffOn hX hY
  have b := torsionFree M g U p.op _ _ hX hY x hx
  unfold residual
  have c : D (nabla g X Y) f x - D (nabla g Y X) f x = D (bracket X Y) f x := by
    simp only [D,dif, ← map_sub,b]
  rw [sub_eq_iff_eq_add.mp a, sub_eq_iff_eq_add.mp c]
  abel

lemma sym : Sym U (shape f n) := by
  intro y hy u v
  have q := p.small (p.op.inter (isOpen_extChartAt_source (I := M.model) y)) inter_subset_left
  have hm : y ∈ U ∩ (extChartAt M.model y).source := ⟨hy,mem_extChartAt_source y⟩
  have e (w) : VectorFieldOn M (U ∩ (extChartAt M.model y).source) (extend y w) :=
    (extend_smooth y w).mono inter_subset_right
  have a := congrArg (fun z => ⟪z,n y⟫_ℝ) (q.swap hm (e u) (e v))
  have z (W : TangentField M) : ⟪D W f y,n y⟫_ℝ = 0 := (p.unit y hy).2 _
  simp only [residual,inner_sub_left,z,sub_zero,q.normalPair hm _ (e u),
    q.normalPair hm _ (e v),ev,extend_self] at a
  exact a

lemma skew (hx : x ∈ U) (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) :
    ⟪residual g f X Y x,D Z f x⟫_ℝ + ⟪residual g f X Z x,D Y f x⟫_ℝ = 0 := by
  have a := pairD p.op hx (p.df hY) (p.df hZ) X
  have e : (fun y => ⟪D Y f y,D Z f y⟫_ℝ) = fun y => g.g y (Y y) (Z y) :=
    funext fun y => (p.iso y _ _).symm
  rw [e,act,compatible M g U p.op _ _ _ hX hY hZ x hx,p.iso,p.iso] at a
  unfold residual
  rw [inner_sub_left,inner_sub_left,real_inner_comm (D Y f x) (D X (D Z f) x),
    real_inner_comm (D Y f x) (D (nabla g X Z) f x)]
  unfold D at *
  linarith only [a]

lemma ortho (hx : x ∈ U) (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) : ⟪residual g f X Y x,D Z f x⟫_ℝ = 0 := by
  have a := p.skew hx hX hY hZ
  have b := p.skew hx hY hZ hX
  have c := p.skew hx hZ hX hY
  rw [p.swap hx hX hZ] at a
  rw [p.swap hx hY hX] at b
  rw [p.swap hx hZ hY] at c
  linarith only [a,b,c]

lemma split (hx : x ∈ U) (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y) :
    D X (D Y f) x = D (nabla g X Y) f x + ev (shape f n) X Y x • n x := by
  have a (v : Tangent M x) : ⟪differential f x v,residual g f X Y x⟫_ℝ = 0 := by
    have q := p.small (p.op.inter (isOpen_extChartAt_source (I := M.model) x)) inter_subset_left
    have e := q.ortho (x := x) ⟨hx,mem_extChartAt_source x⟩
      (hX.mono inter_subset_left) (hY.mono inter_subset_left)
      ((extend_smooth x v).mono inter_subset_right)
    rw [real_inner_comm]
    simpa only [D,extend_self] using e
  have b := parallelNormal p.hyp (p.unit x hx) _ a
  rw [real_inner_comm, residual, inner_sub_left, p.normalPair hx X hY,
    show ⟪D (nabla g X Y) f x,n x⟫_ℝ = 0 from (p.unit x hx).2 _,sub_zero] at b
  exact (sub_eq_iff_eq_add.mp b).trans (add_comm _ _)

lemma unitD (hx : x ∈ U) (X : TangentField M) : ⟪n x,D X n x⟫_ℝ = 0 := by
  have e : (fun y => ⟪n y,n y⟫_ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [p.op.mem_nhds hx] with y hy
    rw [real_inner_self_eq_norm_sq,(p.unit y hy).1,one_pow]
  have a := pairD p.op hx p.reg p.reg X
  rw [act,d_congr e,d,mfderiv_const,real_inner_comm (n x) (D X n x)] at a
  change (0 : ℝ) = _ at a
  linarith only [a]

lemma thirdN (hx : x ∈ U) (X : TangentField M) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) :
    ⟪D X (D Y (D Z f)) x,n x⟫_ℝ =
      act X (ev (shape f n) Y Z) x + ev (shape f n) X (nabla g Y Z) x := by
  have e : (fun y => ⟪D Y (D Z f) y,n y⟫_ℝ) =ᶠ[𝓝 x] ev (shape f n) Y Z :=
    eventuallyEq_of_mem (p.op.mem_nhds hx) fun _ h => p.normalPair h Y hZ
  have a := pairD p.op hx (regD p.op (p.df hZ) hY) p.reg X
  rw [act,d_congr e,p.split hx hY hZ,inner_add_left,real_inner_smul_left,p.unitD hx,
    mul_zero,add_zero] at a
  change _ = _ + -⟪D (nabla g Y Z) f x,D X n x⟫_ℝ
  unfold act
  linarith only [a]

lemma codazzi (hx : x ∈ U) (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) :
    db g (shape f n) X Y Z x = db g (shape f n) Y X Z x := by
  have a := congrArg (fun z => ⟪z,n x⟫_ℝ) (flat p.op hx (p.df hZ) hX hY)
  rw [inner_sub_left,p.thirdN hx X hY hZ,p.thirdN hx Y hX hZ,p.normalPair hx _ hZ] at a
  unfold db
  unfold ev at a ⊢
  rw [← torsionFree M g U p.op _ _ hX hY x hx,map_sub,LinearMap.sub_apply] at a
  linarith only [a]

lemma tang (hx : x ∈ U) (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (W : TangentField M) :
    ⟪D X (D Y f) x,D W f x⟫_ℝ = g.g x (nabla g X Y x) (W x) := by
  rw [p.split hx hX hY,inner_add_left,real_inner_smul_left,real_inner_comm (D W f x) (n x),
    show ⟪D W f x,n x⟫_ℝ = 0 from (p.unit x hx).2 _,mul_zero,add_zero]
  exact (p.iso x _ _).symm

lemma thirdT (hx : x ∈ U) (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) (hW : VectorFieldOn M U W) :
    ⟪D X (D Y (D Z f)) x,D W f x⟫_ℝ =
      g.g x (nabla g X (nabla g Y Z) x) (W x) -
      ev (shape f n) Y Z x * ev (shape f n) X W x := by
  have e : (fun y => ⟪D Y (D Z f) y,D W f y⟫_ℝ) =ᶠ[𝓝 x]
      fun y => g.g y (nabla g Y Z y) (W y) :=
    eventuallyEq_of_mem (p.op.mem_nhds hx) fun _ h => p.tang h hY hZ W
  have a := pairD p.op hx (regD p.op (p.df hZ) hY) (p.df hW) X
  rw [act,d_congr e,compatible M g U p.op _ _ _ hX (nabla_smooth g p.op hY hZ) hW x hx,
    p.split hx hX hW,inner_add_right,real_inner_smul_right,p.tang hx hY hZ,
    p.normalPair hx Y hZ] at a
  linarith only [a]

lemma gauss (hx : x ∈ U) (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) :
    curvature g X Y Z x =
      ev (shape f n) Y Z x • raiseEnd g (shape f n) x (X x) -
      ev (shape f n) X Z x • raiseEnd g (shape f n) x (Y x) := by
  apply metric_ext g
  intro i
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := p.op.inter (isOpen_extChartAt_source x)
  have q := p.small hv inter_subset_left
  have hm : x ∈ V := ⟨hx,mem_extChartAt_source x⟩
  have a := hX.mono (show V ⊆ U from inter_subset_left)
  have b := hY.mono (show V ⊆ U from inter_subset_left)
  have c := hZ.mono (show V ⊆ U from inter_subset_left)
  let W := extend x (basis x i)
  have w : VectorFieldOn M V W := (extend_smooth x _).mono inter_subset_right
  have h := congrArg (fun z => ⟪z,D W f x⟫_ℝ) (flat p.op hx (p.df hZ) hX hY)
  rw [inner_sub_left,q.thirdT hm a b c w,q.thirdT hm b a c w,
    q.tang hm (bracket_smooth hv a b) c W,show W x = basis x i from extend_self x _] at h
  unfold ev at h ⊢
  simp only [W, extend_self] at h
  rw [g.symm,g.symm x (basis x i)]
  simp only [curvature,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,raise_pair]
  linarith only [h]

end Patch

lemma traceDB (ho : IsOpen U) (hx : x ∈ U) (hb : bilinearOn U B) (hs : Sym U B)
    (hY : VectorFieldOn M U Y) (u : Tangent M x) :
    traceMetric g x (fun z w => ddb g B (extend x u) Y (extend x z) (extend x w) x) =
    d (fun y => d (contraction g B) y (Y y)) x u -
      d (contraction g B) x (leviCivita g Y x u) := by
  obtain ⟨C,hc,e⟩ := db_field g ho hb hs hY
  have a : (fun y => d (contraction g B) y (Y y)) =ᶠ[𝓝 x] contraction g C := by
    filter_upwards [ho.mem_nhds hx] with y hy
    rw [contraction_derivative g B ho hy hb]
    exact congrArg (traceMetric g y) (funext fun i => funext fun j => (e y hy i j).symm)
  rw [d_congr a,contraction_derivative g C ho hx hc,contraction_derivative g B ho hx hb,
    ← trace_sub]
  apply congrArg (traceMetric g x)
  funext z w
  let V := U ∩ (extChartAt M.model x).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source x)
  have hm : x ∈ V := ⟨hx,mem_extChartAt_source x⟩
  have b : bilinearOn V B := fun S o s => hb S o (s.trans inter_subset_left)
  have s : Sym V B := fun y h => hs y h.1
  have r (v) : VectorFieldOn M V (extend x v) := (extend_smooth x v).mono inter_subset_right
  have t : VectorFieldOn M V Y := hY.mono inter_subset_left
  have k : db g B Y (extend x z) (extend x w) =ᶠ[𝓝 x]
      fun y => C y (extend x z y) (extend x w y) := by
    filter_upwards [hv.mem_nhds hm] with y hy
    rw [db_eq g hv hy b s t (r z) (r w),e y hy.1]
  rw [ddb,act,d_congr k,db_eq g hv hm b s (nabla_smooth g hv (r u) t) (r z) (r w),
    db_eq g hv hm b s t (nabla_smooth g hv (r u) (r z)) (r w),
    db_eq g hv hm b s t (r z) (nabla_smooth g hv (r u) (r w))]
  simp only [nabla,extend_self,← e x hx]
  unfold bilinearD
  ring

namespace Patch
variable {g} (p : Patch g f n U)
include p

lemma jetOne (hx : x ∈ U) (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) :
    jet g f n 1 x ![X x,Y x,Z x] = db g (shape f n) X Y Z x := by
  have he : (fun y => flowSecondForm f y (n y) (extend x (Y x) y) (extend x (Z x) y))
      =ᶠ[𝓝 x] fun y => shape f n y (extend x (Y x) y) (extend x (Z x) y) :=
    eventuallyEq_of_mem (p.op.mem_nhds hx) fun _ h => p.form h _ _
  rw [jet1,db_eq g p.op hx p.smooth p.sym hX hY hZ,d_congr he,p.form hx,p.form hx]
  rfl

lemma jetTwo (hx : x ∈ U) (i j u v : Tangent M x)
    (r : ∀ w, VectorFieldOn M U (extend x w)) :
    jet g f n 2 x ![i,j,u,v] =
      ddb g (shape f n) (extend x i) (extend x j) (extend x u) (extend x v) x := by
  have he : (fun y => jet g f n 1 y ![extend x j y,extend x u y,extend x v y])
      =ᶠ[𝓝 x] db g (shape f n) (extend x j) (extend x u) (extend x v) :=
    eventuallyEq_of_mem (p.op.mem_nhds hx) fun _ h => p.jetOne h (r j) (r u) (r v)
  rw [jet2,d_congr he,ddb,act,
    ← p.jetOne hx (nabla_smooth g p.op (r i) (r j)) (r u) (r v),
    ← p.jetOne hx (r j) (nabla_smooth g p.op (r i) (r u)) (r v),
    ← p.jetOne hx (r j) (r u) (nabla_smooth g p.op (r i) (r v))]
  simp only [nabla,extend_self]

lemma mean (hx : x ∈ U) :
    scalarMean f x (n x) = contraction g (shape f n) x := by
  have e : inducedGram f x (basis x) = gram g x (basis x) :=
    Matrix.ext fun i j => (p.iso x _ _).symm
  simp only [scalarMean,contraction,traceMetric,e,p.form hx]

lemma swap12 (hx : x ∈ U) (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (hZ : VectorFieldOn M U Z) (hW : VectorFieldOn M U W) :
    ddb g (shape f n) X Y Z W x = ddb g (shape f n) X Z Y W x := by
  have e : db g (shape f n) Y Z W =ᶠ[𝓝 x] db g (shape f n) Z Y W :=
    eventuallyEq_of_mem (p.op.mem_nhds hx) fun _ h => p.codazzi h hY hZ hW
  unfold ddb act
  rw [d_congr e,p.codazzi hx (nabla_smooth g p.op hX hY) hZ hW,
    p.codazzi hx hY (nabla_smooth g p.op hX hZ) hW,
    p.codazzi hx hY hZ (nabla_smooth g p.op hX hW)]
  ring

lemma swap23 (hx : x ∈ U) (X Y Z W : TangentField M) :
    ddb g (shape f n) X Y Z W x = ddb g (shape f n) X Y W Z x := by
  have e : db g (shape f n) Y Z W =ᶠ[𝓝 x] db g (shape f n) Y W Z :=
    eventuallyEq_of_mem (p.op.mem_nhds hx) fun _ h => db_swap g p.op h p.sym Y Z W
  unfold ddb act
  rw [d_congr e,db_swap g p.op hx p.sym (nabla g X Y),
    db_swap g p.op hx p.sym Y (nabla g X Z),db_swap g p.op hx p.sym Y Z]
  ring

lemma sharp_eq (hx : x ∈ U) (v : Tangent M x) :
    sharp g x (fun w => flowSecondForm f x (n x) w v) = raiseEnd g (shape f n) x v := by
  have he : (fun w => flowSecondForm f x (n x) w v) = ⇑(shape f n x v) :=
    funext fun w => (p.form hx w v).trans (p.sym x hx w v)
  rw [he]
  rfl

lemma traced (hx : x ∈ U) (r : ∀ w, VectorFieldOn M U (extend x w)) (u v : Tangent M x) :
    let H := fun y => scalarMean f y (n y)
    traceMetric g x (fun z w => jet g f n 2 x ![u,v,z,w]) =
      d (fun y => d H y (extend x v y)) x u - d H x (leviCivita g (extend x v) x u) := by
  let H := fun y => scalarMean f y (n y)
  have e (y) (hy : y ∈ U) : H =ᶠ[𝓝 y] contraction g (shape f n) :=
    eventuallyEq_of_mem (p.op.mem_nhds hy) fun _ h => p.mean h
  have a : (fun y => d H y (extend x v y)) =ᶠ[𝓝 x]
      fun y => d (contraction g (shape f n)) y (extend x v y) :=
    eventuallyEq_of_mem (p.op.mem_nhds hx) fun y h => d_congr (e y h) _
  dsimp only
  rw [d_congr a,d_congr (e x hx),← traceDB g p.op hx p.smooth p.sym (r v)]
  exact congrArg (traceMetric g x) (funext fun z => funext fun w => p.jetTwo hx u v z w r)

end Patch

theorem spatial : Specs.IndexGeometry.GEO12.MeanSpatialCommutation.spatial := by
  intro M m I F g hf _hp hg t ht x N hn
  have htx : Tendsto (fun y => (t,y)) (𝓝 x) (𝓝[I ×ˢ univ] (t,x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
      Eventually.of_forall fun _ => ⟨ht,trivial⟩⟩
  have hN : ContinuousAt (N t) x :=
    (show Tendsto (Function.uncurry N) _ _ from hn.1.continuousWithinAt).comp htx
  have hs := (hf.2.2.2 t ht).1
  obtain ⟨U,ho,hx,hr,hu⟩ := normalReg (g t) hs (hg t ht) hN (htx.eventually hn.2)
  let V := U ∩ (extChartAt M.model x).source
  have p : Patch (g t) (F t) (N t) V :=
    ⟨ho.inter (isOpen_extChartAt_source x),hs,hg t ht,hr.mono inter_subset_left,
      fun y hy => hu y hy.1⟩
  have hm : x ∈ V := ⟨hx,mem_extChartAt_source x⟩
  have r (w) : VectorFieldOn M V (extend x w) := (extend_smooth x w).mono inter_subset_right
  refine ⟨?_,?_,?_,p.traced hm r⟩
  · intro i j u v
    dsimp only
    rw [p.jetTwo hm i j u v r,p.jetTwo hm i u j v r]
    exact p.swap12 hm (r i) (r j) (r u) (r v)
  · intro i j u v
    dsimp only
    rw [p.jetTwo hm i j u v r,p.jetTwo hm i v j u r,p.swap23 hm]
    exact p.swap12 hm (r i) (r j) (r v) (r u)
  · intro i u j v
    dsimp only
    rw [p.jetTwo hm i u j v r,p.jetTwo hm u i j v r,
      comm (g t) p.op hm p.smooth (r i) (r u) (r j) (r v),
      p.gauss hm (r i) (r u) (r j),p.gauss hm (r i) (r u) (r v)]
    simp only [p.sharp_eq hm]
    simp only [p.form hm,ev,extend_self,map_sub,map_smul,
      LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    have swap (a b : Tangent M x) :
        shape (F t) (N t) x (raiseEnd (g t) (shape (F t) (N t)) x a) b =
        shape (F t) (N t) x a (raiseEnd (g t) (shape (F t) (N t)) x b) := by
      rw [p.sym x hm _ b, ← raise_pair (g t) (shape (F t) (N t)),
        ← raise_pair (g t) (shape (F t) (N t)), (g t).symm]
    rw [swap i v,swap u v]
    ring

end IndexGeometry.GEO12.MeanSpatialCommutation
