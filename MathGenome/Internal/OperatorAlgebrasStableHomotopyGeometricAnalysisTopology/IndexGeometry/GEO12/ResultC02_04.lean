import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_03
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC02_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC02_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Exterior
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.C02_04
open Geometry Forms Exterior Operators Support.HodgeAdjoint Support.HodgeSquare
open scoped ComplexConjugate
open private ip adjBlock zeroIP ipZero symmIP from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_05
open private harmonicZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC02_02
set_option maxHeartbeats 1600000
variable {M : Manifold} {E : SmoothBundle M ℂ} {g : RiemannianMetric M}
  {D : E.Connection} {h : E.Metric} (R : DeRhamComplex g D h)
  (o : Orientation M) {i j : Fin (M.dim+1)}

abbrev V (i : Fin (M.dim+1)) := (R.C.B i).sections

lemma zeroForm (i) : R.form i 0 = 0 := by
  have a := R.add i 0 0
  rw [add_zero] at a
  exact (add_left_cancel (a.symm.trans (add_zero _).symm))

def S (e : i.val+j.val=M.dim) (u : V R i) : V R j :=
  (R.onto j _ (existsStarGraph g o e _ (R.smooth i u)).choose_spec.1).choose

lemma graph (e : i.val+j.val=M.dim) (u : V R i) :
    StarGraph g o e (R.form i u) (R.form j (S R o e u)) := by
  unfold S
  rw [Classical.choose_spec (R.onto j _ (existsStarGraph g o e _ (R.smooth i u)).choose_spec.1)]
  exact (existsStarGraph g o e _ (R.smooth i u)).choose_spec

lemma unique (e : i.val+j.val=M.dim) (u : V R i) (v : V R j)
    (hv : StarGraph g o e (R.form i u) (R.form j v)) : S R o e u = v := by
  apply R.inj
  funext x
  let := Module.restrictScalars ℝ ℂ (E.fiber x)
  exact uniqueStar o e _ ((graph R o e u).2 x) (hv.2 x)

def starMap (e : i.val+j.val=M.dim) : V R i →ₗ[ℂ] V R j where
  toFun := S R o e
  map_add' u v := by
    apply unique
    refine ⟨R.smooth _ _,?_⟩
    intro x b hb
    simp only [R.add,Pi.add_apply,add_apply,smul_add,
      (graph R o e u).2 x b hb,(graph R o e v).2 x b hb]
  map_smul' c u := by
    apply unique
    refine ⟨R.smooth _ _,?_⟩
    intro x b hb
    rw [R.scale,R.scale]
    simp only [id_eq,(graph R o e u).2 x b hb]
    exact smul_comm (algebraMap ℝ ℂ (o.sign x b)) c _ |>.symm

lemma twice (e : i.val+j.val=M.dim) (u : V R i) :
    starMap R o ((Nat.add_comm _ _).trans e) (starMap R o e u) =
      (-1:ℂ)^(i.val*j.val) • u := by
  apply unique
  refine ⟨R.smooth _ _,?_⟩
  intro x
  let := Module.restrictScalars ℝ ℂ (E.fiber x)
  have H := square o e _ ((graph R o e u).2 x)
  intro b hb
  rw [R.scale]
  have t := H b hb
  rw [smul_apply] at t
  simp only [show ∀ (r : ℝ) (v : E.fiber x), r • v = (r:ℂ) • v from
    fun _ _ => rfl,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one] at t
  exact t

lemma starBij (e : i.val+j.val=M.dim) : Function.Bijective (starMap R o e) := by
  have aux {a b : Fin (M.dim+1)} (d : a.val+b.val=M.dim) (u : V R a) :
      starMap R o ((Nat.add_comm _ _).trans d)
        ((-1:ℂ)^(a.val*b.val) • starMap R o d u) = u := by
    rw [map_smul,twice,smul_smul,← mul_pow]
    norm_num
  constructor
  · exact Function.LeftInverse.injective (g := fun v =>
      starMap R o ((Nat.add_comm _ _).trans e) ((-1:ℂ)^(i.val*j.val) • v)) (aux e)
  · intro v
    exact ⟨_,aux ((Nat.add_comm _ _).trans e) v⟩

def starEquiv (e : i.val+j.val=M.dim) := LinearEquiv.ofBijective (starMap R o e) (starBij R o e)

variable (hc : Closed M) (hf : Flat D) (hh : Integration.Compatible D h)
open Sobolev.Scale
def parts (hc : Closed M) : C01_05.Parts R.C :=
  fun _ => Classical.choice (partition_exists hc _)

include hc in
lemma reps (i) : C02_02.representatives R.C R.A i := by
  let X : C01_05.Scale R.C R.A (parts R hc) 1 :=
    fun k => Classical.choice (model_exists hc _ _)
  let Y : C01_05.Scale R.C R.A (parts R hc) 0 :=
    fun k => Classical.choice (model_exists hc _ _)
  obtain ⟨_,_,H⟩ := C02_02.hodge hc R.C R.elliptic R.A R.ν (parts R hc) X Y
  exact (H i).2.2

def Orth (u : V R i) := ∀ v ∈ LinearMap.range (block R.C.d (prev i) i),
  ip R.ν (R.A.metric i) v u = 0

include hc in
lemma harm (u : V R i) : u ∈ R.C.harmonic R.A i ↔ u ∈ R.C.cycles i ∧ Orth R u := by
  constructor
  · intro hu
    obtain ⟨a,b⟩ := harmonicZero hc R.ν (parts R hc) i u hu
    refine ⟨a,?_⟩
    rintro _ ⟨v,rfl⟩
    rw [adjBlock hc,b,ipZero]
  · rintro ⟨a,b⟩
    have z : R.C.adjointBlock R.A (prev i) i u = 0 := by
      apply (C01_04.positivePair hc R.ν _ (parts R hc (prev i)) _).2
      exact (adjBlock hc R.ν (prev i) i _ u).symm.trans (b _ ⟨_,rfl⟩)
    change block R.C.d i (nextDeg i) u = 0 at a
    change R.C.laplacian R.A i u = 0
    simp [FirstOrderComplex.laplacian,z,a]

include hc in
lemma definite {k : ℕ} (hk : k ≤ M.dim) (α : BundleForm E k) (ha : SmoothForm α)
    (hz : L2 g h R.P R.b α α = 0) : α = 0 := by
  let l : Fin (M.dim+1) := ⟨k,by omega⟩
  obtain ⟨u,rfl⟩ := R.onto l α ha
  rw [R.metric] at hz
  rw [(C01_04.positivePair hc R.ν _ (parts R hc l) u).2 hz,zeroForm]

lemma starZero {a b : ℕ} (e : a+b=M.dim) {u : BundleForm E a} {v : BundleForm E b}
    (H : StarGraph g o e u v) : u = 0 ↔ v = 0 := by
  constructor
  · rintro rfl
    funext x
    let := Module.restrictScalars ℝ ℂ (E.fiber x)
    exact uniqueStar o e _ (H.2 x) (by intro c hc; simp)
  · rintro rfl
    funext x
    let := Module.restrictScalars ℝ ℂ (E.fiber x)
    have t := square o e _ (H.2 x)
    have z := uniqueStar o _ _ t (γ := 0) (by intro c hc; simp)
    exact (smul_eq_zero.mp z).resolve_left (by simp)

include hc hf hh in
lemma orthStar (e : i.val+j.val=M.dim) (u : V R i) :
    Orth R u ↔ starMap R o e u ∈ R.C.cycles j := by
  rcases i with ⟨_|k,hi⟩
  · have hj : j.val = M.dim := by simpa using e
    constructor
    · intro _
      change block _ _ _ _ = 0
      simp [block,nextDeg,hj]
      rfl
    · intro _ v hv
      obtain ⟨t,rfl⟩ := hv
      rw [block,dite_eq_right (by simp [prev])]
      exact zeroIP _ _ _
  · let l : Fin (M.dim+1) := ⟨k+1,hi⟩
    change k+1+j.val=M.dim at e
    obtain ⟨β,γ,δ,hb,hg,hd,H⟩ := Support.starAdjoint hc g o D h hf hh e _ (R.smooth l u)
    have eq : β = R.form j (starMap R o e u) := by
      funext x
      let := Module.restrictScalars ℝ ℂ (E.fiber x)
      exact uniqueStar o e _ (hb.2 x) ((graph R o e u).2 x)
    rw [R.closed,← eq]
    have iff : CovariantExterior D β 0 ↔ δ = 0 := by
      rw [← starZero o _ hd]
      constructor
      · intro ha
        funext x
        apply AlternatingMap.ext
        intro t
        exact (hg.2.2 x t).trans (ha.2.2 x t).symm
      · intro hz
        rwa [← hz]
    rw [iff]
    specialize H R.P R.b R.onb
    constructor
    · intro ho
      obtain ⟨v,⟨hv,_⟩,_⟩ := Support.flatSquare hc D hf δ hd.1
      obtain ⟨w,rfl⟩ := R.onto l v hv.2.1
      have hw := ho w ((R.exact l w).mpr (show ∃ t, CovariantExterior D t (R.form l w) from ⟨δ,hv⟩))
      have z := H δ _ hv
      unfold ip at hw
      rw [R.metric,hw] at z
      exact definite R hc (by omega) δ hd.1 ((mul_eq_zero.mp z.symm).resolve_left (by simp))
    · intro hz v hv
      obtain ⟨w,hw⟩ : ∃ w : BundleForm E k, CovariantExterior D w (R.form l v) :=
        (R.exact l v).mp hv
      have z := H w _ hw
      rw [hz,R.metric] at z
      obtain ⟨a,rfl⟩ := R.onto ⟨k,by omega⟩ w hw.1
      have zz := ipZero R.ν (R.A.metric ⟨k,by omega⟩) a
      unfold ip at zz
      rw [← zeroForm R ⟨k,by omega⟩,R.metric,zz,mul_zero] at z
      exact z

include hc hf hh in
lemma harmonicStar (e : i.val+j.val=M.dim) (u : V R i) :
    u ∈ R.C.harmonic R.A i ↔ starMap R o e u ∈ R.C.harmonic R.A j := by
  rw [harm R hc,harm R hc,orthStar R o hc hf hh e,
    orthStar R o hc hf hh ((Nat.add_comm _ _).trans e),twice,and_comm]
  exact and_congr_right fun _ => (Submodule.smul_mem_iff (R.C.cycles i) (x := u) (by simp : (-1:ℂ)^(i.val*j.val) ≠ 0)).symm

def W (e : i.val+j.val=M.dim) (u : V R i) (v : V R j) :=
  integrateForm o R.P (wedge h e (R.form i u) (R.form j v))

lemma Wstar (e : i.val+j.val=M.dim) (u a : V R i) :
    W R o e u (starMap R o e a) = ip R.ν (R.A.metric i) u a :=
  (integralWedge h o e _ _ (graph R o e a) R.P R.b R.onb).trans (R.metric i u a)

include hc in
lemma sesq (e : i.val+j.val=M.dim) :
    ∃ F : V R i →ₗ[ℂ] V R j →ₛₗ[starRingEnd ℂ] ℂ, ∀ u v, F u v = W R o e u v := by
  obtain ⟨Y⟩ := model_exists (d := R.A.density) hc (parts R hc i) 0
  obtain ⟨_,a,_,ha⟩ := Realization.coordinates hc R.ν (R.A.metric i) Y
  let b := a.comp (starEquiv R o e).symm.toLinearMap
  refine ⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun u v => inner ℂ (b v) (a u)) ?_ ?_ ?_ ?_,?_⟩
  · intros; simp [inner_add_right]
  · intros; simp [inner_smul_right]
  · intros; simp [inner_add_left]
  · intros; simp [inner_smul_left]
  · intro u v
    obtain ⟨w,rfl⟩ := (starBij R o e).2 v
    rw [Wstar]
    change inner ℂ (a ((starEquiv R o e).symm ((starEquiv R o e) w))) (a u) = _
    rw [LinearEquiv.symm_apply_apply]
    exact ha u w

lemma descend {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (X : Submodule ℂ U) (Y : Submodule ℂ W) (I : U → W → ℂ → Prop)
    (F : U →ₗ[ℂ] W →ₛₗ[starRingEnd ℂ] ℂ)
    (hi : ∀ u v, I u v (F u v))
    (hl : ∀ u, u ∈ X ↔ ∀ v, F u v = 0)
    (hr : ∀ v, v ∈ Y ↔ ∀ u, F u v = 0) :
    Duality X Y I := by
  let L : U →ₗ[ℂ] (W ⧸ Y) →ₛₗ[starRingEnd ℂ] ℂ :=
    { toFun := fun u => Y.liftQ (F u) (fun v hv => (hr v).mp hv u)
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro y
        obtain ⟨v,rfl⟩ := Y.mkQ_surjective y
        exact DFunLike.congr_fun (map_add F a b) v
      map_smul' := by
        intro c a
        apply LinearMap.ext
        intro y
        obtain ⟨v,rfl⟩ := Y.mkQ_surjective y
        exact DFunLike.congr_fun (map_smul F c a) v }
  have hL : X ≤ LinearMap.ker L := by
    intro u hu
    apply LinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := Y.mkQ_surjective y
    exact (hl u).mp hu v
  refine ⟨X.liftQ L hL,hi,?_,?_⟩
  · intro x hx
    obtain ⟨u,rfl⟩ := X.mkQ_surjective x
    by_contra! h
    apply hx
    exact Submodule.Quotient.mk_eq_zero X |>.mpr ((hl u).mpr (fun v => h (Y.mkQ v)))
  · intro y hy
    obtain ⟨v,rfl⟩ := Y.mkQ_surjective y
    by_contra! h
    apply hy
    exact Submodule.Quotient.mk_eq_zero Y |>.mpr ((hr v).mpr (fun u => h (X.mkQ u)))

include hc hh in
lemma annihilate (e : i.val+j.val=M.dim) (u : V R i) (hu : u ∈ R.C.cycles i)
    (v : V R j) (hv : v ∈ LinearMap.range (block R.C.d (prev j) j)) :
    W R o e u v = 0 := by
  obtain ⟨F,hF⟩ := sesq R o hc e
  rcases j with ⟨_|k,hj⟩
  · have hz : R.form ⟨0,hj⟩ v = 0 := (R.exact _ _).mp hv
    have eq := R.inj _ (hz.trans (zeroForm R _).symm)
    rw [← hF,eq,map_zero]
  · let l : Fin (M.dim+1) := ⟨k+1,hj⟩
    obtain ⟨w,hw⟩ : ∃ w : BundleForm E k, CovariantExterior D w (R.form l v) :=
      (R.exact _ _).mp hv
    have ha := (R.closed i u).mp hu
    change i.val+(k+1)=M.dim at e
    have d : i.val+k+1=M.dim := by omega
    have a : i.val+1+k=M.dim := by omega
    have z := stokesComplex hc o d (wedgeRegular h rfl ha.1 hw.1)
      (wedgeRegular h a ha.2.1 hw.1)
      (wedgeRegular h e ha.1 hw.2.1)
      ((-1:ℝ)^i.val) (fun _ t => wedgeLeibniz hh ha hw a d t) R.P
    let m : Fin (M.dim+1) := ⟨i.val+1,by omega⟩
    let n : Fin (M.dim+1) := ⟨k,by omega⟩
    obtain ⟨b,rfl⟩ := R.onto n w hw.1
    obtain ⟨G,hG⟩ := sesq R o hc (i := m) (j := n) a
    have zero := (hG 0 b).symm
    rw [map_zero,LinearMap.zero_apply] at zero
    unfold W at zero
    rw [zeroForm] at zero
    rw [zero,zero_add] at z
    exact (mul_eq_zero.mp z).resolve_left (by simp)

include hc hf hh in
lemma vanishLeft (e : i.val+j.val=M.dim) (v : V R j) (hv : v ∈ R.C.cycles j)
    (u : V R i) (hu : u ∈ LinearMap.range (block R.C.d (prev i) i)) :
    W R o e u v = 0 := by
  obtain ⟨a,rfl⟩ := (starBij R o e).2 v
  rw [Wstar]
  exact (orthStar R o hc hf hh e a).mpr hv u hu

lemma dualCoordinates (x : M) (h : E.Metric) :
    ∃ τ : E.fiber x ≃ₛₗ[starRingEnd ℂ] Module.Dual ℂ (E.fiber x),
      ∀ v w, τ w v = h.h x v w := by
  let T : E.fiber x →ₛₗ[starRingEnd ℂ] Module.Dual ℂ (E.fiber x) :=
    { toFun := fun w =>
        { toFun := fun v => h.h x v w
          map_add' := fun a b => h.add x a b w
          map_smul' := fun c v => h.linear x c v w }
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro v
        change h.h x v (a+b) = h.h x v a + h.h x v b
        rw [h.hermitian,h.add,star_add,← h.hermitian,← h.hermitian]
      map_smul' := by
        intro c a
        apply LinearMap.ext
        intro v
        change h.h x v (c • a) = star c * h.h x v a
        rw [h.hermitian,h.linear,star_mul,← h.hermitian x a v,mul_comm] }
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro w hw
    by_contra hn
    have hp := h.positive x w hn
    have he : h.h x w w = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hw) w
    simp [he] at hp
  let : FiniteDimensional ℂ (E.fiber x) := Module.Finite.of_injective
    (E.coord x x).toLinearMap (E.coord x x).injective
  let := Module.restrictScalars ℝ ℂ (E.fiber x)
  let L : E.fiber x →ₗ[ℝ] Module.Dual ℂ (E.fiber x) :=
    { toFun := T
      map_add' := map_add T
      map_smul' := by
        intro r w
        change T ((r:ℂ) • w) = r • T w
        rw [map_smulₛₗ]
        simp [Complex.coe_smul] }
  have hd : Module.finrank ℝ (E.fiber x) = Module.finrank ℝ (Module.Dual ℂ (E.fiber x)) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ,← Module.finrank_mul_finrank ℝ ℂ (Module.Dual ℂ (E.fiber x)), Subspace.dual_finrank_eq]
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) hd).mp inj
  exact ⟨LinearEquiv.ofBijective T ⟨inj,sur⟩,fun _ _ => rfl⟩

theorem duality : result := by
  intro M hc g o E D h hf hh
  constructor
  · choose τ ht using fun x => dualCoordinates x h
    refine ⟨τ,ht,?_⟩
    intro s t L x v
    simp only [ht]
    exact hh s t L x v
  intro R i j e
  have hs := harmonicStar R o hc hf hh e
  constructor
  · let L := ((starMap R o e).domRestrict (R.C.harmonic R.A i)).codRestrict
      (R.C.harmonic R.A j) (fun u => (hs u.val).mp u.property)
    have bij : Function.Bijective L := by
      constructor
      · intro u v eq
        exact Subtype.ext ((starBij R o e).1 (congrArg Subtype.val eq))
      · intro v
        obtain ⟨u,hu⟩ := (starBij R o e).2 v.val
        exact ⟨⟨u,(hs u).mpr (hu.symm ▸ v.property)⟩,Subtype.ext hu⟩
    exact ⟨LinearEquiv.ofBijective L bij,fun u => graph R o e u.val⟩
  obtain ⟨F,hF⟩ := sesq R o hc e
  let G := (F.domRestrict (R.C.cycles i)).compl₂ (R.C.cycles j).subtype
  refine descend _ _ _ G ?_ ?_ ?_
  · intro u v
    refine ⟨wedge h e (R.form i u.val) (R.form j v.val),(hF _ _).symm,?_⟩
    intro x t
    rw [wedge,smul_apply,wedgeSum_apply]
  · intro u
    constructor
    · intro hu v
      exact (hF _ _).trans (vanishLeft R o hc hf hh e _ v.property _ hu)
    · intro hu
      obtain ⟨a,⟨ha,he⟩,_⟩ := reps R hc i u.val u.property
      have hv := ((harm R hc _).mp ((hs a).mp ha)).1
      have z : F (u.val-a) (starMap R o e a) = 0 :=
        (hF _ _).trans (vanishLeft R o hc hf hh e _ hv _ he)
      rw [map_sub,LinearMap.sub_apply,show F u.val (starMap R o e a) = 0 from hu ⟨_,hv⟩,
        hF,Wstar,zero_sub,neg_eq_zero] at z
      rw [(C01_04.positivePair hc R.ν _ (parts R hc i) a).2 z,sub_zero] at he
      exact he
  · intro v
    constructor
    · intro hv u
      exact (hF _ _).trans (annihilate R o hc hh e _ u.property _ hv)
    · intro hv
      obtain ⟨b,⟨hb,he⟩,_⟩ := reps R hc j v.val v.property
      obtain ⟨a,rfl⟩ := (starBij R o e).2 b
      have hu := ((harm R hc _).mp ((hs a).mpr hb)).1
      have z : F a (v.val-starMap R o e a) = 0 :=
        (hF _ _).trans (annihilate R o hc hh e _ hu _ he)
      rw [map_sub,show F a v.val = 0 from hv ⟨_,hu⟩,hF,Wstar,zero_sub,neg_eq_zero] at z
      rw [(C01_04.positivePair hc R.ν _ (parts R hc i) a).2 z,map_zero,sub_zero] at he
      exact he

namespace Direct
open scoped _root_.Manifold ContDiff
open Transport.Native
variable {q p : ℕ} {u a : BundleForm E q} {v b : BundleForm E p}
  {o : Orientation M} {e : q+p=M.dim}

lemma smoothZero : SmoothForm (0 : BundleForm E q) := by
  intro U ho X hX c i
  simp only [Pi.zero_apply, zero_apply,map_zero]
  exact contMDiffOn_const

lemma smoothAdd (hu : SmoothForm u) (ha : SmoothForm a) : SmoothForm (u+a) := by
  intro U ho X hX c i
  simp only [Pi.add_apply,add_apply,map_add]
  exact (hu U ho X hX c i).add (ha U ho X hX c i)

lemma smoothScale (r : ℂ) (hu : SmoothForm u) : SmoothForm (r • u) := by
  intro U ho X hX c i
  simp only [Pi.smul_apply,smul_apply,map_smul,smul_eq_mul]
  exact ContMDiffOn.clm_apply (contMDiffOn_const (c := ContinuousLinearMap.mul ℝ ℂ r))
    (hu U ho X hX c i)

lemma derivativeAdd {w z : BundleForm E (q+1)} (hu : CovariantExterior D u w) (ha : CovariantExterior D a z) :
    CovariantExterior D (u+a) (w+z) := by
  refine ⟨smoothAdd hu.1 ha.1,smoothAdd hu.2.1 ha.2.1,?_⟩
  intro x t
  have aux (i : Fin (q+1)) := D.add _ (isOpen_extChartAt_source x) _ _
    (hu.1 _ (isOpen_extChartAt_source x) _ (fun j => extend_smooth x (t (i.succAbove j))))
    (ha.1 _ (isOpen_extChartAt_source x) _ (fun j => extend_smooth x (t (i.succAbove j))))
    x (mem_extChartAt_source x)
  have H := congrArg₂ (fun v w : E.fiber x => v+w) (hu.2.2 x t) (ha.2.2 x t)
  simp only [Pi.zero_apply,zero_apply,id,zero_add,← Finset.sum_add_distrib] at H
  simp only [Pi.add_apply,add_apply,id]
  refine H.trans (Finset.sum_congr rfl ?_)
  intro i _
  rw [← smul_add]
  simp only [Pi.add_apply,add_apply,covD,aux,LinearMap.add_apply]
  rfl

lemma derivativeScale {w : BundleForm E (q+1)} (r : ℂ) (hu : CovariantExterior D u w) :
    CovariantExterior D (r • u) (r • w) := by
  refine ⟨smoothScale r hu.1,smoothScale r hu.2.1,?_⟩
  intro x t
  have aux (i : Fin (q+1)) := congrArg (@id (E.fiber x))
    (D.leibniz _ (isOpen_extChartAt_source x) (fun _ => r) _ contMDiffOn_const
      (hu.1 _ (isOpen_extChartAt_source x) _ (fun j => extend_smooth x (t (i.succAbove j))))
      x (mem_extChartAt_source x) (t i))
  have H := congrArg (fun w : E.fiber x => r • w) (hu.2.2 x t)
  simp only [Pi.zero_apply,zero_apply,id,smul_zero,Finset.smul_sum] at H
  simp only [Pi.smul_apply,smul_apply,Pi.zero_apply,zero_apply,id]
  refine H.trans (Finset.sum_congr rfl ?_)
  intro i _
  specialize aux i
  rw [mfderiv_const] at aux
  change covD D (fun y => r • u y (fun j => extend x (t (i.succAbove j)) y)) x (t i) =
    (0:ℂ) • (@id (E.fiber x) (u x (fun j => extend x (t (i.succAbove j)) x))) +
    r • covD D (fun y => u y (fun j => extend x (t (i.succAbove j)) y)) x (t i) at aux
  rw [zero_smul,zero_add] at aux
  rw [smul_comm]
  exact congrArg (fun w : E.fiber x => (-1:ℂ)^i.val • w) aux.symm

lemma closedAdd (hu : CovariantExterior D u 0) (ha : CovariantExterior D a 0) :
    CovariantExterior D (u+a) 0 := by simpa only [add_zero] using derivativeAdd hu ha

lemma closedScale (r : ℂ) (hu : CovariantExterior D u 0) :
    CovariantExterior D (r • u) 0 := by simpa only [smul_zero] using derivativeScale r hu

include hf in
lemma closedZero : CovariantExterior D (0 : BundleForm E q) 0 := by
  refine ⟨smoothZero,smoothZero,?_⟩
  intro x t
  symm
  apply Finset.sum_eq_zero
  intro i _
  have H : covD D 0 x (t i) = 0 :=
    (DeRhamSquare.bundleCalc D hf).zeroD isOpen_univ (Set.mem_univ x) _
  rw [show (fun y => (0 : BundleForm E q) y (fun j => extend x (t (i.succAbove j)) y)) =
    (0 : Sec E) from rfl,H,smul_zero]

lemma starAdd (hu : StarGraph g o e u v) (ha : StarGraph g o e a b) :
    StarGraph g o e (u+a) (v+b) := by
  refine ⟨smoothAdd hu.1 ha.1,?_⟩
  intro x c hc
  simp only [Pi.add_apply,add_apply,smul_add,hu.2 x c hc,ha.2 x c hc]

lemma starScale (r : ℂ) (hu : StarGraph g o e u v) :
    StarGraph g o e (r • u) (r • v) := by
  refine ⟨smoothScale r hu.1,?_⟩
  intro x c hc
  simp only [Pi.smul_apply,smul_apply,hu.2 x c hc]
  exact smul_comm (algebraMap ℝ ℂ (o.sign x c)) r _ |>.symm

lemma starUnique (hv : StarGraph g o e u v) (hb : StarGraph g o e u b) : v = b := by
  funext x
  let := Module.restrictScalars ℝ ℂ (E.fiber x)
  exact uniqueStar o e _ (hv.2 x) (hb.2 x)

lemma reverseStar (hu : SmoothForm u) (hv : StarGraph g o e u v) :
    StarGraph g o ((Nat.add_comm p q).trans e) v (((-1:ℂ)^(q*p)) • u) := by
  refine ⟨smoothScale _ hu,?_⟩
  intro x
  let := Module.restrictScalars ℝ ℂ (E.fiber x)
  intro c hc
  have t := square o e _ (hv.2 x) c hc
  rw [smul_apply] at t
  simp only [show ∀ (r : ℝ) (w : E.fiber x), r • w = (r:ℂ) • w from
    fun _ _ => rfl,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one] at t
  exact t

def harmonic (g : RiemannianMetric M) (o : Orientation M) (hf : Flat D)
    (e : q+p=M.dim) : Submodule ℂ (BundleForm E q) where
  carrier := {u | harmonicForms g o D e u}
  zero_mem' := ⟨closedZero hf,0,⟨smoothZero,by intro x c hc; simp⟩,closedZero hf⟩
  add_mem' := by
    rintro u a ⟨hu,v,hv,hc⟩ ⟨ha,b,hb,hd⟩
    exact ⟨closedAdd hu ha,_,starAdd hv hb,closedAdd hc hd⟩
  smul_mem' := by
    rintro r u ⟨hu,v,hv,hc⟩
    exact ⟨closedScale r hu,_,starScale r hv,closedScale r hc⟩

lemma existsImage (hf : Flat D) (u : harmonic g o hf e) :
    ∃ v : harmonic g o hf ((Nat.add_comm p q).trans e), StarGraph g o e u.val v.val := by
  obtain ⟨hu,v,hv,hc⟩ := u.property
  exact ⟨⟨v,hc,_,reverseStar hu.1 hv,closedScale _ hu⟩,hv⟩

theorem harmonicDuality : harmonicResult := by
  intro M hc g o E D h hf hh q p e
  let d := (Nat.add_comm p q).trans e
  let U := harmonic g o hf e
  let V := harmonic g o hf d
  refine ⟨U,V,fun _ => Iff.rfl,fun _ => Iff.rfl,?_⟩
  choose T ht using fun u : U => existsImage hf u
  let L : U →ₗ[ℂ] V :=
    { toFun := T
      map_add' := fun a b => Subtype.ext (starUnique (ht _) (starAdd (ht a) (ht b)))
      map_smul' := fun r a => Subtype.ext (starUnique (ht _) (starScale r (ht a))) }
  have bij : Function.Bijective L := by
    constructor
    · apply (injective_iff_map_eq_zero L).mpr
      intro u hu
      exact Subtype.ext ((starZero o e (ht u)).mpr (congrArg Subtype.val hu))
    · intro v
      obtain ⟨u,hu⟩ := existsImage hf v
      have hs := starScale ((-1:ℂ)^(p*q)) (reverseStar v.property.1.1 hu)
      rw [smul_smul,← mul_pow] at hs
      norm_num at hs
      exact ⟨(-1:ℂ)^(p*q) • u,Subtype.ext (starUnique (ht _) hs)⟩
  exact ⟨LinearEquiv.ofBijective L bij,ht⟩
def integral (h : E.Metric) (o : Orientation M) (P : ChartPartition M) (e : q+p=M.dim)
    (u : BundleForm E q) (v : BundleForm E p) :=
  integrateForm o P (wedge h e u v)

lemma integralGraph (P : ChartPartition M) :
    wedgeIntegral h o P e u v (integral h o P e u v) := by
  refine ⟨wedge h e u v,rfl,?_⟩
  intro x t
  rw [wedge,smul_apply,wedgeSum_apply]

lemma zeroLeft (P : ChartPartition M) :
    integral h o P e 0 v = 0 := by
  have z (x : M) (w : E.fiber x) : h.h x 0 w = 0 := by
    simpa using h.linear x 0 0 w
  have hz (x : M) (t : Fin M.dim → Tangent M x) : wedge h e 0 v x t = 0 := by
    rw [wedge,smul_apply,wedgeSum_apply]
    simp [z]
  have he : wedge h e 0 v = 0 := funext fun x => AlternatingMap.ext (hz x)
  unfold integral
  rw [he]
  unfold integrateForm
  refine HasSum.tsum_eq (hasSum_zero.congr_fun ?_)
  intro i
  dsimp only
  simp only [Pi.zero_apply, zero_apply, smul_zero, MeasureTheory.integral_zero]

lemma zeroRight (P : ChartPartition M) :
    integral h o P e u 0 = 0 := by
  have z (x : M) (w : E.fiber x) : h.h x w 0 = 0 := by
    rw [h.hermitian]
    have t : h.h x 0 w = 0 := by simpa using h.linear x 0 0 w
    rw [t,star_zero]
  have hz (x : M) (t : Fin M.dim → Tangent M x) : wedge h e u 0 x t = 0 := by
    rw [wedge,smul_apply,wedgeSum_apply]
    simp [z]
  have he : wedge h e u 0 = 0 := funext fun x => AlternatingMap.ext (hz x)
  unfold integral
  rw [he]
  unfold integrateForm
  refine HasSum.tsum_eq (hasSum_zero.congr_fun ?_)
  intro i
  dsimp only
  simp only [Pi.zero_apply, zero_apply, smul_zero, MeasureTheory.integral_zero]

include hc hh in
lemma exactLeft (P : ChartPartition M) (hu : exactForm D q u)
    (hv : CovariantExterior D v 0) : integral h o P e u v = 0 := by
  cases q with
  | zero =>
    change u = 0 at hu
    rw [hu,zeroLeft]
  | succ k =>
    obtain ⟨w,hw⟩ := hu
    have d : k+p+1=M.dim := by omega
    have a : k+(p+1)=M.dim := by omega
    have z := stokesComplex hc o d (wedgeRegular h rfl hw.1 hv.1)
      (wedgeRegular h e hw.2.1 hv.1) (wedgeRegular h a hw.1 hv.2.1)
      ((-1:ℝ)^k) (fun _ t => wedgeLeibniz hh hw hv e d t) P
    rw [show integrateForm o P (wedge h a w 0) = 0 from zeroRight P,mul_zero,add_zero] at z
    exact z

include hc hh in
lemma exactRight (P : ChartPartition M) (hu : CovariantExterior D u 0)
    (hv : exactForm D p v) : integral h o P e u v = 0 := by
  cases p with
  | zero =>
    change v = 0 at hv
    rw [hv,zeroRight]
  | succ k =>
    obtain ⟨w,hw⟩ := hv
    have d : q+k+1=M.dim := by omega
    have a : q+1+k=M.dim := by omega
    have z := stokesComplex hc o d (wedgeRegular h rfl hu.1 hw.1)
      (wedgeRegular h a hu.2.1 hw.1) (wedgeRegular h e hu.1 hw.2.1)
      ((-1:ℝ)^q) (fun _ t => wedgeLeibniz hh hu hw a d t) P
    rw [show integrateForm o P (wedge h a 0 w) = 0 from zeroLeft P,zero_add] at z
    exact (mul_eq_zero.mp z).resolve_left (by simp)

def cycles (hf : Flat D) (q : ℕ) : Submodule ℂ (BundleForm E q) where
  carrier := {u | CovariantExterior D u 0}
  zero_mem' := closedZero hf
  add_mem' := closedAdd
  smul_mem' := fun c _ => closedScale c

def Representatives (g : RiemannianMetric M) (o : Orientation M) (D : E.Connection) :=
  ∀ {q p : ℕ} (e : q+p=M.dim) (u : BundleForm E q), CovariantExterior D u 0 →
    ∃ a, harmonicForms g o D e a ∧ exactForm D q (u-a)

def Sesquilinear (h : E.Metric) (o : Orientation M) (P : ChartPartition M) (hf : Flat D) :=
  ∀ {q p : ℕ} (e : q+p=M.dim),
    ∃ F : cycles hf q →ₗ[ℂ] cycles hf p →ₛₗ[starRingEnd ℂ] ℂ,
      ∀ u v, F u v = integral h o P e u.val v.val

def Definite (g : RiemannianMetric M) (h : E.Metric) (P : ChartPartition M) :=
  ∃ b : ∀ x : M, Frame M x, (∀ x, orthonormal g x (b x)) ∧
    ∀ {q : ℕ} (u : BundleForm E q), SmoothForm u → L2 g h P b u u = 0 → u = 0

lemma radicalQuotients {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (F : U →ₗ[ℂ] W →ₛₗ[starRingEnd ℂ] ℂ) (I : U → W → ℂ → Prop)
    (hi : ∀ u v, I u v (F u v)) :
    ∃ (X : Submodule ℂ U) (Y : Submodule ℂ W),
      (∀ u, u ∈ X ↔ ∀ v, F u v = 0) ∧
      (∀ v, v ∈ Y ↔ ∀ u, F u v = 0) ∧ Duality X Y I := by
  let X := LinearMap.ker F
  let Y : Submodule ℂ W := ⨅ u, LinearMap.ker (F u)
  have hx (u) : u ∈ X ↔ ∀ v, F u v = 0 := by
    rw [LinearMap.mem_ker]
    exact ⟨fun h v => DFunLike.congr_fun h v,fun h => LinearMap.ext h⟩
  have hy (v) : v ∈ Y ↔ ∀ u, F u v = 0 := by simp [Y]
  exact ⟨X,Y,hx,hy,descend X Y I F hi hx hy⟩

theorem reducePairing
    (analytic : ∀ {M : Manifold}, Closed M → ∀ (g : RiemannianMetric M) (o : Orientation M)
      {E : SmoothBundle M ℂ} (D : E.Connection) (h : E.Metric) (hf : Flat D),
      Integration.Compatible D h → ∀ P : ChartPartition M,
        Representatives g o D ∧ Sesquilinear h o P hf ∧ Definite g h P) :
    pairingResult := by
  intro M hc g o E D h hf hh P q p e
  obtain ⟨rep,ses,b,hb,pos⟩ := analytic hc g o D h hf hh P
  obtain ⟨F,H⟩ := ses e
  obtain ⟨X,Y,hX,hY,B⟩ := radicalQuotients F
    (fun u v => wedgeIntegral h o P e u.val v.val)
    (fun u v => by rw [H]; exact integralGraph P)
  refine ⟨cycles hf q,cycles hf p,X,Y,fun _ => Iff.rfl,fun _ => Iff.rfl,?_,?_,B⟩
  · intro u
    rw [hX]
    constructor
    · intro hz
      obtain ⟨a,⟨ha,v,hv,hc'⟩,he⟩ := rep e u.val u.property
      let A : cycles hf q := ⟨a,ha⟩
      let V : cycles hf p := ⟨v,hc'⟩
      have z : F (u-A) V = 0 := (H _ _).trans (exactLeft hc hh P he hc')
      rw [map_sub,LinearMap.sub_apply,hz,zero_sub,neg_eq_zero,H] at z
      have za := pos a ha.1 ((integralWedge h o e a a hv P b hb).symm.trans z)
      rwa [za,sub_zero] at he
    · intro hu v
      exact (H _ _).trans (exactLeft hc hh P hu v.property)
  · intro v
    rw [hY]
    constructor
    · intro hz
      obtain ⟨a,ha,he⟩ := rep ((Nat.add_comm p q).trans e) v.val v.property
      obtain ⟨S,T,hS,hT,L,hL⟩ := harmonicDuality hc g o D h hf hh q p e
      obtain ⟨u,hu⟩ := L.surjective ⟨a,(hT a).mpr ha⟩
      have hs : StarGraph g o e u.val a := by
        have t := hL u
        rwa [hu] at t
      let U : cycles hf q := ⟨u.val,((hS _).mp u.property).1⟩
      let A : cycles hf p := ⟨a,ha.1⟩
      have z : F U (v-A) = 0 := (H _ _).trans (exactRight hc hh P U.property he)
      rw [map_sub,hz,zero_sub,neg_eq_zero,H] at z
      have zu := pos u.val U.property.1 ((integralWedge h o e u.val u.val hs P b hb).symm.trans z)
      have za := (starZero o e hs).mp zu
      rwa [za,sub_zero] at he
    · intro hv u
      exact (H _ _).trans (exactRight hc hh P u.property hv)


open SmoothManifolds MeasureTheory
open private formSeries from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration

def domain (P : ChartPartition M) (i : P.indices) :=
  extChartAt M.model (P.center i) '' P.piece i

def integrand (o : Orientation M) (P : ChartPartition M) (α : ScalarForm M ℂ M.dim)
    (i : P.indices) (z : Model M) :=
  let a := P.center i
  let x := (extChartAt M.model a).symm z
  chartSign o a x • α x (chartFrame a x)

include hc in
lemma convergent (o : Orientation M) (P : ChartPartition M) {α : ScalarForm M ℂ M.dim}
    (ha : SmoothScalar α) :
    (∀ i, IntegrableOn (integrand o P α i) (domain P i)) ∧
    Summable (fun i => ∫ z in domain P i, integrand o P α i z) := by
  obtain ⟨C⟩ := BundleOperations.exists_cotangent M.presentation
  obtain ⟨O,s,hs,hsign⟩ := Support.Integration.signedCharts M o
  obtain ⟨I,hI,_⟩ := GlobalIntegrationResults.exists_integral M.presentation O
  let K := C.tangent.fiberCoordinates
  have componentSum (L : ℂ →L[ℝ] ℝ) :
      (∀ i, IntegrableOn (fun z => L (integrand o P α i z)) (domain P i)) ∧
      Summable (fun i => ∫ z in domain P i, L (integrand o P α i z)) := by
    obtain ⟨T,hT⟩ := representsExists hc C L ha
    have t := formSeries o O s hs I hI K T (fun a x => L (α x (chartFrame a x))) P hsign
      (hT.chart K)
    simp only [integrand,map_smul,smul_eq_mul]
    exact ⟨t.1,t.2.summable⟩
  have h (i) : IntegrableOn (integrand o P α i) (domain P i) :=
    Integrable.re_im_iff.mp ⟨(componentSum Complex.reCLM).1 i,(componentSum Complex.imCLM).1 i⟩
  refine ⟨h,?_⟩
  have cs (L : ℂ →L[ℝ] ℝ) : Summable (fun i => L (∫ z in domain P i, integrand o P α i z)) :=
    (componentSum L).2.congr (fun i => L.integral_comp_comm (h i))
  obtain ⟨x,hx⟩ := cs Complex.reCLM
  obtain ⟨y,hy⟩ := cs Complex.imCLM
  exact ⟨⟨x,y⟩,(Complex.hasSum_iff _ _).mpr ⟨hx,hy⟩⟩

include hc in
lemma integralAdd (o : Orientation M) (P : ChartPartition M)
    {α β γ : ScalarForm M ℂ M.dim} (ha : SmoothScalar α) (hb : SmoothScalar β)
    (he : ∀ x t, γ x t = α x t + β x t) :
    integrateForm o P γ = integrateForm o P α + integrateForm o P β := by
  obtain ⟨ia,sa⟩ := convergent hc o P ha
  obtain ⟨ib,sb⟩ := convergent hc o P hb
  change _ = (∑' i, ∫ z in domain P i, integrand o P α i z) +
    ∑' i, ∫ z in domain P i, integrand o P β i z
  rw [← sa.tsum_add sb]
  apply tsum_congr
  intro i
  rw [← integral_add (ia i) (ib i)]
  exact congrArg (fun f : Model M → ℂ => ∫ z in domain P i, f z)
    (show integrand o P γ i = _ from funext fun z => by simp only [integrand,he,smul_add])

lemma integralScale (o : Orientation M) (P : ChartPartition M)
    {α γ : ScalarForm M ℂ M.dim} (r : ℂ) (he : ∀ x t, γ x t = r • α x t) :
    integrateForm o P γ = r • integrateForm o P α := by
  unfold integrateForm
  rw [smul_eq_mul,← tsum_mul_left]
  apply tsum_congr
  intro i
  dsimp only
  rw [← integral_const_mul]
  apply congrArg (fun f : Model M → ℂ => ∫ z in domain P i, f z)
  funext z
  rw [he,smul_comm,smul_eq_mul]

include hc in
lemma sesquilinear (h : E.Metric) (o : Orientation M) (P : ChartPartition M) (hf : Flat D) :
    Sesquilinear h o P hf := by
  intro q p e
  refine ⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun (u : cycles hf q) (v : cycles hf p) => integral h o P e u.val v.val) ?_ ?_ ?_ ?_,
    fun _ _ => rfl⟩
  · intro u a v
    apply integralAdd hc o P (wedgeRegular h e u.property.1 v.property.1)
      (wedgeRegular h e a.property.1 v.property.1)
    intro x t
    simp only [wedge,smul_apply,wedgeSum_apply,Submodule.coe_add,Pi.add_apply,add_apply,
      h.add,smul_add,Finset.sum_add_distrib]
  · intro r u v
    apply integralScale o P r
    intro x t
    simp only [wedge,smul_apply,wedgeSum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,h.linear]
    rw [smul_comm r]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [smul_comm r,smul_eq_mul]
  · intro u v b
    apply integralAdd hc o P (wedgeRegular h e u.property.1 v.property.1)
      (wedgeRegular h e u.property.1 b.property.1)
    intro x t
    have add (a c d : E.fiber x) : h.h x a (c+d) = h.h x a c + h.h x a d := by
      rw [h.hermitian,h.add,star_add,← h.hermitian,← h.hermitian]
    simp only [wedge,smul_apply,wedgeSum_apply,Submodule.coe_add,Pi.add_apply,add_apply,
      add,smul_add,Finset.sum_add_distrib]
  · intro r u v
    apply integralScale o P (star r)
    intro x t
    have scale (a c : E.fiber x) : h.h x a (r • c) = star r * h.h x a c := by
      rw [h.hermitian,h.linear,star_mul,← h.hermitian x c a,mul_comm]
    simp only [wedge,smul_apply,wedgeSum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,scale]
    rw [smul_comm (star r)]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [smul_comm (star r),smul_eq_mul]

open Filter Topology

lemma prioritize (P : ChartPartition M) (x : M) :
    ∃ (Q : ChartPartition M) (i : Q.indices), Q.center i = x ∧ Q.piece i = chartDomain x := by
  classical
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  let f : Option P.indices → ℕ := Encodable.encode
  let l := Equiv.ofInjective f Encodable.encode_injective
  let C : Option P.indices → M := fun j => j.elim x P.center
  let A : Option P.indices → Set M := fun j => j.elim (chartDomain x)
    (fun i => P.piece i \ chartDomain x)
  have ho : MeasurableSet (chartDomain x) := (isOpen_extChartAt_source x).measurableSet
  have hb : ∀ i, MeasurableSet (A i)
    | none => ho
    | some i => (P.borel i).diff ho
  have hs : ∀ i, A i ⊆ chartDomain (C i)
    | none => Set.Subset.rfl
    | some i => Set.Subset.trans Set.sdiff_subset (P.subordinate i)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
    · exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy
    · exact (P.disjoint (fun e => h (congrArg some e))).mono Set.sdiff_subset Set.sdiff_subset
  have hu : (⋃ i, A (l.symm i)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    apply Set.mem_iUnion.mpr
    by_cases hy : y ∈ chartDomain x
    · exact ⟨l none,by rw [l.symm_apply_apply]; exact hy⟩
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show y ∈ ⋃ i, P.piece i by simp [P.covers])
      exact ⟨l (some i),by rw [l.symm_apply_apply]; exact ⟨hi,hy⟩⟩
  refine ⟨⟨Set.range f,C ∘ l.symm,A ∘ l.symm,fun i => hb _,fun i => hs _,
    fun _ _ h => hd (l.symm.injective.ne h),hu⟩,l none,?_⟩
  simp [C,A]

include hc in
lemma independent (o : Orientation M) (P Q : ChartPartition M) {α : ScalarForm M ℂ M.dim}
    (ha : SmoothScalar α) : integrateForm o P α = integrateForm o Q α := by
  obtain ⟨C⟩ := BundleOperations.exists_cotangent M.presentation
  obtain ⟨O,s,hs,hsign⟩ := Support.Integration.signedCharts M o
  obtain ⟨I,hI,_⟩ := GlobalIntegrationResults.exists_integral M.presentation O
  let K := C.tangent.fiberCoordinates
  obtain ⟨A,hA⟩ := representsExists hc C Complex.reCLM ha
  obtain ⟨B,hB⟩ := representsExists hc C Complex.imCLM ha
  have H (R : ChartPartition M) := Support.Integration.complexFormComparison M o O s hs I hI K
    A B α R hsign (hA.chart K) (hB.chart K)
  exact (H P).symm.trans (H Q)

lemma contractionPos (h : E.Metric) (u : BundleForm E q) (x : M) (b : Frame M x) :
    0 ≤ (contraction h u u x b).re ∧ (u x ≠ 0 → 0 < (contraction h u u x b).re) := by
  letI := Module.restrictScalars ℝ ℂ (E.fiber x)
  unfold contraction
  rw [Complex.re_sum]
  have H (t : Fin q → Fin M.dim) : 0 ≤ (h.h x (u x (b ∘ t)) (u x (b ∘ t))).re := by
    by_cases ht : u x (b ∘ t) = 0
    · rw [ht,show h.h x 0 0 = 0 by simpa using h.linear x 0 0 0]
      exact le_rfl
    exact (show 0 < (h.h x _ _).re from h.positive x _ ht).le
  refine ⟨Finset.sum_nonneg (fun t _ => H t),?_⟩
  intro hu
  have hn : ∃ t : Fin q → Fin M.dim, u x (b ∘ t) ≠ 0 := by
    by_contra! hh
    exact hu (b.ext_alternating fun t _ => hh t)
  obtain ⟨t,ht⟩ := hn
  exact Finset.sum_pos' (fun t _ => H t) ⟨t,Finset.mem_univ _,h.positive x _ ht⟩

lemma weightPos (g : RiemannianMetric M) (a x : M) (hx : x ∈ chartDomain a) :
    0 < Integration.weight g a x := by
  obtain ⟨C⟩ := BundleOperations.exists_cotangent M.presentation
  let K := C.tangent.fiberCoordinates
  have hx' : x ∈ (Atlas.chart M a).source := by
    change x ∈ (extChartAt M.model a).source at hx
    rw [extChartAt_source] at hx
    exact hx
  let L := (K.equiv (Atlas.chart M a) (M.compatible (chart_mem_atlas _ a)) x hx').symm.trans
    (Atlas.tangentEquiv M x).symm
  let b := (Pi.basisFun ℝ (Fin M.dim)).map L
  have he : chartFrame a x = ⇑b := by
    funext i
    apply (Atlas.tangentEquiv M x).injective
    simp only [b,Module.Basis.map_apply,L,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    exact (Support.Integration.frameCoords K a x hx' i).symm
  unfold Integration.weight
  rw [he]
  exact Real.sqrt_pos.mpr (MetricVolumeResults.bilinear_gram_posDef (g.g x)
    (g.symm x) (g.positive x) b).det_pos

include hc in
lemma positiveChart (x : M) (f : Model M → ℝ) (hf : 0 ≤ f)
    (hi : IntegrableOn f ((extChartAt M.model x).target))
    (hp : ∀ᶠ y in 𝓝 x, 0 < f (extChartAt M.model x y)) :
    0 < ∫ z in (extChartAt M.model x).target, f z := by
  have hr := (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    (show x ∉ M.model.boundary M by simp [hc.2])
  change extChartAt M.model x x ∈ interior (Set.range M.model) at hr
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hf) hi).mpr
  apply Measure.measure_pos_of_mem_nhds volume (x := extChartAt M.model x x)
  rw [← nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hr),← map_extChartAt_nhds]
  apply Filter.mem_map.mpr
  filter_upwards [hp,extChartAt_source_mem_nhds (I := M.model) x] with y hy hs
  exact ⟨hy.ne',(extChartAt M.model x).map_source hs⟩

include hc in
lemma definiteForms (g : RiemannianMetric M) (o : Orientation M) (h : E.Metric)
    (P : ChartPartition M) : Definite g h P := by
  choose b hb using fun x => existsON g x
  refine ⟨b,hb,?_⟩
  intro q u hu hz
  funext x
  letI := Module.restrictScalars ℝ ℂ (E.fiber x)
  by_cases hq : q ≤ M.dim
  swap
  · apply (b x).ext_alternating
    intro t ht
    exact (hq (by simpa using Fintype.card_le_of_injective t ht)).elim
  by_contra hn
  have e : q + (M.dim-q) = M.dim := by omega
  obtain ⟨v,hv⟩ := existsStarGraph g o e u hu
  obtain ⟨Q,i,hi,hp⟩ := prioritize P x
  let α := wedge h e u v
  have ha : SmoothScalar α := wedgeRegular h e hu hv.1
  have z : integrateForm o Q α = 0 :=
    (independent hc o Q P ha).trans ((integralWedge h o e u u hv P b hb).trans hz)
  obtain ⟨hint,hs⟩ := convergent hc o Q ha
  let F := fun j z => (integrand o Q α j z).re
  have eval (j : Q.indices) (z : Model M) :
      let a := Q.center j
      let y := (extChartAt M.model a).symm z
      F j z = Integration.weight g a y * (q.factorial:ℝ)⁻¹ * (contraction h u u y (b y)).re := by
    dsimp only [F,integrand,α]
    rw [wedgePair h o e u u hv (hb _)]
    simp [← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_mul]
  have nn (j) : 0 ≤ F j := by
    intro z
    rw [eval]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
      (contractionPos h u _ _).1
  have hs' : HasSum (fun j => ∫ z in domain Q j, F j z) 0 := by
    have s : HasSum (fun j => ∫ z in domain Q j, integrand o Q α j z) 0 :=
      z ▸ (show HasSum _ (integrateForm o Q α) from hs.hasSum)
    exact ((Complex.hasSum_iff _ _).mp s).1.congr_fun
      (fun j => (Complex.reCLM.integral_comp_comm (hint j)))
  have ht : domain Q i = (extChartAt M.model x).target := by
    unfold domain
    rw [hi,hp]
    exact (extChartAt M.model x).image_source_eq_target
  have hi' : IntegrableOn (F i) (domain Q i) := (hint i).re
  have pos : 0 < ∫ z in domain Q i, F i z := by
    rw [ht] at hi' ⊢
    apply positiveChart hc x _ (nn i) hi'
    have cont : ContinuousAt (fun y => (contraction h u u y (b y)).re) x :=
      Complex.continuous_re.continuousAt.comp
        ((contractionSmooth h hu hu b hb).continuousOn.continuousAt (Filter.univ_mem))
    filter_upwards [cont.eventually (lt_mem_nhds ((contractionPos h u x (b x)).2 hn)),
      extChartAt_source_mem_nhds (I := M.model) x] with y hy hsrc
    rw [eval,hi,(extChartAt M.model x).left_inv hsrc]
    exact mul_pos (mul_pos (weightPos g x y hsrc) (by positivity)) hy
  exact (ne_of_gt (hs'.summable.tsum_pos (fun j => integral_nonneg (nn j)) i pos)) hs'.tsum_eq

theorem pairingOfRepresentatives
    (rep : ∀ {M : Manifold}, Closed M → ∀ (g : RiemannianMetric M) (o : Orientation M)
      {E : SmoothBundle M ℂ} (D : E.Connection) (h : E.Metric), Flat D →
      Integration.Compatible D h → Representatives g o D) : pairingResult := by
  apply reducePairing
  intro M hc g o E D h hf hh P
  exact ⟨rep hc g o D h hf hh,sesquilinear hc h o P hf,definiteForms hc g o h P⟩

def boundaries (hf : Flat D) (q : ℕ) : Submodule ℂ (cycles hf q) where
  carrier := {u | exactForm D q u.val}
  zero_mem' := by
    cases q with
    | zero => rfl
    | succ k => exact ⟨0,closedZero hf⟩
  add_mem' := by
    intro u v hu hv
    change exactForm D q u.val at hu
    change exactForm D q v.val at hv
    change exactForm D q (u.val+v.val)
    cases q with
    | zero => simp only [exactForm] at *; rw [hu,hv,add_zero]
    | succ k =>
      obtain ⟨a,ha⟩ := hu
      obtain ⟨b,hb⟩ := hv
      exact ⟨_,derivativeAdd ha hb⟩
  smul_mem' := by
    intro r u hu
    change exactForm D q u.val at hu
    change exactForm D q (r • u.val)
    cases q with
    | zero => simp only [exactForm] at *; rw [hu,smul_zero]
    | succ k =>
      obtain ⟨a,ha⟩ := hu
      exact ⟨_,derivativeScale r ha⟩


include hc hh in
theorem integrationDescends (hf : Flat D) (o : Orientation M) (P : ChartPartition M)
    (e : q+p=M.dim) :
    ∃ B : (↥(cycles hf q) ⧸ boundaries hf q) →ₗ[ℂ]
        (↥(cycles hf p) ⧸ boundaries hf p) →ₛₗ[starRingEnd ℂ] ℂ,
      ∀ (u : cycles hf q) (v : cycles hf p), wedgeIntegral h o P e u.val v.val
        (B ((boundaries hf q).mkQ u) ((boundaries hf p).mkQ v)) := by
  obtain ⟨F,H⟩ := sesquilinear hc h o P hf e
  let X := boundaries hf q
  let Y := boundaries hf p
  let L : cycles hf q →ₗ[ℂ] (↥(cycles hf p) ⧸ Y) →ₛₗ[starRingEnd ℂ] ℂ :=
    { toFun := fun u => Y.liftQ (F u) (fun v hv =>
        (H u v).trans (exactRight hc hh P u.property hv))
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro y
        obtain ⟨v,rfl⟩ := Y.mkQ_surjective y
        exact DFunLike.congr_fun (map_add F a b) v
      map_smul' := by
        intro c a
        apply LinearMap.ext
        intro y
        obtain ⟨v,rfl⟩ := Y.mkQ_surjective y
        exact DFunLike.congr_fun (map_smul F c a) v }
  have hL : X ≤ LinearMap.ker L := by
    intro u hu
    apply LinearMap.ext
    intro y
    obtain ⟨v,rfl⟩ := Y.mkQ_surjective y
    exact (H u v).trans (exactLeft hc hh P hu v.property)
  refine ⟨X.liftQ L hL,?_⟩
  intro u v
  change wedgeIntegral h o P e u.val v.val (F u v)
  rw [H]
  exact integralGraph P

include hc hf hh in
theorem representativesOfModel (R : DeRhamComplex g D h) (o : Orientation M) :
    Representatives g o D := by
  intro q p e u hu
  let i : Fin (M.dim+1) := ⟨q,by omega⟩
  let j : Fin (M.dim+1) := ⟨p,by omega⟩
  obtain ⟨w,rfl⟩ := R.onto i u hu.1
  obtain ⟨a,⟨ha,he⟩,_⟩ := reps R hc i w ((R.closed _ _).mpr hu)
  have hs := (harmonicStar R o hc hf hh (i := i) (j := j) e a).mp ha
  refine ⟨R.form i a,⟨(R.closed _ _).mp ((harm R hc _).mp ha).1,
    _,graph R o e a,(R.closed _ _).mp ((harm R hc _).mp hs).1⟩,?_⟩
  have ht := (R.exact i (w-a)).mp he
  have eq : R.form i (w-a) = R.form i w - R.form i a := by
    rw [eq_sub_iff_add_eq,← R.add,sub_add_cancel]
  rwa [eq] at ht

include hc hh in
lemma harmonicExact (P : ChartPartition M)
    (hu : harmonicForms g o D e u) (he : exactForm D q u) : u = 0 := by
  obtain ⟨ha,v,hv,hc'⟩ := hu
  obtain ⟨b,hb,pos⟩ := definiteForms hc g o h P
  exact pos u ha.1 ((integralWedge h o e u u hv P b hb).symm.trans
    (exactLeft hc hh P he hc'))


theorem descent : descentResult := by
  intro M hc g o E D h hf hh P q p e
  exact ⟨cycles hf q, cycles hf p, boundaries hf q, boundaries hf p,
    fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
    integrationDescends hc hh hf o P e⟩

end Direct
namespace FormBundle
open Filter Topology
open scoped _root_.Manifold ContDiff
variable {n r q : ℕ}

abbrev Standard (n r q : ℕ) :=
  AlternatingMap ℝ (Fin n → ℝ) (Fin r → ℂ) (Fin q)

abbrev Entry (n r q : ℕ) := (Fin q → Fin n) × Fin r

def entries : Standard n r q →ₗ[ℂ] (Entry n r q → ℂ) where
  toFun w t := w (Pi.basisFun ℝ (Fin n) ∘ t.1) t.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma entries_inj : Function.Injective (entries (n := n) (r := r) (q := q)) := by
  intro a b h
  apply (Pi.basisFun ℝ (Fin n)).ext_alternating
  intro t _
  exact funext fun j => congrFun h (t,j)

local instance finiteStandard : FiniteDimensional ℂ (Standard n r q) :=
  Module.Finite.of_injective entries entries_inj

abbrev size (n r q : ℕ) := Module.finrank ℂ (Standard n r q)

def flatten : Standard n r q ≃ₗ[ℂ] (Fin (size n r q) → ℂ) :=
  (Module.finBasis ℂ _).equivFun

abbrev Fiber (E : SmoothBundle M ℂ) (q : ℕ) (x : M) := Alt ℂ (E.fiber x) x q

def standardize (E : SmoothBundle M ℂ) (q : ℕ) (a x : M) (b : Frame M x) :
    Fiber E q x ≃ₗ[ℂ] Standard M.dim E.rank q := by
  letI := Module.restrictScalars ℝ ℂ (E.fiber x)
  let L : E.fiber x ≃ₗ[ℝ] (Fin E.rank → ℂ) :=
    { toFun := E.coord a x
      invFun := (E.coord a x).symm
      left_inv := (E.coord a x).symm_apply_apply
      right_inv := (E.coord a x).apply_symm_apply
      map_add' := map_add _
      map_smul' := by
        intro c v
        change E.coord a x ((c:ℂ) • v) = c • E.coord a x v
        rw [map_smul,Complex.coe_smul] }
  refine
    { toFun := fun w => L.toLinearMap.compAlternatingMap (w.compLinearMap b.equivFun.symm.toLinearMap)
      invFun := fun w => L.symm.toLinearMap.compAlternatingMap (w.compLinearMap b.equivFun.toLinearMap)
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro w z
    apply AlternatingMap.ext
    intro t
    simp
  · intro c w
    apply AlternatingMap.ext
    intro t
    change E.coord a x (c • (@id (E.fiber x) (w _))) = c • E.coord a x (w _)
    rw [map_smul,id]

  · intro w
    apply AlternatingMap.ext
    intro t
    simp [Function.comp_def]
  · intro w
    apply AlternatingMap.ext
    intro t
    change L (L.symm (w (fun i => b.equivFun (b.equivFun.symm (t i))))) = w t
    simp only [LinearEquiv.apply_symm_apply]
def coords (E : SmoothBundle M ℂ) (q : ℕ) (a x : M) (b : Frame M x) :=
  (standardize E q a x b).trans flatten

lemma evalCoords (a x : M) (b : Frame M x) (w : Fiber E q x) (t : Fin q → Fin M.dim)
    (j : Fin E.rank) :
    entries (flatten.symm (coords E q a x b w)) (t,j) = E.coord a x (w (b ∘ t)) j := by
  rw [coords,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  change E.coord a x (w (⇑b.equivFun.symm ∘ (Pi.basisFun ℝ (Fin M.dim) ∘ t))) j = _
  simp [Function.comp_def]

lemma mapSmooth {ι κ : Type} [Fintype ι] [Fintype κ] {U : Set M} {f : M → ι → ℂ}
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hf : ∀ i, ScalarOn M U (fun x => f x i)) :
    ∀ j, ScalarOn M U (fun x => L (f x) j) := by
  have hs := contMDiffOn_pi_module_iff.mpr hf
  exact contMDiffOn_pi_module_iff.mp
    (ContMDiffOn.clm_apply (contMDiffOn_const (c := L.toContinuousLinearMap.restrictScalars ℝ)) hs)

variable {U : Set M} {a : M} {b : ∀ x : M, Frame M x} {w : BundleForm E q}

lemma coordSmooth
    (hw : ∀ t j, ScalarOn M U (fun x => E.coord a x (w x (b x ∘ t)) j)) :
    ∀ i, ScalarOn M U (fun x => coords E q a x (b x) (w x) i) := by
  obtain ⟨L,hL⟩ := (entries (n := M.dim) (r := E.rank) (q := q)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr entries_inj)
  let f := fun x => entries (flatten.symm (coords E q a x (b x) (w x)))
  have hf : ∀ i, ScalarOn M U (fun x => f x i) := by
    rintro ⟨t,j⟩
    simp only [f,evalCoords]
    exact hw t j
  have ht := mapSmooth (flatten.toLinearMap.comp L) hf
  intro i
  exact (ht i).congr fun x _ => by
    have e (z : Standard M.dim E.rank q) : L (entries z) = z := DFunLike.congr_fun hL z
    simp [f,e]

lemma entrySmooth
    (hw : ∀ i, ScalarOn M U (fun x => coords E q a x (b x) (w x) i)) :
    ∀ t j, ScalarOn M U (fun x => E.coord a x (w x (b x ∘ t)) j) := by
  intro t j
  exact (mapSmooth (entries.comp flatten.symm.toLinearMap) hw (t,j)).congr
    fun x _ => (evalCoords a x (b x) (w x) t j).symm

lemma evalSmooth (ho : IsOpen U) (hb : FrameOn M U b)
    (hn : ∀ x ∈ U, orthonormal g x (b x))
    (hw : ∀ i, ScalarOn M U (fun x => coords E q a x (b x) (w x) i))
    (X : Fin q → TangentField M) (hx : ∀ j, VectorFieldOn M U (X j)) :
    ∀ j, ScalarOn M U (fun x => E.coord a x (w x (fun i => X i x)) j) := by
  intro j z hz
  have H : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun y =>
      ∑ t : Fin q → Fin M.dim, (∏ i, g.g y (b y (t i)) (X i y)) •
        E.coord a y (w y (b y ∘ t)) j) z := by
    apply ContMDiffAt.sum
    intro t _
    have hh : ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ (fun y => ∏ i, g.g y (b y (t i)) (X i y)) z :=
      ContMDiffAt.prod fun i _ =>
        (g.smooth U ho _ _ (hb _) (hx _)).contMDiffAt (ho.mem_nhds hz)
    exact hh.smul ((entrySmooth hw t j).contMDiffAt (ho.mem_nhds hz))
  apply ContMDiffAt.contMDiffWithinAt
  apply H.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hz] with y hy
  letI := Module.restrictScalars ℝ ℂ (E.fiber y)
  change component E a j y (w y (fun i => X i y)) = _
  rw [expand (w y) (b y),map_sum]
  simp only [coord (hn y hy),map_smul]
  rfl

open private smoothMul from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SymbolRules
local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := smoothMul ℂ
lemma changeFrame {c : M} (ho : IsOpen U) (ha : U ⊆ E.patch a) (hc : U ⊆ E.patch c)
    {s : Sec E} (hs : ∀ i, ScalarOn M U (fun x => E.coord a x (s x) i)) :
    ∀ i, ScalarOn M U (fun x => E.coord c x (s x) i) := by
  classical
  intro i z hz
  let f (j : Fin E.rank) (x : M) := E.coord a x (s x) j *
    E.coord c x ((E.coord a x).symm (Pi.single j 1)) i
  have H : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun x => ∑ j, f j x) z := by
    apply ContMDiffAt.sum
    intro j _
    exact ((hs j).contMDiffAt (ho.mem_nhds hz)).mul
      ((E.transition c a _ i).contMDiffAt ((E.opened c |>.inter (E.opened a)).mem_nhds
        ⟨hc hz,ha hz⟩))
  apply ContMDiffAt.contMDiffWithinAt
  apply H.congr_of_eventuallyEq
  filter_upwards with x
  have he : ∑ j, E.coord a x (s x) j • (E.coord a x).symm (Pi.single j 1) = s x := by
    apply (E.coord a x).injective
    simp only [map_sum,map_smul,LinearEquiv.apply_symm_apply]
    ext l
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs; rw [← he]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f]

structure Charts (g : RiemannianMetric M) where
  domain : M → Set M
  opened : ∀ a, IsOpen (domain a)
  mem : ∀ a, a ∈ domain a
  frame : M → ∀ x : M, Frame M x
  smooth : ∀ a, FrameOn M (domain a) (frame a)
  onb : ∀ a x, x ∈ domain a → orthonormal g x (frame a x)

def charts (g : RiemannianMetric M) : Charts g := by
  choose U ho hx b hb hn using fun a => localFrameON g a
  exact ⟨U,ho,hx,b,hb,hn⟩

variable (C : Charts g)

def patch (E : SmoothBundle M ℂ) (a : M) := C.domain a ∩ E.patch a

lemma opened (E : SmoothBundle M ℂ) (a : M) : IsOpen (patch C E a) :=
  (C.opened a).inter (E.opened a)

lemma localEval (ho : IsOpen U) (ha : U ⊆ patch C E a)
    (hw : ∀ i, ScalarOn M U (fun x => coords E q a x (C.frame a x) (w x) i))
    (X : Fin q → TangentField M) (hx : ∀ j, VectorFieldOn M U (X j)) :
    E.SectionOn U (fun x => w x (fun i => X i x)) := by
  have ht := evalSmooth ho (b := C.frame a)
    (fun i => (C.smooth a i).mono (fun _ h => (ha h).1))
    (fun x h => C.onb a x (ha h).1) hw X hx
  intro c i
  exact changeFrame (a := a) (c := c) (s := fun x => w x (fun j => X j x))
    (ho.inter (E.opened c)) (fun _ h => (ha h.1).2) Set.inter_subset_right
    (fun j => (ht j).mono Set.inter_subset_left) i

abbrev bundle (E : SmoothBundle M ℂ) (q : ℕ) : SmoothBundle M ℂ where
  rank := size M.dim E.rank q
  fiber := Fiber E q
  patch := patch C E
  opened := opened C E
  covers := fun a => ⟨C.mem a,E.covers a⟩
  coord := fun a x => coords E q a x (C.frame a x)
  transition := by
    intro a c v
    let U := patch C E a ∩ patch C E c
    let w : BundleForm E q := fun x => (coords E q c x (C.frame c x)).symm v
    apply coordSmooth (w := w)
    intro t j
    have he := localEval C (w := w) (a := c) ((opened C E a).inter (opened C E c))
      Set.inter_subset_right (by intro i; simp only [w,LinearEquiv.apply_symm_apply]; exact contMDiffOn_const)
      (fun i y => C.frame a y (t i)) (fun i => (C.smooth a _).mono fun _ h => h.1.1)
    exact (he a j).mono (fun _ h => ⟨h,h.1.2⟩)

lemma smooth_iff (w : BundleForm E q) :
    (bundle C E q).SectionOn Set.univ w ↔ SmoothForm w := by
  constructor
  · intro h U ho X hx a j z hz
    let V := U ∩ patch C E z
    have hv : IsOpen V := ho.inter (opened C E z)
    have hV : z ∈ V := ⟨hz.1,C.mem z,E.covers z⟩
    have he := localEval C (w := w) (a := z) hv Set.inter_subset_right
      (fun i => (h z i).mono fun _ h => ⟨Set.mem_univ _,h.2⟩)
      X (fun i => (hx i).mono Set.inter_subset_left)
    exact ((he a j).contMDiffAt ((hv.inter (E.opened a)).mem_nhds ⟨hV,hz.2⟩)).contMDiffWithinAt
  · intro h a
    apply coordSmooth (w := w) (a := a) (b := C.frame a)
    intro t j
    exact (h _ (C.opened a) (fun i y => C.frame a y (t i))
      (fun i => C.smooth a _) a j).mono fun _ h => h.2

def onb (C : Charts g) (x : M) := C.frame x x

lemma onb_spec (x : M) : orthonormal g x (onb C x) := C.onb x x (C.mem x)

def induced (h : E.Metric) (q : ℕ) : (bundle C E q).Metric where
  h := fun x (u v : Fiber E q x) => (q.factorial : ℂ)⁻¹ * ∑ t : Fin q → Fin M.dim,
    h.h x (u (onb C x ∘ t)) (v (onb C x ∘ t))
  add := by
    intro x u v w
    simp only [add_apply,h.add,Finset.sum_add_distrib,mul_add]
  linear := by
    intro x c u v
    simp only [smul_apply,h.linear,← Finset.mul_sum]
    rw [mul_left_comm]
  hermitian := by
    intro x u v
    rw [star_mul,star_sum]
    simp only [star_inv₀,star_natCast,← h.hermitian]
    rw [mul_comm]
  positive := by
    intro x u hu
    classical
    let w : BundleForm E q := Function.update 0 x u
    have hw : w x = u := Function.update_self _ _ _
    have t := (Direct.contractionPos h w x (onb C x)).2 (hw.symm ▸ hu)
    unfold contraction at t
    rw [hw] at t
    change 0 < ((q.factorial:ℂ)⁻¹ * _).re
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul]
    exact mul_pos (by positivity) t
  smooth := by
    intro U ho u v hu hv z hz
    let V := U ∩ patch C E z
    have hV := ho.inter (opened C E z)
    have hz' : z ∈ V := ⟨hz,C.mem z,E.covers z⟩
    have sm (w : BundleForm E q) (hw : (bundle C E q).SectionOn U w)
        (t : Fin q → Fin M.dim) : E.SectionOn V (fun x => w x (C.frame z x ∘ t)) :=
      localEval C (w := w) (a := z) hV Set.inter_subset_right (hw z)
        (fun j x => C.frame z x (t j)) (fun j => (C.smooth z _).mono fun _ hy => hy.2.1)
    have H : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞
        (fun x => contraction h u v x (C.frame z x)) z := by
      unfold contraction
      apply ContMDiffAt.sum
      intro t _
      exact (h.smooth V hV _ _ (sm u hu t) (sm v hv t)).contMDiffAt (hV.mem_nhds hz')
    apply ContMDiffAt.contMDiffWithinAt
    apply ((contMDiffAt_const (c := (q.factorial:ℂ)⁻¹)).mul H).congr_of_eventuallyEq
    filter_upwards [hV.mem_nhds hz'] with y hy
    exact congrArg ((q.factorial:ℂ)⁻¹ * ·)
      (frameInvariant h u v (onb_spec C y) (C.onb z y hy.2.1))

variable (hc : Closed M) (hf : Flat D)

lemma derivative_exists (hc : Closed M) (hf : Flat D) (s : (bundle C E q).sections) :
      ∃ t : (bundle C E (q+1)).sections, CovariantExterior D s.val t.val := by
    obtain ⟨v,⟨hv,_⟩,_⟩ := Support.flatSquare hc D hf s.val ((smooth_iff C _).mp s.property)
    exact ⟨⟨v,(smooth_iff C _).mpr hv.2.1⟩,hv⟩

def derivative (hc : Closed M) (hf : Flat D) (q : ℕ) :
    (bundle C E q).sections →ₗ[ℂ] (bundle C E (q+1)).sections := by
  let A := derivative_exists C hc hf (q := q)
  exact { toFun := fun s => (A s).choose
          map_add' := fun s t => Subtype.ext (DeRhamSquare.flat_unique (A _).choose_spec
            (Direct.derivativeAdd (A s).choose_spec (A t).choose_spec))
          map_smul' := fun c s => Subtype.ext (DeRhamSquare.flat_unique (A _).choose_spec
            (Direct.derivativeScale c (A s).choose_spec)) }

lemma derivative_spec (s : (bundle C E q).sections) :
    CovariantExterior D s.val (derivative C hc hf q s).val := by
  exact (derivative_exists C hc hf s).choose_spec

lemma aboveTop {x : M} (he : M.dim < q) (u : Fiber E q x) : u = 0 := by
  letI := Module.restrictScalars ℝ ℂ (E.fiber x)
  apply (basis x).ext_alternating
  intro t ht
  exact (he.not_ge (by simpa using Fintype.card_le_of_injective t ht)).elim

structure OperatorsFor (C : Charts g) (D : E.Connection) where
  op : ∀ q, DifferentialOperator (bundle C E q) (bundle C E (q+1)) 1
  graph : ∀ q s, CovariantExterior D s.val (((op q).act s).val)

namespace OperatorsFor
variable {C : Charts g} (A : OperatorsFor C D)

abbrev B (C : Charts g) (E : SmoothBundle M ℂ) (i : Fin (M.dim+1)) := bundle C E i.val

def arrows (A : OperatorsFor C D) : Arrows (B C E) :=
  fun i j e => by
    change DifferentialOperator (bundle C E i.val) (bundle C E j.val) 1
    rw [← e]
    exact A.op i.val

lemma nextKernel (i : Fin (M.dim+1)) (s : (B C E i).sections) :
    block A.arrows i (nextDeg i) s = 0 ↔ CovariantExterior D s.val 0 := by
  rcases i with ⟨k,hk⟩
  by_cases h : k+1 < M.dim+1
  · rw [show nextDeg (⟨k,hk⟩ : Fin (M.dim+1)) = ⟨k+1,h⟩ by simp [nextDeg,h],block,dite_eq_left rfl]
    change (A.op k).act s = 0 ↔ _
    constructor
    · intro hz
      have H := A.graph k s
      rwa [hz] at H
    · intro H
      exact Subtype.ext (DeRhamSquare.flat_unique (A.graph k s) H)
  · have hz : ((A.op k).act s).val = 0 := funext fun x => aboveTop (by omega) _
    have H := A.graph k s
    rw [hz] at H
    exact iff_of_true (by simp [block,nextDeg,h]; rfl) H

lemma previousRange (i : Fin (M.dim+1)) (s : (B C E i).sections) :
    s ∈ LinearMap.range (block A.arrows (prev i) i) ↔ exactForm D i.val s.val := by
  rcases i with ⟨_|k,hk⟩
  · rw [block,dite_eq_right (by simp [prev])]
    change s ∈ LinearMap.range (0 : (bundle C E 0).sections →ₗ[ℂ] (bundle C E 0).sections) ↔
      s.val = 0
    simp only [LinearMap.range_zero,Submodule.mem_bot]
    exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  · rw [block,dite_eq_left (by simp [prev])]
    change s ∈ LinearMap.range (A.op k).act ↔ ∃ t : BundleForm E k, CovariantExterior D t s.val
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,A.graph k u⟩
    · rintro ⟨u,hu⟩
      let t : (bundle C E k).sections := ⟨u,(smooth_iff C _).mpr hu.1⟩
      exact ⟨t,Subtype.ext (DeRhamSquare.flat_unique (A.graph k t) hu)⟩

abbrev complex (A : OperatorsFor C D) (hc : Closed M) (hf : Flat D) : FirstOrderComplex M ℂ (M.dim+1) where
  B := B C E
  d := A.arrows
  square := by
    intro j
    apply LinearMap.ext
    intro s
    apply (A.nextKernel j _).mpr
    have H := (A.previousRange j _).mp ⟨s,rfl⟩
    generalize block A.arrows (prev j) j s = t at H ⊢
    rcases j with ⟨_|k,hk⟩
    · change t.val = 0 at H
      rw [H]
      exact Direct.closedZero hf
    · obtain ⟨u,hu⟩ := H
      obtain ⟨v,⟨hv,hz⟩,_⟩ := Support.flatSquare hc D hf u hu.1
      exact DeRhamSquare.flat_unique hv hu ▸ hz

end OperatorsFor

open SymbolRules Transport.Native
variable {T : SmoothBundle M ℂ} {m : ℕ}

lemma linearExpr {ι κ : Type} [Fintype ι]
    (L : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) {p : T.sections → M → ι → ℂ}
    (hp : ∀ i, Expr T a U m (fun s y => p s y i)) (j : κ) :
    Expr T a U m (fun s y => L (p s y) j) := by
  classical
  refine (Expr.sum Finset.univ fun i _ => (hp i).mul
    (f := fun _ => L (Pi.single i 1) j) (fun _ _ => contMDiffAt_const)).congr ?_
  intro s y _
  have e : ∑ i, p s y i • (Pi.single i 1 : ι → ℂ) = p s y := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  dsimp only
  conv => rhs; rw [← e]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma inputExpr (ho : IsOpen U) (hu : U ⊆ chartDomain a ∩ patch C E a)
    (X : Fin q → TangentField M) (hx : ∀ i, VectorFieldOn M U (X i))
    (j : Fin E.rank) :
    Expr (bundle C E q) a U 0 (fun s y => E.coord a y (s.val y (fun i => X i y)) j) := by
  have H (t : Fin q → Fin M.dim) :
      Expr (bundle C E q) a U 0 (fun s y => E.coord a y (s.val y (C.frame a y ∘ t)) j) := by
    refine (linearExpr (entries.comp flatten.symm.toLinearMap)
      (p := fun (s : (bundle C E q).sections) y => coords E q a y (C.frame a y) (s.val y))
      (fun i => Expr.coordinates (E := bundle C E q) (fun _ h => (hu h).1) i) (t,j)).congr ?_
    exact fun s y _ => evalCoords a y _ _ t j
  let f := fun (t : Fin q → Fin M.dim) y => ∏ i, g.g y (C.frame a y (t i)) (X i y)
  have hs (t) (y) (hy : y ∈ U) : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun z => (f t z : ℂ)) y := by
    apply ContMDiffAt.clm_apply (contMDiffAt_const (c := Complex.ofRealCLM))
    change ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ (fun z => ∏ i, g.g z (C.frame a z (t i)) (X i z)) y
    exact ContMDiffAt.prod fun i _ => (g.smooth _ ho _ _
      ((C.smooth a (t i)).mono (fun _ h => (hu h).2.1)) (hx i)).contMDiffAt (ho.mem_nhds hy)
  refine (Expr.sum Finset.univ fun t _ => (H t).mul (hs t)).congr ?_
  intro s y hy
  letI := Module.restrictScalars ℝ ℂ (E.fiber y)
  change _ = component E a j y (s.val y (fun i => X i y))
  rw [expand (s.val y) (C.frame a y),map_sum]
  simp only [coord (C.onb a y (hu hy).2.1),map_smul,Complex.real_smul]
  rfl

open DeRhamSquare
lemma chartFormula (hf : Flat D) {v : BundleForm E (q+1)} (hw : CovariantExterior D w v) :
    (bundleCalc D hf).ChartFormula w v := by
  have hr : (bundleCalc D hf).Regular w := hw.1
  have h := (bundleCalc D hf).compatible (bundle_product D hf) (bundle_homogeneous D hf)
    (by
      intro U ho s t hs e a i
      apply (hs a i).congr
      intro y hy
      rw [e y hy.1]) hr
  have he : (bundleCalc D hf).exterior (bundle_homogeneous D hf) hr = v := by
    funext x
    letI := Module.restrictScalars ℝ ℂ (E.fiber x)
    apply AlternatingMap.ext
    intro t
    rw [Calculus.exterior_eval]
    refine Eq.trans ?_ (hw.2.2 x t).symm
    apply Finset.sum_congr rfl
    intro i _
    rw [← Int.cast_smul_eq_zsmul ℂ,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rfl
  exact he ▸ h.2

include hc in
lemma part_eq {x : M} (hx : x ∈ chartDomain a) (f : M → ℂ)
    (hf : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ f x) (i : Fin M.dim) :
    part a i f x = @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) f x (coordField a i x)) := by
  let c := extChartAt M.model a
  have he : (f ∘ c.symm) ∘ c =ᶠ[𝓝 x] f := by
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hx] with y hy
    exact congrArg f (c.left_inv hy)
  have hm := (inChart hc hx hf).differentiableAt (by simp)
  have hmd : MDifferentiableAt 𝓘(ℝ,Model M) 𝓘(ℝ,ℂ) (f ∘ c.symm) (c x) :=
    mdifferentiableAt_iff_differentiableAt.mpr hm
  have h := mfderiv_comp_apply x hmd ((chartSmooth hx).mdifferentiableAt (by simp))
    (coordField a i x)
  rw [he.mfderiv_eq,mfderiv_eq_fderiv] at h
  have ht : components a x (coordField a i x) = components a a (basis a i) :=
    ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm
  rw [TensorCalculus.coord_basis,Pi.basisFun_apply] at ht
  change _ = fderiv ℝ (f ∘ c.symm) (c x) (components a x (coordField a i x)) at h
  rw [ht] at h
  exact h.symm

open TensorCalculus

include hc in
lemma covExpr (D : E.Connection) (ho : IsOpen U) (hu : U ⊆ chartDomain a ∩ patch C E a)
    (X : Fin q → TangentField M) (hx : ∀ i, VectorFieldOn M U (X i))
    (l : Fin M.dim) (j : Fin E.rank) :
    Expr (bundle C E q) a U 1 (fun s y =>
      E.coord a y (covD D (fun x => s.val x (fun i => X i x)) y (coordField a l y)) j) := by
  have ht := inputExpr C ho hu X hx
  have ha : U ⊆ chartDomain a := fun _ h => (hu h).1
  have he : U ⊆ E.patch a := fun _ h => (hu h).2.2
  have hs (k : Fin E.rank) (y : M) (hy : y ∈ U) :=
    (ParallelFrames.entrySmooth D ho he
      (show VectorFieldOn M U (coordField a l) from (extend_smooth a _).mono ha) j k).contMDiffAt
        (ho.mem_nhds hy)
  refine (((ht j).diff hc ho hu ha l).add (Expr.sum Finset.univ fun k _ =>
    ((ht k).mono (by decide : 0 ≤ 1)).mul (hs k))).congr ?_
  intro s y hy
  have hsec := (smooth_iff C _).mp s.property U ho X hx
  dsimp only
  rw [ParallelFrames.covCoordinates D ho he _ hsec y hy (coordField a l y) j,
    part_eq hc (ha hy) _ ((ht j).smoothAt hc ho hu s hy)]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma expandChart {x : M} (hx : x ∈ chartDomain a) (u : Fiber E q x)
    (X : Fin q → Tangent M x) :
    u X = ∑ t : Fin q → Fin M.dim, ((∏ i, coframe a (t i) x (X i) : ℝ) : ℂ) •
      (@id (E.fiber x) (u (fun i => coordField a (t i) x))) := by
  letI := Module.restrictScalars ℝ ℂ (E.fiber x)
  have h := u.toMultilinearMap.map_sum (α := fun _ => Fin M.dim)
    (fun i j => coframe a j x (X i) • coordField a j x)
  simp only [TensorCalculus.coframe_span hx, MultilinearMap.map_smul_univ] at h
  exact h

lemma outputExpr (ho : IsOpen U) (hu : U ⊆ chartDomain a ∩ patch C E a)
    (V : T.sections → BundleForm E q)
    (hv : ∀ (t : Fin q → Fin M.dim) j, Expr T a U m
      (fun s y => E.coord a y (V s y (fun i => coordField a (t i) y)) j))
    (k : Fin (size M.dim E.rank q)) :
    Expr T a U m (fun s y => coords E q a y (C.frame a y) (V s y) k) := by
  obtain ⟨L,hL⟩ := (entries (n := M.dim) (r := E.rank) (q := q)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr entries_inj)
  let p := fun s y => entries (flatten.symm (coords E q a y (C.frame a y) (V s y)))
  have hP : ∀ i, Expr T a U m (fun s y => p s y i) := by
    rintro ⟨t,j⟩
    let f := fun (r : Fin q → Fin M.dim) y => ∏ i, coframe a (r i) y (C.frame a y (t i))
    have hs (r) (y) (hy : y ∈ U) : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ (fun z => (f r z : ℂ)) y := by
      apply ContMDiffAt.clm_apply (contMDiffAt_const (c := Complex.ofRealCLM))
      change ContMDiffAt M.model 𝓘(ℝ,ℝ) ∞ (fun z => ∏ i, coframe a (r i) z (C.frame a z (t i))) y
      exact ContMDiffAt.prod fun i _ => (TensorCalculus.coframe_smooth (x := a) (r i) _ ho
        (fun _ h => (hu h).1) _ ((C.smooth a (t i)).mono fun _ h => (hu h).2.1)).contMDiffAt
          (ho.mem_nhds hy)
    refine (Expr.sum Finset.univ fun r _ => (hv r j).mul (hs r)).congr ?_
    intro s y hy
    unfold p
    dsimp only
    rw [evalCoords,expandChart (hu hy).1,map_sum,Finset.sum_apply]
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,id]
    rfl
  refine (linearExpr (flatten.toLinearMap.comp L) hP k).congr ?_
  intro s y _
  have e (z : Standard M.dim E.rank q) : L (entries z) = z := DFunLike.congr_fun hL z
  simp [p,e]

lemma derivativeExpr (ho : IsOpen U) (hu : U ⊆ chartDomain a ∩ patch C E a)
    (j : Fin (size M.dim E.rank (q+1))) :
    Expr (bundle C E q) a U 1 (fun s y => coords E (q+1) a y (C.frame a y)
      ((derivative C hc hf q s).val y) j) := by
  apply outputExpr C ho hu (fun s => (derivative C hc hf q s).val)
  intro t k
  let X := fun (i : Fin (q+1)) (l : Fin q) => coordField a (t (i.succAbove l))
  have hX (i l) : VectorFieldOn M U (X i l) :=
    (extend_smooth a _).mono fun _ h => (hu h).1
  refine (Expr.sum Finset.univ fun i _ =>
    (covExpr hc C D ho hu (X i) (hX i) (t i) k).mul
      (f := fun _ => (-1:ℂ)^i.val) (fun _ _ => contMDiffAt_const)).congr ?_
  intro s y hy
  have H := chartFormula hf (derivative_spec C hc hf s) a (basis a ∘ t) y (hu hy).1
  apply Eq.symm
  refine (congrArg (fun w : E.fiber y => E.coord a y w k) H).trans ?_
  rw [map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.cast_smul_eq_zsmul ℂ,Int.cast_pow,Int.cast_neg,Int.cast_one,map_smul]
  rfl

def operators (C : Charts g) (hc : Closed M) (hf : Flat D) : OperatorsFor C D := by
  have ex (q : ℕ) := operatorOfExpressions (m := 1) hc (derivative C hc hf q)
    (fun _ => Set.univ) (fun _ => isOpen_univ) (fun _ => Set.mem_univ _) (by
      intro a b j
      exact derivativeExpr C hc hf
        ((((isOpen_extChartAt_source a).inter (opened C E a)).inter (opened C E a)).inter isOpen_univ)
        (fun _ h => h.1.1) j)
  refine ⟨fun q => (ex q).choose,?_⟩
  intro q s
  rw [(ex q).choose_spec]
  exact derivative_spec C hc hf s

include hc in
lemma basisSelf (x : M) (i : Fin M.dim) : chartBasis x x i = coordField x i x := by
  have hx : x ∈ chartDomain x := mem_extChartAt_source _
  let e := extChartAt M.model x
  have H : e ∘ e.symm =ᶠ[𝓝 (e x)] id := by
    filter_upwards [chartTarget hc hx] with y hy using e.right_inv hy
  rw [basisDerivative hc hx i,H.fderiv_eq,fderiv_id]
  rw [coordField,extend_self]
  simp only [basis,Module.Basis.map_apply,Pi.basisFun_apply]; rfl

include hc in
lemma phaseFormula {F : SmoothBundle M ℂ} (P : DifferentialOperator E F 1)
    {x : M} {ξ : Cotangent M x} {f : M → ℂ} (hφ : Phase f ξ)
    (s v : E.sections) (hv : ∀ y, v.val y = f y • s.val y) :
    (P.act v).val x = P.symbol x ξ (s.val x) := by
  let e := extChartAt M.model x
  have hx : x ∈ chartDomain x := mem_extChartAt_source _
  have he : e.symm (e x) = x := e.left_inv hx
  let u := fun (j : Fin E.rank) z => E.coord x (e.symm z) (s.val (e.symm z)) j
  have hf : ContMDiffAt M.model 𝓘(ℝ,ℂ) ∞ f x := contMDiffOn_univ.mp hφ.1 x
  have hd (i) : fderiv ℝ (f ∘ e.symm) (e x) (Pi.single i 1) =
      Complex.I * ξ (chartBasis x x i) := by
    rw [basisSelf hc x i]
    exact (part_eq hc hx f hf i).trans (hφ.2.2 _)
  have hu (j) : ContDiffAt ℝ ∞ (u j) (e x) :=
    inChart hc hx (SymbolRules.coordSmooth s (E.covers x) j)
  have hs (j) : (fun y => E.coord x (e.symm y) (v.val (e.symm y)) j) =ᶠ[𝓝 (e x)]
      fun y => (f ∘ e.symm) y ^ 1 * u j y := by
    filter_upwards with y
    simp [hv,u]
  apply (F.coord x x).injective
  change _ = F.coord x x ((F.coord x x).symm ((P.symbolMatrix x ξ).mulVec (E.coord x x (s.val x))))
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rw [testFormula P x x ⟨⟨hx,E.covers x⟩,F.covers x⟩ v _ u (inChart hc hx hf) hu
    (show (f ∘ e.symm) (e x) = 0 by rw [Function.comp_apply,he,hφ.2.1]) hs i]
  have hu' (j) : u j (extChartAt M.model x x) = E.coord x x (s.val x) j := by unfold u; rw [he]
  dsimp only [e] at hd
  unfold Matrix.mulVec dotProduct DifferentialOperator.symbolMatrix
  simp only [hu',hd,Nat.factorial_one,Nat.cast_one,one_mul,Finset.sum_mul,
    RCLike.re_to_complex,RCLike.im_to_complex,Complex.re_add_im]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => by ring
namespace OperatorsFor
variable {C : Charts g} (A : OperatorsFor C D)

include hc in
lemma symbolGraph (x : M) (ξ : Cotangent M x) (q : ℕ) (v : Fiber E q x) :
    ExteriorMultiply (Complex.I • Complex.ofRealCLM.toLinearMap.comp ξ)
      v ((A.op q).symbol x ξ v) := by
  obtain ⟨f,hf⟩ := Support.phases hc x ξ
  obtain ⟨s,hs⟩ := extendScalarColumn (bundle C E q) x v (fun _ => 1)
    (Eventually.of_forall fun _ => contMDiffAt_const)
  have hv : s.val x = v := by simpa using hs.self_of_nhds
  let t : (bundle C E q).sections :=
    ⟨fun y => f y • s.val y,by
      intro a j
      simp only [map_smul,Pi.smul_apply,smul_eq_mul]
      exact (hf.1.mono Set.inter_subset_left).mul (s.property a j)⟩
  have ht := Support.flatSymbol hf D s.val _ (A.graph q t) ((smooth_iff C _).mp s.property)
  rw [phaseFormula hc (A.op q) hf s t (fun _ => rfl),hv] at ht
  exact ht


include hc in
lemma columnGraph (x : M) (ξ : Cotangent M x) (q : ℕ)
    (u : Fin (bundle C E q).rank → ℂ) :
    ExteriorMultiply (Complex.I • Complex.ofRealCLM.toLinearMap.comp ξ)
      (((bundle C E q).coord x x).symm u)
      (((bundle C E (q+1)).coord x x).symm
        (Matrix.toLin' ((A.op q).symbolMatrix x ξ) u)) := by
  have H := A.symbolGraph hc x ξ q (((bundle C E q).coord x x).symm u)
  simp only [DifferentialOperator.symbol,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] at H
  exact H

lemma elliptic : (A.complex hc hf).Elliptic := by
  intro x ξ hξ i
  let θ := Complex.I • Complex.ofRealCLM.toLinearMap.comp ξ
  have K : FormSymbols.Exact θ (E.fiber x) (fun _ _ => True) :=
    (resultC01_03.2.2.2.2.2.2.2 hc x ξ hξ).2.1 D hf
  let L := fun q => ((bundle C E q).coord x x).symm
  have ker (j : Fin (M.dim+1)) (u : Fin ((A.complex hc hf).B j).rank → ℂ) :
      u ∈ LinearMap.ker ((A.complex hc hf).symbolBlock x ξ j (nextDeg j)) ↔
        ExteriorMultiply θ (L j.val u) 0 := by
    rw [LinearMap.mem_ker]
    rcases j with ⟨k,hk⟩
    have G := A.columnGraph hc x ξ k u
    by_cases h : k+1 < M.dim+1
    · rw [show nextDeg (⟨k,hk⟩ : Fin (M.dim+1)) = ⟨k+1,h⟩ by simp [nextDeg,h],
        FirstOrderComplex.symbolBlock,dite_eq_left rfl]
      change Matrix.toLin' ((A.op k).symbolMatrix x ξ) u = 0 ↔ _
      constructor
      · intro z
        rw [z,map_zero] at G
        exact G
      · intro H
        apply (L (k+1)).injective
        rw [map_zero]
        exact (K.1 k _ trivial).unique ⟨trivial,G⟩ ⟨trivial,H⟩
    · have z := aboveTop (E := E) (q := k+1) (x := x) (by omega)
        (L (k+1) (Matrix.toLin' ((A.op k).symbolMatrix x ξ) u))
      exact iff_of_true (by simp [FirstOrderComplex.symbolBlock,nextDeg,h]; rfl)
        (z ▸ (show ExteriorMultiply θ (L k u)
          (L (k+1) (Matrix.toLin' ((A.op k).symbolMatrix x ξ) u)) from G))
  apply Submodule.ext
  intro u
  rw [ker i u]
  rcases i with ⟨_|k,hk⟩
  · rw [FirstOrderComplex.symbolBlock,dite_eq_right (by simp [prev]),
      LinearMap.range_zero,Submodule.mem_bot]
    constructor
    · rintro rfl
      rw [map_zero]
      intro t
      simp
    · intro H
      apply (L 0).injective
      rw [map_zero]
      exact K.2.1 _ trivial H
  · rw [FirstOrderComplex.symbolBlock,dite_eq_left (by simp [prev])]
    change u ∈ LinearMap.range (Matrix.toLin' ((A.op k).symbolMatrix x ξ)) ↔
      ExteriorMultiply θ (L (k+1) u) 0
    rw [K.2.2 k _ trivial]
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨L k v,trivial,A.columnGraph hc x ξ k v⟩
    · rintro ⟨δ,_,hd⟩
      obtain ⟨v,rfl⟩ := (L k).surjective δ
      exact ⟨v,(L (k+1)).injective ((K.1 k _ trivial).unique
        ⟨trivial,A.columnGraph hc x ξ k v⟩ ⟨trivial,hd⟩)⟩
end OperatorsFor

open SmoothManifolds MeasureTheory
open scoped ENNReal CompactlySupported

lemma gramPos (g : RiemannianMetric M) (x : M) (b : Frame M x) :
    0 < (Geometry.gram g x b).det :=
  (MetricVolumeResults.bilinear_gram_posDef (g.g x) (g.symm x) (g.positive x) b).det_pos

lemma volumeON (g : RiemannianMetric M) (x : M) (b c : Frame M x)
    (hb : orthonormal g x b) : volumeDensity g x c = |(b.toMatrix c).det| := by
  have H : Geometry.gram g x c = (b.toMatrix c).transpose * b.toMatrix c := by
    ext i j
    simp only [Geometry.gram,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
      Module.Basis.toMatrix_apply]
    conv => lhs; rw [← b.sum_repr (c i)]
    rw [map_sum,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul,LinearMap.smul_apply,smul_eq_mul,coord hb (c j)]
  rw [volumeDensity,H,Matrix.det_mul,Matrix.det_transpose,← sq,Real.sqrt_sq_eq_abs]

def density (g : RiemannianMetric M) : PositiveDensity M where
  value := volumeDensity g
  positive x b := Real.sqrt_pos.mpr (gramPos g x b)
  change := by
    intro x b c
    obtain ⟨z,hz⟩ := existsON g x
    rw [volumeON g x z c hz,volumeON g x z b hz,mul_comm,← abs_mul,← Matrix.det_mul,
      Module.Basis.toMatrix_mul_toMatrix]
  smooth := by
    intro U ho b hb x hx
    have H := TensorCalculus.smooth_det (fun y => Geometry.gram g y (b y)) (x := x)
      (fun i j => (g.smooth U ho _ _ (hb i) (hb j)).contMDiffAt (ho.mem_nhds hx))
    change ContMDiffWithinAt M.model 𝓘(ℝ,ℝ) ∞ (fun y => Real.sqrt (Geometry.gram g y (b y)).det) U x
    let f := fun y => (Geometry.gram g y (b y)).det
    change ContMDiffWithinAt M.model 𝓘(ℝ,ℝ) ∞ (Real.sqrt ∘ f) U x
    exact ((contDiffAt_id (𝕜 := ℝ) (x := (Geometry.gram g x (b x)).det) (n := ∞)).sqrt
      (gramPos g x _).ne').comp_contMDiffWithinAt (f := f) (show ContMDiffWithinAt M.model 𝓘(ℝ,ℝ) ∞ f U x from H.contMDiffWithinAt)

lemma weight_eq (g : RiemannianMetric M) (a x : M) (hx : x ∈ chartDomain a) :
    Sobolev.rho (density g) a x = Integration.weight g a x := by
  rw [rho_adapted (density g) a hx]
  have he : ⇑(adaptedBasis a x) = Geometry.chartFrame a x := by
    funext i
    have ht : x ∈ (tangentTriv a).baseSet := by rw [tangentBase]; exact hx
    have hy := hx
    rw [chartDomain,extChartAt_source] at hy
    unfold adaptedBasis
    erw [dite_eq_left ht,Bundle.Trivialization.basisAt,Module.Basis.map_apply]
    apply ((tangentTriv a).continuousLinearEquivAt ℝ x ht).injective
    erw [ContinuousLinearEquiv.apply_symm_apply]
    have h : components a x (coordField a i x) = components a a (basis a i) :=
      ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm
    rw [TensorCalculus.coord_basis] at h
    erw [← h]
    have hm := TangentBundle.continuousLinearMapAt_trivializationAt (I := M.model) hy
    change _ = (tangentTriv a ⟨x,coordField a i x⟩).2
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ ht]
    exact (DFunLike.congr_fun hm (coordField a i x)).symm
  change Real.sqrt (Matrix.of (fun i j => g.g x (adaptedBasis a x i) (adaptedBasis a x j))).det = _
  rw [he]
  rfl


open P202.Geometry.RiemannianVolume
open private chartEmbedding chartWeight measure_chart_local from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

lemma mapDensity {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : MeasurableEmbedding f) (μ : Measure Y) (w : X → ℝ≥0∞)
    (v : Y → ℝ≥0∞) (e : ∀ x, w x = v (f x)) :
    Measure.map f ((μ.comap f).withDensity w) = (μ.restrict (Set.range f)).withDensity v := by
  rw [← hf.map_comap]
  ext s hs
  rw [hf.map_apply,withDensity_apply _ (hf.measurable hs),withDensity_apply _ hs,
    hf.restrict_map,hf.lintegral_map]
  simp_rw [e]

local instance meas (M : Manifold) : MeasurableSpace M := borel M
local instance bor (M : Manifold) : BorelSpace M := ⟨rfl⟩

lemma volumeMeasure (g : RiemannianMetric M) :
    ∃ ν : Sobolev.DensityMeasure (density g), IsFiniteMeasureOnCompacts ν.μ ∧
      ∀ f : C_c(M, ℝ), (∫ x, f x ∂ν.μ) = P202.VolumeData.integral (Transport.metric g) f := by
  let G := Transport.metric g
  obtain ⟨μ,hr,hfin,he,_⟩ := measure_chart_exists G
  letI : μ.Regular := hr
  refine ⟨⟨μ,?_⟩,⟨hfin⟩,he⟩
  intro a
  let c := Atlas.chart M a
  let e := extChartAt M.model a
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  have hm := M.compatible (chart_mem_atlas _ a)
  have emb : MeasurableEmbedding (chartEmbedding c) :=
    (MeasurableEmbedding.subtype_coe (isClosed_modelSet M.dim M.kind).measurableSet).comp
      ((MeasurableEmbedding.subtype_coe c.open_target.measurableSet).comp
        c.toHomeomorphSourceTarget.measurableEmbedding)
  have hsrc : e.source = c.source := extChartAt_source M.model a
  have hval : (e ∘ (Subtype.val : c.source → M)) = chartEmbedding c :=
    funext fun p => Support.AtlasComparison.extValue M a p.val
  have ht : e.target = Set.range (chartEmbedding c) := by
    rw [← e.image_source_eq_target,hsrc,← hval,Set.range_comp,Subtype.range_coe]
  have hmap : Measure.map e (μ.restrict e.source) =
      Measure.map (chartEmbedding c) (μ.comap (Subtype.val : c.source → M)) := by
    have ha : AEMeasurable e (μ.restrict e.source) := (continuousOn_extChartAt (I := M.model) a).aemeasurable (isOpen_extChartAt_source a).measurableSet
    rw [hsrc,← map_comap_subtype_coe c.open_source.measurableSet] at ha ⊢
    rw [ha.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable,hval]
  change Measure.map e (μ.restrict e.source) = (volume.restrict e.target).withDensity _
  rw [hmap,measure_chart_local G μ he K c hm,ht]
  apply mapDensity emb
  intro p
  have hx : p.val ∈ chartDomain a := by change p.val ∈ e.source; rw [hsrc]; exact p.property
  rw [show chartEmbedding c p = e p.val from (Support.AtlasComparison.extValue M a p.val).symm]
  change _ = ENNReal.ofReal (Sobolev.rho (density g) a (e.symm (e p.val)))
  rw [e.left_inv hx,weight_eq g a _ hx]
  change ENNReal.ofReal (MetricVolumeData.densityCoefficient K c hm p (P202.VolumeData.density G p.val)) = _
  rw [(density_coordinates G K c hm p).1]
  have hg : Integration.SameMetric g G := Transport.pairing_eq g
  unfold Integration.SameMetric at hg
  unfold Integration.weight P202.VolumeData.gramMatrix
  simp only [c,Support.Integration.frameCoords,hg]


open private volumeSeries from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration

include hc in
lemma integrateVolume (g : RiemannianMetric M) (P : ChartPartition M)
    (ν : Sobolev.DensityMeasure (density g)) (hfin : IsFiniteMeasureOnCompacts ν.μ)
    (he : ∀ f : C_c(M, ℝ), (∫ x, f x ∂ν.μ) = P202.VolumeData.integral (Transport.metric g) f)
    (f : M → ℂ) (hf : Continuous f) :
    (∑' i : P.indices, ∫ z in Direct.domain P i,
      let a := P.center i
      let x := (extChartAt M.model a).symm z
      Integration.weight g a x • f x) = ∫ x, f x ∂ν.μ := by
  letI : CompactSpace M := hc.1
  letI := hfin
  have hi : Integrable f ν.μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  let W := fun (i : P.indices) (z : Model M) =>
    let a := P.center i
    let x := (extChartAt M.model a).symm z
    Integration.weight g a x • f x
  have cs (L : ℂ →L[ℝ] ℝ) :
      (∀ i, IntegrableOn (fun z => L (W i z)) (Direct.domain P i)) ∧
      HasSum (fun i => ∫ z in Direct.domain P i, L (W i z)) (L (∫ x, f x ∂ν.μ)) := by
    let F : C_c(M, ℝ) := ⟨⟨L ∘ f,L.continuous.comp hf⟩,HasCompactSupport.of_compactSpace _⟩
    have S := volumeSeries (Transport.metric g) K P F
      (fun a x => L (Integration.weight g a x • f x)) (by
        intro a x hx
        have hg : Integration.SameMetric g (Transport.metric g) := Transport.pairing_eq g
        unfold Integration.SameMetric at hg
        unfold Integration.weight P202.VolumeData.gramMatrix
        simp only [Support.Integration.frameCoords,hg,map_smul,smul_eq_mul]
        exact mul_comm _ _)
    rw [← L.integral_comp_comm hi]
    exact ⟨S.1, (he F).symm ▸ S.2⟩
  have hw (i) : IntegrableOn (W i) (Direct.domain P i) :=
    Integrable.re_im_iff.mp ⟨(cs Complex.reCLM).1 i,(cs Complex.imCLM).1 i⟩
  apply HasSum.tsum_eq
  apply (Complex.hasSum_iff _ _).mpr
  exact ⟨(cs Complex.reCLM).2.congr_fun (fun i => (Complex.reCLM.integral_comp_comm (hw i)).symm),
    (cs Complex.imCLM).2.congr_fun (fun i => (Complex.imCLM.integral_comp_comm (hw i)).symm)⟩

include hc in
lemma comparePair (h : E.Metric) (P : ChartPartition M)
    (ν : Sobolev.DensityMeasure (density g)) (hfin : IsFiniteMeasureOnCompacts ν.μ)
    (he : ∀ f : C_c(M, ℝ), (∫ x, f x ∂ν.μ) = P202.VolumeData.integral (Transport.metric g) f)
    (u v : (bundle C E q).sections) :
    L2 g h P (onb C) u.val v.val =
      Sobolev.l2Pair ν (induced C h q) Set.univ u.val v.val := by
  let f := fun x => (induced C h q).h x (u.val x) (v.val x)
  have H : Continuous f := (contMDiffOn_univ.mp
    ((induced C h q).smooth _ isOpen_univ _ _ u.property v.property)).continuous
  unfold Sobolev.l2Pair
  rw [setIntegral_univ,← integrateVolume hc g P ν hfin he f H]
  apply tsum_congr
  intro i
  dsimp only
  apply congrArg (fun f : Model M → ℂ => ∫ z in Direct.domain P i, f z)
  funext z
  rw [Complex.real_smul,mul_assoc]
  rfl

def adjointData (hc : Closed M) (hf : Flat D) (A : OperatorsFor C D) (h : E.Metric) :
    (A.complex hc hf).Adjoints := by
  let H := fun (i : Fin (M.dim+1)) => induced C h i.val
  have ex (i j : Fin (M.dim+1)) (e : i.val+1=j.val) :=
    (SymbolRules.adjoints hc (density g) (H i) (H j) (A.arrows i j e)).1
  exact ⟨density g,H,fun i j e => (ex i j e).choose,fun i j e => (ex i j e).choose_spec⟩

def realization (hc : Closed M) (hf : Flat D) (h : E.Metric) (P : ChartPartition M) :
    DeRhamComplex g D h := by
  let A := operators C hc hf
  let V := volumeMeasure g
  exact
    { C := A.complex hc hf
      elliptic := A.elliptic hc hf
      A := adjointData C hc hf A h
      ν := V.choose
      P := P
      b := onb C
      onb := onb_spec C
      form := fun _ s => s.val
      inj := fun _ => Subtype.val_injective
      add := fun _ _ _ => rfl
      scale := fun _ _ _ _ _ => rfl
      smooth := fun _ s => (smooth_iff C _).mp s.property
      onto := fun _ u hu => ⟨⟨u,(smooth_iff C u).mpr hu⟩,rfl⟩
      closed := A.nextKernel
      exact := A.previousRange
      metric := fun i u v => comparePair hc C h P V.choose V.choose_spec.1 V.choose_spec.2 u v }

lemma chartPartition (hc : Closed M) : Nonempty (ChartPartition M) := by
  classical
  letI : CompactSpace M := hc.1
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (chartDomain (M := M))
    (fun i => isOpen_extChartAt_source i)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,mem_extChartAt_source x⟩)
  let n := Fintype.card s
  let e : Fin n ≃ ↥s := (Fintype.equivFin s).symm
  let f : Fin n → Set M := fun i => chartDomain (e i).val
  have hm (i) : MeasurableSet (f i) := (isOpen_extChartAt_source _).measurableSet
  have hmeas (i) : MeasurableSet (disjointed f i) := by
    rw [disjointed_eq_inter_compl]
    exact (hm i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hm j).compl)
  have hcov : (⋃ i, disjointed f i) = Set.univ := by
    rw [iUnion_disjointed]
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨a,ha,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨a,ha⟩,by unfold f; rw [e.apply_symm_apply]; exact hx⟩
  let l : Set.Iio n ≃ Fin n := ⟨fun i => ⟨i.val,i.property⟩,fun i => ⟨i.val,i.isLt⟩,
    fun _ => rfl,fun _ => rfl⟩
  refine ⟨⟨Set.Iio n,fun i => (e (l i)).val,fun i => disjointed f (l i),
    fun i => hmeas _,fun i => disjointed_subset f _,fun i j h =>
      disjoint_disjointed f (l.injective.ne h),?_⟩⟩
  exact (l.surjective.iUnion_comp (disjointed f)).trans hcov

end FormBundle

/-- The section realization used for Hodge theory exists for the given data. -/
def modelResult : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (g : RiemannianMetric M)
    {E : SmoothBundle M ℂ} (D : E.Connection) (h : E.Metric), Flat D →
    Nonempty (DeRhamComplex g D h)

theorem modelExists : modelResult := by
  intro M hc g E D h hf
  obtain ⟨P⟩ := FormBundle.chartPartition hc
  exact ⟨FormBundle.realization (FormBundle.charts g) hc hf h P⟩

theorem Direct.pairingDuality : pairingResult := by
  apply Direct.reducePairing
  intro M hc g o E D h hf hh P
  let R := FormBundle.realization (FormBundle.charts g) hc hf h P
  exact ⟨Direct.representativesOfModel hc hf hh R o,Direct.sesquilinear hc h o P hf,
    Direct.definiteForms hc g o h P⟩

end IndexGeometry.GEO12.C02_04
