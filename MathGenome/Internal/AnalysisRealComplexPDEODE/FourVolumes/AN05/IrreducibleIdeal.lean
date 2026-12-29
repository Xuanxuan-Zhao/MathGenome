import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.IrreducibleIdeal
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OKA
import Mathlib.RingTheory.Localization.Integer

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_PARAM
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FiniteSheaf
noncomputable section
open Filter Topology TopologicalSpace
open scoped Classical
namespace FourVolumes.AN05.IrreducibleIdeal
open Sheets
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency.types false
variable {n d r : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d}
variable {I : Type} [Fintype I]

open Polynomial in
lemma interpolate {q : ℕ} (hq : 0 < q) (t c : Fin q → ℂ) (ht : Function.Injective t)
    (h : ∀ i, ∑ j, c j * t i ^ j.val = 0) : ∀ j, c j = 0 := by
  let p := ∑ j : Fin q, C (c j) * X ^ j.val
  have hp : p = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p ht
    · intro i
      simpa [p,eval_finsetSum] using h i
    rw [Fintype.card_fin]
    apply Nat.lt_of_le_of_lt _ (Nat.sub_lt hq Nat.one_pos)
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    omega
  intro j
  have e := congrArg (fun f : ℂ[X] => f.coeff j.val) hp
  simpa [p,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj] using e

/-- Clear the power-basis coordinates of a finite list at once. This allows a
common denominator in place of a prescribed power of the discriminant. -/
lemma clearBasis (a : ProjectionData b) (u : I → ProjectionR P) :
    ∃ (D : Rn d) (M : Fin a.q → I → Rn d), D ≠ 0 ∧
      ∀ i, projectionInclusion b D * u i =
        ∑ j, projectionInclusion b (M j i) * a.theta ^ j.val := by
  let := b.prime
  let f := algebraMap (ProjectionR P) (ProjectionL P)
  choose v hv using fun i => (a.powerBasis (f (u i))).exists
  obtain ⟨D,hD⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (Rn d))
    Finset.univ (fun p : Fin a.q × I => v p.2 p.1)
  choose M hM using fun (j : Fin a.q) (i : I) => hD (j,i) (Finset.mem_univ _)
  refine ⟨D,M,nonZeroDivisors.ne_zero D.property,fun i => ?_⟩
  apply IsFractionRing.injective (ProjectionR P) (ProjectionL P)
  change f _ = f _
  rw [map_mul,hv,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have e : algebraMap (Rn d) (ProjectionK d) (M j i) =
      algebraMap (Rn d) (ProjectionK d) D.val * v i j := by
    rw [hM, Algebra.smul_def]
  rw [map_mul,map_pow]
  unfold f
  rw [← a.extendsBase, ← a.extendsBase, e, map_mul, mul_assoc]

def Near (x : Cn n) (f : Cn n → ℂ) : Prop :=
  ∃ U, IsOpen U ∧ x ∈ U ∧ HolomorphicOn f U

lemma repNear (g : Rn n) : Near 0 (rep g) := g.property.choose_spec.1
lemma repEq (g : Rn n) : (rep g : Germ (𝓝 (0 : Cn n)) ℂ) = g.val :=
  g.property.choose_spec.2

lemma Near.eventually {x : Cn n} {f} (h : Near x f) :
    ∀ᶠ y in 𝓝 x, Near y f := by
  obtain ⟨U,o,h,H⟩ := h
  exact (o.eventually_mem h).mono fun y hy => ⟨U,o,hy,H⟩

def atG {x : Cn n} {f} (h : Near x f) : germRing x := ⟨_,f,h,rfl⟩

open Oka SpaceCharts
abbrev stalk (x : Cn n) := (translateGerm 0 x).comp (ev x)

lemma stalkRep (g : A n) :
    ∀ᶠ x in 𝓝 (0 : Cn n), (stalk x g).val = (rep (ev 0 g) : Germ (𝓝 x) ℂ) := by
  filter_upwards [spread g _ (repEq _).symm] with x hx
  change (g.val x).val.compTendsto (fun w => w-x+0)
    (by simpa using (show Continuous (fun w : Cn n => w-x+0) by fun_prop).tendsto x) = _
  rw [hx]
  change (fun w => rep (ev 0 g) (w-x+0+x) : Germ (𝓝 x) ℂ) = _
  simp

lemma sumRep {x : Cn n} (a b : I → germRing x) (f g : I → Cn n → ℂ)
    (ha : ∀ i, (a i).val = (f i : Germ (𝓝 x) ℂ))
    (hb : ∀ i, (b i).val = (g i : Germ (𝓝 x) ℂ)) :
    (∑ i, a i * b i : germRing x).val =
      ((fun y => ∑ i, f i y * g i y) : Germ (𝓝 x) ℂ) := by
  change (germRing x).subtype _ = Germ.coeRingHom (𝓝 x) _
  rw [show (fun y => ∑ i, f i y * g i y) = ∑ i, f i * g i by ext; simp]
  simp only [map_sum,map_mul,Subring.subtype_apply,ha,hb,Germ.coe_coeRingHom]

lemma okaMatrix {J : Type} [Fintype J] (M : J → I → Rn n) :
    ∃ (m : ℕ) (B : Fin m → I → Rn n),
      (∀ l j, ∑ i, M j i * B l i = 0) ∧
      ∀ᶠ x in 𝓝 (0 : Cn n), ∀ v : I → Cn n → ℂ, (∀ i, Near x (v i)) →
        (∀ᶠ y in 𝓝 x, ∀ j, ∑ i, rep (M j i) y * v i y = 0) →
        ∃ c : Fin m → Cn n → ℂ, (∀ l, Near x (c l)) ∧
          ∀ᶠ y in 𝓝 x, ∀ i, v i y = ∑ l, c l y * rep (B l i) y := by
  obtain ⟨m,B,hB⟩ := systems (rows n) (fun j i => lift (M j i)) Finset.univ
  refine ⟨m,fun l i => ev 0 (B l i),fun l j => ?_,?_⟩
  · simpa using hB.self_of_nhds.1 l j (Finset.mem_univ _)
  filter_upwards [hB,eventually_all.mpr fun j => eventually_all.mpr fun i =>
    stalkRep (lift (M j i)),eventually_all.mpr fun l => eventually_all.mpr fun i =>
    stalkRep (B l i)] with x H hM hC v hv he
  simp only [ev_lift] at hM
  let w := fun i => translateGerm x 0 (atG (hv i))
  have hw (j : J) (_ : j ∈ Finset.univ) : ∑ i, ev x (lift (M j i)) * w i = 0 := by
    apply Function.LeftInverse.injective (show Function.LeftInverse (translateGerm x 0)
      (translateGerm 0 x) from translate_cancel 0 x)
    rw [map_sum,map_zero]
    simp only [map_mul,w,translate_cancel]
    apply Subtype.ext
    rw [sumRep (fun i => translateGerm 0 x (ev x (lift (M j i)))) (fun i => atG (hv i))
      (fun i => rep (M j i)) v (hM j) (fun _ => rfl)]
    exact Germ.coe_eq.mpr (show _ =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) from he.mono fun y hy => hy j)
  obtain ⟨c,hc⟩ := H.2 w hw
  choose f hf ef using fun l => (translateGerm 0 x (c l)).property
  refine ⟨f,hf,eventually_all.mpr fun i => ?_⟩
  have e := congrArg (translateGerm 0 x) (hc i)
  simp only [w,translate_cancel,map_sum,map_mul] at e
  have k := congrArg Subtype.val e
  rw [sumRep (fun l => translateGerm 0 x (c l)) (fun l => translateGerm 0 x (ev x (B l i)))
    f (fun l => rep (ev 0 (B l i))) (fun l => (ef l).symm) (fun l => hC l i)] at k
  exact Germ.coe_eq.mp (show (v i : Germ (𝓝 x) ℂ) = _ from k)

lemma shrink {p : Cn n → Cn d} (hp : Continuous p) {Z : Set (Cn n)}
    {D : Set (Cn d)} {x : Cn d} (hx : D ∈ 𝓝 x)
    (hK : ∀ K ⊆ D, IsCompact K → IsCompact (Z ∩ p ⁻¹' K))
    {V : Set (Cn n)} (o : IsOpen V) (s : Z ∩ p ⁻¹' {x} ⊆ V) :
    ∀ᶠ y in 𝓝 x, Z ∩ p ⁻¹' {y} ⊆ V := by
  obtain ⟨K,k,t,c⟩ := local_compact_nhds hx
  have closed := ((hK K t c).inter_right o.isClosed_compl).image hp
  have h : x ∉ p '' ((Z ∩ p ⁻¹' K) ∩ Vᶜ) := by
    rintro ⟨z,⟨⟨hz,_⟩,hn⟩,e⟩
    exact hn (s ⟨hz,e⟩)
  filter_upwards [k,closed.isClosed.isOpen_compl.eventually_mem h] with y hy he z hz
  have e : p z = y := hz.2
  exact by_contra fun hn => he ⟨z,⟨⟨hz.1,show p z ∈ K from e.symm ▸ hy⟩,hn⟩,e⟩

lemma nonzeroNearby {g : Rn n} (hg : g ≠ 0) :
    ∀ᶠ x in 𝓝 (0 : Cn n), ¬ ∀ᶠ y in 𝓝 x, rep g y = 0 := by
  obtain ⟨U,o,h,H⟩ := repNear g
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds h)
  have z := Metric.mem_ball_self (x := (0 : Cn n)) hr
  filter_upwards [Metric.isOpen_ball.eventually_mem z] with x hx he
  obtain ⟨V,v,p,k⟩ := mem_nhds_iff.mp (inter_mem (Metric.isOpen_ball.mem_nhds hx) he)
  have E := identityOnDomain Metric.isOpen_ball
    ⟨⟨0,z⟩,(convex_ball (0 : Cn n) r).isPreconnected⟩
    ((holomorphicIff Metric.isOpen_ball).2 ((powerDifferentiable H).mono s))
    ((holomorphicIff Metric.isOpen_ball).2 (differentiableOn_const (0 : ℂ))) p ⟨x,k⟩
    (fun _ hy => (v hy).1) (fun _ hy => (v hy).2)
  apply hg
  apply Subtype.ext
  rw [← repEq g]
  exact Germ.coe_eq.mpr (show rep g =ᶠ[𝓝 0] (fun _ => 0) from
    (Metric.isOpen_ball.eventually_mem z).mono fun _ hy => E hy)

lemma baseDiff (b : ProjectionBase P d) : Differentiable ℂ (base b) := by
  exact differentiable_pi.mpr fun j =>
    (show Differentiable ℂ (fun z : Cn n => z (Fin.castLE b.le j)) by fun_prop).comp b.coords.toContinuousLinearEquiv.differentiable

lemma baseT (b : ProjectionBase P d) : Tendsto (base b) (𝓝 0) (𝓝 0) := by
  simpa [show base b 0 = 0 by ext; simp [Sheets.base]] using (baseDiff b).continuous.tendsto 0

lemma Near.pull {x : Cn n} {p : Cn n → Cn d} {f} (h : Near (p x) f)
    (hp : Differentiable ℂ p) : Near x (f ∘ p) := by
  obtain ⟨U,o,k,H⟩ := h
  exact ⟨_,o.preimage hp.continuous,k,(holomorphicIff (o.preimage hp.continuous)).2
    ((powerDifferentiable H).comp hp.differentiableOn (Set.mapsTo_preimage p U))⟩

lemma sumNear {x : Cn n} {f g : I → Cn n → ℂ} (h : ∀ i, Near x (f i))
    (k : ∀ i, Near x (g i)) : Near x (fun y => ∑ i, f i y * g i y) := by
  choose U o z H using h
  choose V p w K using k
  have op := isOpen_iInter_of_finite fun i => (o i).inter (p i)
  refine ⟨_,op,Set.mem_iInter.mpr fun i => ⟨z i,w i⟩,(holomorphicIff op).2 ?_⟩
  apply DifferentiableOn.fun_sum
  intro i _
  exact ((powerDifferentiable (H i)).mono fun _ hy => (Set.mem_iInter.mp hy i).1).mul
    ((powerDifferentiable (K i)).mono fun _ hy => (Set.mem_iInter.mp hy i).2)

/-- A kernel column gives a function vanishing on the germ. Only the finitely
many Oka generators will be spread to a common neighborhood. -/
lemma matrixVanish (a : ProjectionData b) {S : AnalyticSetGerm (0 : Cn n)}
    (hS : germVanishingIdeal S = P) {Z : Set (Cn n)} (hZ : RepresentsGerm S Z)
    (u : I → Rn n) (D : Rn d) (M : Fin a.q → I → Rn d) (hD : D ≠ 0)
    (e : ∀ i, projectionInclusion b D * Ideal.Quotient.mk P (u i) =
      ∑ j, projectionInclusion b (M j i) * a.theta ^ j.val)
    (v : I → Rn d) (h : ∀ j, ∑ i, M j i * v i = 0) :
    ∀ᶠ y in 𝓝 (0 : Cn n), y ∈ Z → ∑ i, rep (v i) (base b y) * rep (u i) y = 0 := by
  let := b.prime
  let F := Ideal.Quotient.mk P
  let w := ∑ i, b.pull (v i) * u i
  have hw : F w = 0 := by
    apply mul_left_cancel₀ (show projectionInclusion b D ≠ 0 from
      fun he => hD (b.injective (he.trans (map_zero (projectionInclusion b)).symm)))
    simp only [w,map_sum,map_mul,mul_zero,Finset.mul_sum]
    change ∑ i, projectionInclusion b D * (projectionInclusion b (v i) * F (u i)) = 0
    simp_rw [mul_left_comm (projectionInclusion b D),show ∀ i,
      projectionInclusion b D * F (u i) = _ from e,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have H := congrArg (projectionInclusion b) (h j)
    simp only [map_sum,map_mul,map_zero] at H
    simp_rw [← mul_assoc,mul_comm (projectionInclusion b (v _))]
    rw [← Finset.sum_mul,H,zero_mul]
  have hv : w ∈ germVanishingIdeal S := hS.symm ▸ Ideal.Quotient.eq_zero_iff_mem.mp hw
  change Germ.LiftRel (fun p c => p → c = 0) S.val w.val at hv
  unfold RepresentsGerm at hZ
  unfold w at hv
  rw [← hZ,sumRep _ _ (fun i => rep (v i) ∘ base b) (fun i => rep (u i))
    (fun i => b.pull_eq _ _ (repEq _).symm) (fun i => (repEq _).symm)] at hv
  exact hv

lemma spreadBasis (a : ProjectionData b) {S : AnalyticSetGerm (0 : Cn n)}
    (hS : germVanishingIdeal S = P) {Z : Set (Cn n)} (hZ : RepresentsGerm S Z)
    (t : Rn n) (ht : Ideal.Quotient.mk P t = a.theta)
    (u : I → Rn n) (D : Rn d) (M : Fin a.q → I → Rn d)
    (e : ∀ i, projectionInclusion b D * Ideal.Quotient.mk P (u i) =
      ∑ j, projectionInclusion b (M j i) * a.theta ^ j.val) :
    ∀ᶠ y in 𝓝 (0 : Cn n), y ∈ Z → ∀ i,
      rep D (base b y) * rep (u i) y =
        ∑ j, rep (M j i) (base b y) * rep t y ^ j.val := by
  suffices ∀ i, ∀ᶠ y in 𝓝 (0 : Cn n), y ∈ Z →
      rep D (base b y) * rep (u i) y =
        ∑ j, rep (M j i) (base b y) * rep t y ^ j.val from
    (eventually_all.mpr this).mono fun y hy h i => hy i h
  intro i
  let w := b.pull D * u i - ∑ j, b.pull (M j i) * t ^ j.val
  have hw : w ∈ germVanishingIdeal S := by
    rw [hS,← Ideal.Quotient.eq_zero_iff_mem]
    simp only [w,map_sub,map_sum,map_mul,map_pow,ht,sub_eq_zero]
    exact e i
  change Germ.LiftRel (fun p c => p → c = 0) S.val w.val at hw
  have et (j : Fin a.q) : (t ^ j.val : Rn n).val =
      ((fun y => rep t y ^ j.val) : Germ (𝓝 (0 : Cn n)) ℂ) := by
    rw [show (fun y => rep t y ^ j.val) = rep t ^ j.val by ext; simp]
    change (germRing (0 : Cn n)).subtype (t ^ j.val) = _
    rw [map_pow,Germ.coe_pow,repEq]; rfl
  unfold RepresentsGerm at hZ
  change Germ.LiftRel (fun p c => p → c = 0) S.val ((b.pull D).val * (u i).val -
    (∑ j, b.pull (M j i) * t ^ j.val : Rn n).val) at hw
  rw [← hZ,b.pull_eq _ _ (repEq D).symm,← repEq (u i),
    sumRep _ _ (fun j => rep (M j i) ∘ base b) _ (fun j => b.pull_eq _ _ (repEq _).symm) et] at hw
  exact hw.mono fun y hy hz => sub_eq_zero.mp (hy hz)


def Full (p : Cn n → Cn d) (Z : Set (Cn n)) (t : Cn n → ℂ) (q : ℕ) :=
  ∃ δ : Rn d, δ ≠ 0 ∧ ∀ V ∈ 𝓝 (0 : Cn n), ∀ᶠ y in 𝓝 (0 : Cn d), rep δ y ≠ 0 →
    ∃ w : Fin q → Cn n, Function.Injective (t ∘ w) ∧
      ∀ j, w j ∈ Z ∩ V ∧ p (w j) = y

lemma fullSheets (param : Expected.finiteLocalParametrization) (a : ProjectionData b)
    {S : AnalyticSetGerm (0 : Cn n)} (hS : IsZeroGermOf P S)
    {Z : Set (Cn n)} (hZ : RepresentsGerm S Z) :
    germVanishingIdeal S = P ∧ ∃ t : Rn n, Ideal.Quotient.mk P t = a.theta ∧
      Full (base b) Z (rep t) a.q ∧
      (∃ R : ℝ, 0 < R ∧ ∀ᶠ y in 𝓝 (0 : Cn d), ∀ i : Trans n d, ∀ w : ℂ,
        (family (a.W i.val) y).eval w = 0 → ‖w‖ < R) ∧
      ∀ᶠ x in 𝓝 (0 : Cn n), x ∈ Z → ∀ i : Trans n d,
        (family (a.W i.val) (base b x)).eval (b.coords x i.val) = 0 := by
  obtain ⟨X,hX,hP,c,t,ht,et,k,G,g,_,_,hg,ε,hε,H⟩ := param a
  obtain rfl := hS.unique hX
  have eq := Germ.coe_eq.mp (hg.trans hZ.symm)
  have te := Germ.coe_eq.mp ((repEq t).trans et)
  let R : Trans n d → ℝ := fun _ => ε / 2
  obtain ⟨η,hη,H⟩ := H R (fun _ => ⟨half_pos hε,half_lt_self hε⟩)
  let s : Polyradius d := ⟨fun _ => η / 2,fun _ => half_pos hη⟩
  obtain ⟨⟨_,_,_,roots,e,p,_,F,A⟩,_⟩ := H s (fun _ => half_lt_self hη)
  let D := polydisc 0 s
  have hd : D ∈ 𝓝 (0 : Cn d) := by
    exact (SpaceCharts.discOpen 0 s).mem_nhds (by intro i; simp; exact s.property i)
  have hu : tube b R ∈ 𝓝 (0 : Cn n) := by
    apply eventually_all.mpr
    intro i
    have T := (continuous_apply i.val).comp b.coords.toContinuousLinearEquiv.continuous
    exact (T.norm.continuousAt.eventually_lt_const (by simp [R,half_pos hε]))
  refine ⟨hP,t,ht,⟨projectionDelta a.Q,a.nonzero,?_⟩,⟨ε / 2 / 2,half_pos (half_pos hε),Eventually.mono hd fun y hy => (roots y hy).2.2.2⟩,?_⟩
  · intro V hV
    obtain ⟨U,u,o,z⟩ := mem_nhds_iff.mp (inter_mem hV (inter_mem eq te))
    have sh := shrink (baseDiff b).continuous hd p o (by dsimp only at F; rw [F]; exact Set.singleton_subset_iff.mpr z)
    filter_upwards [sh,hd] with y hy hyD hδ
    obtain ⟨bij,W,yW,_,f,_,hf⟩ := A y hyD hδ
    obtain ⟨inj,ran⟩ := hf y yW
    have mem (j) : f j y ∈ (base b ⁻¹' D ∩ tube b R ∩ locus g) ∩ base b ⁻¹' {y} := ran.subset ⟨j,rfl⟩
    refine ⟨fun j => f j y,?_,fun j => ⟨⟨Eq.mp (u (hy (mem j))).2.1 (mem j).1.2,
      (u (hy (mem j))).1⟩,(mem j).2⟩⟩
    intro i j hij
    apply inj
    apply bij.2.1 (mem i) (mem j)
    exact ((u (hy (mem i))).2.2).symm.trans (hij.trans (u (hy (mem j))).2.2)
  · filter_upwards [eq,(baseT b).eventually hd,hu] with x he hx hR hz i
    exact ((e x ⟨⟨hx,hR⟩,he.symm ▸ hz⟩).2 i).1

lemma denseEq {δ : Rn d} {x : Cn d} {f : Cn d → ℂ}
    (hd : ¬ ∀ᶠ y in 𝓝 x, rep δ y = 0) (hδ : Near x (rep δ))
    (hf : Near x f) (he : ∀ᶠ y in 𝓝 x, rep δ y ≠ 0 → f y = 0) :
    ∀ᶠ y in 𝓝 x, f y = 0 := by
  have H : translateGerm x 0 (atG hδ) * translateGerm x 0 (atG hf) = 0 := by
    rw [← map_mul]
    suffices atG hδ * atG hf = 0 by rw [this,map_zero]
    apply Subtype.ext
    exact Germ.coe_eq.mpr (show (fun y => rep δ y * f y) =ᶠ[𝓝 x] (fun _ => 0) from
      he.mono fun y hy => mul_eq_zero.mpr (or_iff_not_imp_left.mpr hy))
  have cancel {u : germRing x} (h : translateGerm x 0 u = 0) : u = 0 := by
    rw [← translate_cancel x 0 u,h,map_zero]
  rcases mul_eq_zero.mp H with h|h
  · exact (hd (Germ.coe_eq.mp (show (rep δ : Germ (𝓝 x) ℂ) =
      ((fun _ : Cn d => (0 : ℂ)) : Germ (𝓝 x) ℂ) from congrArg Subtype.val (cancel h)))).elim
  exact Germ.coe_eq.mp (show (f : Germ (𝓝 x) ℂ) =
    ((fun _ : Cn d => (0 : ℂ)) : Germ (𝓝 x) ℂ) from congrArg Subtype.val (cancel h))

def Kernel (p : Cn n → Cn d) (Z : Set (Cn n)) (u : I → Cn n → ℂ) :=
  ∃ (m : ℕ) (B : Fin m → I → Cn d → ℂ), (∀ l i, Near 0 (B l i)) ∧
    (∀ᶠ y in 𝓝 (0 : Cn n), y ∈ Z → ∀ l, ∑ i, B l i (p y) * u i y = 0) ∧
    ∀ V ∈ 𝓝 (0 : Cn n), ∀ᶠ x in 𝓝 (0 : Cn d), ∀ v : I → Cn d → ℂ,
      (∀ i, Near x (v i)) →
      (∀ᶠ y in 𝓝 x, ∀ z ∈ Z ∩ V, p z = y → ∑ i, v i y * u i z = 0) →
      ∃ c : Fin m → Cn d → ℂ, (∀ l, Near x (c l)) ∧
        ∀ᶠ y in 𝓝 x, ∀ i, v i y = ∑ l, c l y * B l i y

/-- The converse uses interpolation at the ordinary sheets and the identity
theorem on the base. The neighborhood for testing a fiber can be prescribed. -/
lemma kernelGen (a : ProjectionData b) {S : AnalyticSetGerm (0 : Cn n)}
    (hS : germVanishingIdeal S = P) {Z : Set (Cn n)} (hZ : RepresentsGerm S Z)
    (t : Rn n) (ht : Ideal.Quotient.mk P t = a.theta) (full : Full (base b) Z (rep t) a.q)
    (u : I → Cn n → ℂ) (hu : ∀ i, Near 0 (u i)) : Kernel (base b) Z u := by
  let g := fun i => atG (hu i)
  have eq : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ i, rep (g i) z = u i z :=
    eventually_all.mpr fun i => Germ.coe_eq.mp (show (rep (g i) : Germ (𝓝 (0 : Cn n)) ℂ) =
      (u i : Germ _ ℂ) from repEq (g i))
  obtain ⟨D,M,hD,e⟩ := clearBasis a (fun i => Ideal.Quotient.mk P (g i))
  obtain ⟨m,B,hB,H⟩ := okaMatrix M
  refine ⟨m,fun l i => rep (B l i),fun _ _ => repNear _,?_,?_⟩
  · filter_upwards [eq,eventually_all.mpr fun l =>
      matrixVanish a hS hZ g D M hD e (B l) (hB l)] with y hy k hz l
    simpa only [hy] using k l hz
  intro V hV
  obtain ⟨δ,hδ,F⟩ := full
  have T := F _ (inter_mem hV (inter_mem eq (spreadBasis a hS hZ t ht g D M e)))
  filter_upwards [H,nonzeroNearby hδ,(repNear δ).eventually,eventually_eventually_nhds.mpr T,
    eventually_all.mpr fun j => eventually_all.mpr fun i =>
      (repNear (M j i)).eventually] with x hx hd hnx hT hM v hv he
  apply hx v hv
  apply eventually_all.mpr
  intro j
  apply denseEq hd hnx (sumNear (hM j) hv)
  filter_upwards [he,hT] with y hy hY hne
  obtain ⟨w,inj,hw⟩ := hY hne
  apply interpolate a.positive (rep t ∘ w) (fun k => ∑ i, rep (M k i) y * v i y) inj _ j
  intro l
  obtain ⟨⟨hz,hl,eu,em⟩,ep⟩ := hw l
  change ∀ i, rep (g i) (w l) = u i (w l) at eu
  have E := em hz
  simp only [ep,eu] at E
  have K := congrArg (rep D y * ·) (hy _ ⟨hz,hl⟩ ep)
  simp only [Finset.mul_sum,mul_zero] at K
  simp_rw [mul_left_comm (rep D y),E,Finset.mul_sum] at K
  rw [Finset.sum_comm] at K
  rw [← K]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp_apply]; ring

open private Oka.family Oka.Rep from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.OkaReduction

open Polynomial in
lemma polyFamily {p : (Rn d)[X]} (hp : p.Monic) :
    ∃ U : Opens (Cn d), 0 ∈ U ∧
      (∀ x ∈ U, (Sheets.family p x).Monic ∧ (Sheets.family p x).natDegree = p.natDegree) ∧
      ∀ j, HolomorphicOn (fun x => (Sheets.family p x).coeff j) U := by
  obtain ⟨V,f,o,z,H,m,h⟩ := Oka.family hp
  have eq : ∀ᶠ x in 𝓝 (0 : Cn d), Sheets.family p x = f x := by
    have E : ∀ᶠ x in 𝓝 (0 : Cn d), ∀ j ∈ Finset.range (p.natDegree+1),
        rep (p.coeff j) x = (f x).coeff j :=
      (eventually_all_finset _).mpr fun j _ => Germ.coe_eq.mp ((repEq _).trans (H j))
    filter_upwards [o.eventually_mem z,E] with x hx he
    ext j
    simp only [Sheets.family,finsetSum_coeff,coeff_C_mul_X_pow]
    by_cases hj : j < p.natDegree+1
    · simp [hj,he j (Finset.mem_range.mpr hj)]
    · have k : (f x).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by rw [(m x hx).2]; omega)
      simp [hj,k]
  obtain ⟨U,s,u,k⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds z) eq)
  refine ⟨⟨U,u⟩,k,fun x hx => ?_,fun j => (holomorphicIff u).2 ?_⟩
  · have e : Sheets.family p x = f x := (s hx).2
    rw [e]; exact m _ (s hx).1
  · apply ((powerDifferentiable (h j)).mono (show U ⊆ V from fun _ hy => (s hy).1)).congr
    intro x hx
    exact congrArg (fun q : ℂ[X] => q.coeff j) (s hx).2

namespace Model
open FiniteSheaf
variable (B : Box d r)

def mon (a : Powers B) (z : Cn (d+r)) : ℂ := ∏ i, (trans z i) ^ (a i).val

lemma monNear (a : Powers B) : Near 0 (mon B a) := by
  refine ⟨Set.univ,isOpen_univ,Set.mem_univ _,(holomorphicIff isOpen_univ).2 ?_⟩
  unfold mon FiniteSheaf.trans
  generalize (Finset.univ : Finset (Fin r)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    simp only [Finset.prod_insert h]
    exact DifferentiableOn.mul (by fun_prop) ih

lemma normalSection (geo : geometry B) (U : Opens (Cn d)) (pres : presentation B U)
    (f : Cn (d+r) → ℂ) (hf : ∀ z : FiniteSheaf.locus B U, Near z.val f)
    (sec : Section B U (fun z => Ideal.Quotient.mk _ (atG (hf z)))) :
    ∃ v : Powers B → Cn d → ℂ, (∀ a, HolomorphicOn (v a) U) ∧
      ∀ z : FiniteSheaf.locus B U, ∃ c : Fin r → Cn (d+r) → ℂ, (∀ i, Near z.val (c i)) ∧
        ∀ᶠ y in 𝓝 z.val, f y = (∑ i, c i y * eqn B i y) +
          ∑ a, v a (FiniteSheaf.base y) * mon B a y := by
  obtain ⟨_,E,_,C,X,_,_,H⟩ := pres
  obtain ⟨w,hw,_⟩ := H _ sec
  choose v hv ev using fun a => (w a).property
  refine ⟨v,fun a => (holomorphicIff U.isOpen).2 (hv a),fun z => ?_⟩
  choose g hg eg using fun a => C (w a) (v a) (ev a) z
  choose t ht et using fun i => X i z
  let T := fun a : Powers B => ∏ i, t i ^ (a i).val
  have hT (a) : (T a).val = (mon B a : Germ (𝓝 z.val) ℂ) := by
    have m : mon B a = ∏ i, (fun y : Cn (d+r) => trans y i) ^ (a i).val := by
      ext; simp [mon]
    rw [m]
    change (germRing z.val).subtype _ = Germ.coeRingHom (𝓝 z.val) _
    simp only [map_prod,map_pow,Subring.subtype_apply,ht,Germ.coe_coeRingHom]
  let G := ∑ a, g a * T a
  have hG : atG (hf z) - G ∈ idealAt B z.val := by
    apply Ideal.Quotient.eq.mp
    have e := congrFun hw z
    simp only [normal,map_sum,map_mul,map_prod,map_pow,Finset.sum_apply,Pi.mul_apply,
      Finset.prod_apply,Pi.pow_apply,eg,et] at e
    simpa only [G,T,map_sum,map_mul,map_prod,map_pow] using e.symm
  let R := fun i => ambientGerm (eqn B i) geo.1 (geo.2.2.1 i) z.val z.property.1
  have hR : idealAt B z.val ≤ Ideal.span (Set.range R) := by
    apply Ideal.span_le.mpr
    rintro l ⟨i,hi⟩
    exact Ideal.subset_span ⟨i,Subtype.ext hi.symm⟩
  obtain ⟨l,hl⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hR hG)
  choose c hc ec using fun i => (l i).property
  have e := congrArg Subtype.val (sub_eq_iff_eq_add.mp hl.symm)
  change (f : Germ (𝓝 z.val) ℂ) = (∑ i, l i * R i : germRing z.val).val + G.val at e
  unfold G at e
  rw [sumRep l R c (eqn B) (fun i => (ec i).symm) (fun i => rfl),
    sumRep g T (fun a => v a ∘ (@FiniteSheaf.base d r)) (mon B) hg hT] at e
  exact ⟨c,hc,Germ.coe_eq.mp e⟩

/-- Extend a germ by zero on the other parts of a finite fiber and shrink
the base by properness. Outside the model a coordinate equation is a unit. -/
lemma extend (geo : geometry B) (pres : ∀ U ≤ B.D, presentation B U)
    {z : Cn (d+r)} (hz : z ∈ ambient B) {Z : Set (Cn (d+r))} {f : Cn (d+r) → ℂ}
    (hf : Near z f) (van : ∀ᶠ y in 𝓝 z, y ∈ Z → f y = 0)
    (he : ∀ y ∈ Z, ∀ i, eqn B i y = 0) :
    ∃ v : Powers B → Cn d → ℂ, (∀ a, Near (FiniteSheaf.base z) (v a)) ∧
      (∀ᶠ x in 𝓝 (FiniteSheaf.base z), ∀ y ∈ Z ∩ ambient B, FiniteSheaf.base y = x →
        ∑ a, v a x * mon B a y = 0) ∧
      ∃ c : Fin r → Cn (d+r) → ℂ, (∀ i, Near z (c i)) ∧
        ∀ᶠ y in 𝓝 z, f y = (∑ i, c i y * eqn B i y) +
          ∑ a, v a (FiniteSheaf.base y) * mon B a y := by
  let p := @FiniteSheaf.base d r
  let x := p z
  by_cases h : ∀ i, eqn B i z = 0
  · obtain ⟨V,o,k,H⟩ := hf
    have finite := geo.2.2.2.2 x hz.1
    have nh : (FiniteSheaf.locus B {x} \ {z})ᶜ ∈ 𝓝 z :=
      (finite.sdiff.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl))
    obtain ⟨K,kK,cl,sub⟩ := exists_mem_nhds_isClosed_subset
      (inter_mem nh (inter_mem (o.mem_nhds k) van))
    let W := interior K ∪ Kᶜ
    have op : IsOpen W := isOpen_interior.union cl.isOpen_compl
    have kz := mem_interior_iff_mem_nhds.mpr kK
    have cover : FiniteSheaf.locus B {x} ⊆ W := by
      intro y hy
      by_cases e : y = z
      · exact Or.inl (e.symm ▸ kz)
      · exact Or.inr fun hk => (sub hk).1 ⟨hy,e⟩
    let L := {y | y ∈ ambient B ∧ ∀ i, eqn B i y = 0}
    have el (S : Set (Cn d)) : L ∩ p ⁻¹' S = FiniteSheaf.locus B S := by
      ext y; exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
    have cp : Continuous p := continuous_pi fun i => continuous_apply _
    have hx : (B.D : Set _) ∈ 𝓝 x := B.D.isOpen.mem_nhds hz.1
    have sh := shrink (Z := L) cp hx (fun S s a => by rw [el]; exact geo.2.2.2.1 S s a)
      op (by rw [el]; exact cover)
    obtain ⟨U,s,u,kU⟩ := mem_nhds_iff.mp (inter_mem hx sh)
    let A : Opens (Cn d) := ⟨U,u⟩
    let F := fun y => if y ∈ K then f y else 0
    have nF (y : FiniteSheaf.locus B A) : Near y.val F := by
      have sy := (s y.property.2.1).2
      change L ∩ p ⁻¹' {p y.val} ⊆ W at sy
      rcases sy ⟨⟨y.property.1,y.property.2.2⟩,rfl⟩ with hy|hy
      · refine ⟨_,isOpen_interior,hy,(holomorphicIff isOpen_interior).2 ?_⟩
        apply ((powerDifferentiable H).mono (show interior K ⊆ V from
          fun _ hm => (sub (interior_subset hm)).2.1)).congr
        exact fun _ hm => ite_eq_left (interior_subset hm)
      · exact ⟨_,cl.isOpen_compl,hy,(holomorphicIff cl.isOpen_compl).2
          ((differentiableOn_const (0 : ℂ)).congr fun _ hm => ite_eq_right hm)⟩
    obtain ⟨v,hv,E⟩ := normalSection B geo A (pres A (fun _ hy => (s hy).1)) F nF (by
      intro y
      obtain ⟨T,t,l,J⟩ := nF y
      exact ⟨⟨T,t⟩,F,J,l,fun _ _ => rfl⟩)
    refine ⟨v,fun a => ⟨U,u,kU,hv a⟩,?_,?_⟩
    · filter_upwards [u.eventually_mem kU] with w hw y hy ey
      obtain ⟨c,_,ec⟩ := E ⟨y,hy.2,show FiniteSheaf.base y ∈ U from ey.symm ▸ hw,he y hy.1⟩
      have e := ec.self_of_nhds
      have f0 : F y = 0 := by
        unfold F
        split
        · rename_i m; exact (sub m).2.2 hy.1
        · rfl
      change F y = (∑ i, c i y * eqn B i y) + ∑ a, v a (p y) * mon B a y at e
      change p y = w at ey
      simpa only [he y hy.1,mul_zero,Finset.sum_const_zero,zero_add,ey,f0] using e.symm
    · obtain ⟨c,hc,ec⟩ := E ⟨z,hz,kU,h⟩
      refine ⟨c,hc,?_⟩
      filter_upwards [kK,ec] with y hy ey
      simpa only [F,ite_eq_left hy] using ey
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hd := powerDifferentiable (geo.2.2.1 i)
  have hn := (hd.continuousOn.continuousAt (geo.1.mem_nhds hz)).eventually_ne hi
  obtain ⟨V,o,k,H⟩ := hf
  obtain ⟨U,s,u,l⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds k) (inter_mem (geo.1.mem_nhds hz) hn))
  have nc : Near z (fun y => f y / eqn B i y) :=
    ⟨U,u,l,(holomorphicIff u).2 (by
      simp only [div_eq_mul_inv]
      exact ((powerDifferentiable H).mono fun _ hy => (s hy).1).mul
        ((hd.mono fun _ hy => (s hy).2.1).inv fun _ hy => (s hy).2.2))⟩
  have nz {k} (x : Cn k) : Near x (fun _ => 0) :=
    ⟨_,isOpen_univ,Set.mem_univ _,(holomorphicIff isOpen_univ).2 (differentiableOn_const _)⟩
  refine ⟨fun _ _ => 0,fun _ => nz _,by simp,fun j => if i = j then
    (fun y => f y / eqn B i y) else fun _ => 0,fun j => ?_,?_⟩
  · by_cases e : i = j
    · simpa [e] using nc
    · simpa [e] using nz z
  filter_upwards [hn] with y hy
  simp [ite_apply,ite_mul,div_mul_cancel₀ _ hy]

end Model

def FG (Z : Set (Cn n)) : Prop :=
  ∃ (U : Set (Cn n)) (o : IsOpen U) (_h : (0 : Cn n) ∈ U)
    (m : ℕ) (f : Fin m → Cn n → ℂ) (hf : ∀ i, HolomorphicOn (f i) U),
    ∀ x : Cn n, ∀ hx : x ∈ U, ∀ g : germRing x,
      Germ.LiftRel (fun p c => p → c = 0)
        ((fun y => y ∈ Z) : Germ (𝓝 x) Prop) g.val ↔
      g ∈ Ideal.span (Set.range fun i => ambientGerm (f i) o (hf i) x hx)

lemma criterion {Z : Set (Cn n)} (f : I → Cn n → ℂ) (hf : ∀ i, Near 0 (f i))
    (h : ∀ᶠ y in 𝓝 (0 : Cn n), y ∈ Z → ∀ i, f i y = 0)
    (H : ∀ᶠ x in 𝓝 (0 : Cn n), ∀ g : Cn n → ℂ, Near x g →
      (∀ᶠ y in 𝓝 x, y ∈ Z → g y = 0) → ∃ c : I → Cn n → ℂ,
        (∀ i, Near x (c i)) ∧ ∀ᶠ y in 𝓝 x, g y = ∑ i, c i y * f i y) : FG Z := by
  choose V o z F using hf
  obtain ⟨U,s,u,k⟩ := mem_nhds_iff.mp (H.and ((eventually_eventually_nhds.mpr h).and
    (eventually_all.mpr fun i => (o i).eventually_mem (z i))))
  let e := (Fintype.equivFin I).symm
  have A (i) : HolomorphicOn (f i) U :=
    (holomorphicIff u).2 ((powerDifferentiable (F i)).mono fun _ hy => (s hy).2.2 i)
  refine ⟨U,u,k,_,fun j => f (e j),fun j => A _,?_⟩
  rintro x hx ⟨_,g,hg,rfl⟩
  let a := fun i => ambientGerm (f i) u (A i) x hx
  change (∀ᶠ y in 𝓝 x, y ∈ Z → g y = 0) ↔ atG (x := x) (f := g) hg ∈
    Ideal.span (Set.range (a ∘ e))
  rw [e.surjective.range_comp,Ideal.mem_span_range_iff_exists_fun]
  constructor
  · intro hv
    obtain ⟨c,hc,eq⟩ := (s hx).1 g hg hv
    refine ⟨fun i => atG (hc i),Subtype.ext ?_⟩
    rw [sumRep _ a c f (fun _ => rfl) (fun _ => rfl)]
    exact Germ.coe_eq.mpr (show g =ᶠ[𝓝 x] _ from eq).symm
  rintro ⟨c,hc⟩
  choose v _ ev using fun i => (c i).property
  have E := congrArg Subtype.val hc
  rw [sumRep c a v f (fun i => (ev i).symm) (fun _ => rfl)] at E
  have eq : (fun y => ∑ i, v i y * f i y) =ᶠ[𝓝 x] g := Germ.coe_eq.mp E
  filter_upwards [eq,(s hx).2.1] with y ey hy hz
  rw [← ey]
  simp [hy hz]

namespace Model
open FiniteSheaf
lemma combine (B : Box d r) (geo : geometry B) (pres : ∀ U ≤ B.D, presentation B U)
    (L : Cn n ≃L[ℂ] Cn (d+r)) (Z : Set (Cn n)) (h0 : (0 : Cn (d+r)) ∈ ambient B)
    (H : ∀ᶠ y in 𝓝 (0 : Cn n), y ∈ Z → ∀ i, eqn B i (L y) = 0)
    (K : Kernel ((@FiniteSheaf.base d r) ∘ L) Z (fun a => mon B a ∘ L)) : FG Z := by
  let p := (@FiniteSheaf.base d r) ∘ L
  have dp : Differentiable ℂ p := differentiable_pi.mpr fun i =>
    (show Differentiable ℂ (fun x : Cn (d+r) => x (Fin.castAdd r i)) by fun_prop).comp L.differentiable
  have p0 : p 0 = 0 := by ext; simp [p,FiniteSheaf.base]
  have tp : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [p0] using dp.continuous.tendsto 0
  have ha : ∀ᶠ y in 𝓝 (0 : Cn n), L y ∈ ambient B :=
    (L.continuous.tendsto 0).eventually (geo.1.eventually_mem (by rwa [map_zero]))
  obtain ⟨V,s,o,z⟩ := mem_nhds_iff.mp (ha.and H)
  obtain ⟨m,A,hA,hv,hk⟩ := K
  let R := fun i => eqn B i ∘ L
  let F := fun l y => ∑ a, A l a (p y) * mon B a (L y)
  have nz (a) : Near 0 (mon B a ∘ L) :=
    Near.pull (by rw [map_zero]; exact monNear B a) L.differentiable
  apply criterion (Z := Z) (Sum.elim R F)
  · rintro (i|l)
    · exact Near.pull (p := L) (f := eqn B i) (x := 0) (show Near (L 0) (eqn B i) from
        ⟨_,geo.1,by rwa [map_zero],geo.2.2.1 i⟩) L.differentiable
    · exact sumNear (f := fun a => A l a ∘ p) (g := fun a => mon B a ∘ L)
        (fun a => Near.pull (by rw [p0]; exact hA l a) dp) nz
  · filter_upwards [H,hv] with y hy ey hyZ
    rintro (i|l)
    · exact hy hyZ i
    · exact ey hyZ l
  filter_upwards [ha,tp.eventually (hk V (o.mem_nhds z))] with x hx he g hg van
  let Y := L '' (Z ∩ V)
  have ng : Near (L x) (g ∘ L.symm) := Near.pull (by rwa [L.symm_apply_apply]) L.symm.differentiable
  have vg : ∀ᶠ y in 𝓝 (L x), y ∈ Y → (g ∘ L.symm) y = 0 := by
    have T := L.symm.continuous.tendsto (L x)
    rw [L.symm_apply_apply] at T
    filter_upwards [T.eventually van] with y hy hyY
    obtain ⟨u,hu,rfl⟩ := hyY
    exact hy (by rw [L.symm_apply_apply]; exact hu.1)
  obtain ⟨v,nv,ev,c,nc,ec⟩ := extend B geo pres hx ng vg (by
    rintro _ ⟨y,hy,rfl⟩; exact (s hy.2).2 hy.1)
  obtain ⟨w,nw,ew⟩ := he v nv (ev.mono fun y hy u hu eu =>
    hy (L u) ⟨⟨u,hu,rfl⟩,(s hu.2).1⟩ eu)
  refine ⟨Sum.elim (fun i => c i ∘ L) (fun l => w l ∘ p),?_,?_⟩
  · rintro (i|l)
    · exact (nc i).pull L.differentiable
    · exact Near.pull (p := p) (f := w l) (x := x) (nw l) dp
  filter_upwards [(L.continuous.tendsto x).eventually ec,(dp.continuous.tendsto x).eventually ew]
    with y ey wy
  change g (L.symm (L y)) = _ + ∑ a, v a (p y) * mon B a (L y) at ey
  rw [L.symm_apply_apply] at ey
  rw [ey,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply,R,F,wy,Finset.sum_mul,
    Finset.mul_sum,mul_assoc]
  congr 1
  exact Finset.sum_comm
end Model

/-- On the ordinary fibers the power basis tests every bounded monomial.
At the center primality cancels the common denominator. -/
theorem irreducibleIdeal_conditional
    (param : Expected.finiteLocalParametrization)
    (geom : Expected.finiteGeometry)
    (pres : Expected.finitePresentation) : Expected.irreducibleIdeal := by
  intro n d P b a S hS Z hZ
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le b.le
  obtain ⟨hP,t,ht,full,⟨R,hR,roots⟩,eq⟩ := fullSheets param a hS hZ
  let j := fun i : Fin r => Fin.natAdd d i
  let k := fun i : Fin r => (⟨j i,by simp [j]⟩ : Trans (d+r) d)
  choose U z m H using fun i : Fin r => polyFamily (a.minimalW (j i)).1
  have T := eventually_all.mpr fun i => (U i).isOpen.eventually_mem (z i)
  obtain ⟨D,s,o,l⟩ := mem_nhds_iff.mp (T.and roots)
  let B : FiniteSheaf.Box d r := {
    D := ⟨D,o⟩
    radius := ⟨fun _ => R,fun _ => hR⟩
    W := fun i => Sheets.family (a.W (j i))
    deg := fun i => (a.W (j i)).natDegree
    monic := fun i x hx => (m i x ((s hx).1 i)).1
    degree := fun i x hx => (m i x ((s hx).1 i)).2
    holo := fun i e => (holomorphicIff o).2
      ((powerDifferentiable (H i e)).mono fun _ hx => (s hx).1 i)
    inside := fun i x hx w hw => (s hx).2 (k i) w hw }
  let L := b.coords.toContinuousLinearEquiv
  have h0 : (0 : Cn (d+r)) ∈ FiniteSheaf.ambient B :=
    ⟨l,fun i => by change ‖(0 : ℂ) - 0‖ < R; simpa using hR⟩
  change FG Z
  apply Model.combine B (geom B) (pres B) L Z h0
  · filter_upwards [eq] with y hy hz i
    exact hy hz (k i)
  exact kernelGen a hP hZ t ht full (fun i => Model.mon B i ∘ L)
    (fun i => Near.pull (by rw [map_zero]; exact Model.monNear B i) L.differentiable)

end FourVolumes.AN05.IrreducibleIdeal

theorem _root_.«FourVolumes».«AN05».«IrreducibleIdeal».«irreducibleIdeal» : _root_.«FourVolumes».«AN05».«Expected».«irreducibleIdeal» :=
  @_root_.«FourVolumes».«AN05».«IrreducibleIdeal».«irreducibleIdeal_conditional» (@_root_.«FourVolumes».«AN05».«Sheets».«finiteLocalParametrization») (@_root_.«FourVolumes».«AN05».«FiniteSheaf».«finiteGeometry») (@_root_.«FourVolumes».«AN05».«FiniteSheaf».«finitePresentation»)
