import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.StripUpper
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.StripLower
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C06_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C06_05
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Specs.AN06.Fourier Specs.FourierAN06.Scales Filter Topology Bornology
open Specs.JointAnalysis.AN11.Arrays Specs.JointAnalysis.AN11.C06_03
open scoped ENNReal
namespace JointAnalysis.AN11.C06_05
open StripUpper
variable {d : ℕ} {s p q : ℝ} {f : Bool}

set_option maxHeartbeats 800000

private lemma endpointOf {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (N : V → ℝ≥0∞) (L : W →ₗ[ℂ] V)
    (hi : Function.Injective L) (ho : ∀ v, N v < ∞ → ∃ w, L w = v)
    (h : IsDyadicBanach (N ∘ L)) : Nonempty (Endpoint N) := by
  obtain ⟨S,hS,core,hc⟩ := h
  let : Norm S := ⟨fun x => (N (L x.val)).toReal⟩
  let : NormedAddCommGroup S := NormedAddCommGroup.ofCore core
  let : NormedSpace ℂ S := NormedSpace.ofCore core
  have mem (w : W) : w ∈ S ↔ N (L w) < ∞ := Set.ext_iff.mp hS w
  refine ⟨⟨S, L.comp S.subtype, hi.comp Subtype.val_injective, ?_, ?_⟩⟩
  · intro x
    rw [← ofReal_norm]
    exact ENNReal.ofReal_toReal ((mem _).mp x.property).ne
  · intro v hv
    obtain ⟨w,rfl⟩ := ho v hv
    exact ⟨⟨w,(mem _).mpr hv⟩,rfl⟩

private lemma scaleExists (r : InhomogeneousResolution d) (f : Bool) (s : ℝ)
    (hp : 1 < p) (hq : 1 < q) : Nonempty (Endpoint (scale r f s p q)) := by
  apply endpointOf _ (LinearMap.id : DistSpace d →ₗ[ℂ] _) Function.injective_id
    (fun v _ => ⟨v,rfl⟩)
  have a := (ENNReal.one_lt_ofReal.mpr hp).le
  have b := (ENNReal.one_lt_ofReal.mpr hq).le
  cases f
  · exact (C06_01.inhomogeneousBesovBanach r s _ _ a b).1
  · exact (C06_01.inhomogeneousTriebelLizorkinBanach r s _ _ a ENNReal.ofReal_lt_top b).1

abbrev P (p : ℝ) := ENNReal.ofReal p
abbrev A (d : ℕ) (p : ℝ) := ComponentsValue d (P p)
def M (f : Bool) (s p q : ℝ) (u : Ambient d) := size f s (P p) (P q) (reps u)

section Array
open StripLower (Local pairing test test_meas norming pair_le pairing_add pairing_smul)
variable [Fact (1 ≤ P p)]

def forget : A d p →ₗ[ℂ] Ambient d where
  toFun := ambientOf
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fact (1 ≤ P p)] in
lemma forget_inj : Function.Injective (forget (d := d) (p := p)) :=
  fun _ _ h => funext fun j => Subtype.ext (congrFun h j)

lemma loc (x : A d p) : Local (ambientOf x) :=
  fun l => (Lp.memLp (x l)).locallyIntegrable (Fact.out : 1 ≤ P p)

lemma pair_cont {k m : ℕ} {i : Euclidean d → Fin m} {g : StripArrays.Table (k+1) m}
    (hg : StripLower.SimpleTest i g) :
    Continuous (fun x : A d p => pairing (ambientOf x) i g) := by
  have := ENNReal.HolderConjugate.inv_one_sub_inv' (Fact.out : 1 ≤ P p)
  let t := (1 - (P p)⁻¹)⁻¹
  have : Fact (1 ≤ t) := by simp [fact_iff,t]
  obtain ⟨K,hK,hz⟩ := StripLower.bounded_support hg
  unfold pairing
  apply continuous_finsetSum
  intro l _
  have hm : MemLp (test i g l) t volume := by
    have h := test_meas (g := g) hg.1 l
    change eLpNorm (test i g l) t volume < ∞
    rw [← eLpNorm_enorm _ h.aestronglyMeasurable]
    refine StripLower.finite_norm hK.measurableSet hK.measure_lt_top h.enorm
      (fun x hx => by simp [hz l x hx]) ?_ (fun _ => enorm_lt_top) _
    exact (Set.finite_range (fun b => ‖g (StripArrays.level k l) b‖ₑ)).subset
      (by rintro _ ⟨x,rfl⟩; exact ⟨i x,rfl⟩)
  let B := ContinuousLinearMap.mul ℂ ℂ
  let L := B.lpPairing (volume : Measure (Euclidean d)) (P p) t
  have H := (L.flip (hm.toLp _)).continuous.comp (continuous_apply l (A := fun _ : ℕ =>
    Lp ℂ (P p) (volume : Measure (Euclidean d))))
  apply H.congr
  intro x
  change L (x l) (hm.toLp _) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with y hy
  rw [hy]
  rfl

lemma closedBound (f : Bool) (s : ℝ) (hp : 1 < p) (hq : 1 < q) (C : ℝ≥0∞) :
    IsClosed {x : A d p | M f s p q (ambientOf x) ≤ C} := by
  apply isClosed_of_closure_subset
  intro x hx
  apply (norming f s p q hp hq _ (loc x) C).mpr
  intro k m i g hg
  exact closure_minimal (fun y hy => (norming f s p q hp hq _ (loc y) C).mp hy i g hg)
    (isClosed_le (pair_cont hg).enorm continuous_const) hx


/-- Coordinate limits exist in Lp. Closedness of mixed norm balls under coordinate
convergence follows from the finite norming tests and upgrades these limits to norm limits. -/
lemma arrayBanach (f : Bool) (s : ℝ) (hp : 1 < p) (hq : 1 < q) :
    IsDyadicBanach ((M f s p q) ∘ (forget (d := d) (p := p))) := by
  let N := fun x : A d p => M f s p q (forget x)
  have add (x y : A d p) : N (x+y) ≤ N x + N y := by
    apply (norming f s p q hp hq _ (loc (x+y)) _).mpr
    intro k m i g hg
    change ‖pairing (forget (x+y)) i g‖ₑ ≤ _
    rw [map_add,pairing_add (u := forget x) (v := forget y) (loc x) (loc y) hg,add_mul]
    exact (enorm_add_le _ _).trans (add_le_add (pair_le f s hp hq _ hg.1)
      (pair_le f s hp hq _ hg.1))
  have sm (c : ℂ) (x : A d p) : N (c • x) ≤ ‖c‖ₑ * N x := by
    apply (norming f s p q hp hq _ (loc (c • x)) _).mpr
    intro k m i g hg
    change ‖pairing (forget (c • x)) i g‖ₑ ≤ _
    rw [map_smul,pairing_smul,smul_eq_mul,enorm_mul,mul_assoc]
    exact mul_le_mul_right (pair_le f s hp hq _ hg.1) _
  have z : N 0 = 0 := by simpa using sm 0 0
  let S : Submodule ℂ (A d p) :=
    { carrier := {x | N x < ∞}
      zero_mem' := z.trans_lt ENNReal.zero_lt_top
      add_mem' := fun hx hy => (add _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hx,hy⟩)
      smul_mem' := fun c x hx => (sm c x).trans_lt (ENNReal.mul_lt_top enorm_lt_top hx) }
  let : Norm S := ⟨fun x => (N x.val).toReal⟩
  have fin (x : S) : N x.val < ∞ := x.property
  have coord (x : S) (j : ℕ) : ‖x.val j‖ ≤ (dyadicWeight s j).toReal⁻¹ * ‖x‖ := by
    have hw : dyadicWeight s j ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have h : ‖x.val j‖ₑ ≤ N x.val / dyadicWeight s j := by
      rw [Lp.enorm_def]
      exact component_le f s (P p) (StripLower.pos hq) (forget x.val) j
    simpa only [toReal_enorm, ENNReal.toReal_div,div_eq_inv_mul] using!
      ENNReal.toReal_mono (ENNReal.div_lt_top (fin x).ne hw).ne h
  have sm' (c : ℂ) (x : S) : ‖c • x‖ ≤ ‖c‖ * ‖x‖ := by
    simpa only [ENNReal.toReal_mul,toReal_enorm] using!
      ENNReal.toReal_mono (ENNReal.mul_lt_top enorm_lt_top (fin x)).ne (sm c x.val)
  let core : NormedSpace.Core ℂ S :=
    { norm_nonneg := fun _ => ENNReal.toReal_nonneg
      norm_smul := fun c x => by
        apply le_antisymm (sm' c x)
        by_cases h : c = 0
        · subst c
          simp
          exact ENNReal.toReal_nonneg
        have hh := sm' c⁻¹ (c • x)
        rw [inv_smul_smul₀ h,norm_inv,le_inv_mul_iff₀ (norm_pos_iff.mpr h)] at hh
        exact hh
      norm_triangle := fun x y => by
        change (N (x.val+y.val)).toReal ≤ (N x.val).toReal + (N y.val).toReal
        rw [← ENNReal.toReal_add (fin x).ne (fin y).ne]
        exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨fin x,fin y⟩).ne (add _ _)
      norm_eq_zero_iff := fun x => by
        constructor
        · intro h
          apply Subtype.ext
          funext j
          exact norm_le_zero_iff.mp (by simpa [h] using coord x j)
        · rintro rfl
          exact congrArg ENNReal.toReal z |>.trans ENNReal.toReal_zero }
  let : NormedAddCommGroup S := NormedAddCommGroup.ofCore core
  refine ⟨S,rfl,core,Metric.complete_of_cauchySeq_tendsto ?_⟩
  intro u hu
  have hc (j : ℕ) : CauchySeq (fun n => (u n).val j) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let K := (dyadicWeight s j).toReal⁻¹
    have hK : 0 < K+1 := by unfold K; positivity
    obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp hu (ε/(K+1)) (by positivity)
    refine ⟨k,fun m hm n hn => ?_⟩
    have hh := (lt_div_iff₀ hK).mp (hk m hm n hn)
    rw [dist_eq_norm] at hh ⊢
    exact (coord (u m-u n) j).trans_lt (by nlinarith [norm_nonneg (u m-u n)])
  choose v hv using fun j => cauchySeq_tendsto_of_complete (hc j)
  have hv' : Tendsto (fun n => (u n).val) atTop (𝓝 (v : A d p)) := tendsto_pi_nhds.mpr hv
  have he (x : S) : N x.val = ENNReal.ofReal ‖x‖ := (ENNReal.ofReal_toReal (fin x).ne).symm
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range
  have hfin : N v ≤ ENNReal.ofReal B :=
    (closedBound f s hp hq _).mem_of_tendsto hv' (Eventually.of_forall fun n =>
      (he (u n)).trans_le (ENNReal.ofReal_le_ofReal (hB _ (Set.mem_range_self n))))
  refine ⟨⟨v,hfin.trans_lt ENNReal.ofReal_lt_top⟩,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp hu (ε/2) (by positivity)
  refine ⟨k,fun m hm => ?_⟩
  have h : N ((u m).val - v) ≤ ENNReal.ofReal (ε/2) := by
    apply (closedBound f s hp hq _).mem_of_tendsto (hv'.const_sub (u m).val)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (he (u m - u n)).trans_le (ENNReal.ofReal_le_ofReal (by
      rw [← dist_eq_norm]; exact (hk m hm n hn).le))
  rw [dist_eq_norm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_lt
    ((ENNReal.toReal_ofReal (by positivity)).trans_lt (half_lt_self hε))
end Array


lemma arraysExist (d : ℕ) (f : Bool) (s : ℝ) (hp : 1 < p) (hq : 1 < q) :
    Nonempty (Endpoint (M (d := d) f s p q)) := by
  let : Fact (1 ≤ P p) := ⟨(ENNReal.one_lt_ofReal.mpr hp).le⟩
  apply endpointOf _ (forget (p := p)) forget_inj _ (arrayBanach f s hp hq)
  intro v hv
  obtain ⟨x,hx,-⟩ := (components_iff f s (P p) (StripLower.pos hq) v).mp hv
  exact ⟨x,hx⟩

open private blockMeas from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C06_03
def T (r : InhomogeneousResolution d) : DistSpace d →ₗ[ℂ] Ambient d where
  toFun x j := AEEqFun.mk _ (blockMeas r x j).aestronglyMeasurable
  map_add' x y := by
    funext j
    rw [Pi.add_apply]
    apply AEEqFun.ext
    refine (AEEqFun.coeFn_mk _ _).trans (EventuallyEq.trans ?_ (AEEqFun.coeFn_add _ _).symm)
    refine EventuallyEq.trans ?_ ((AEEqFun.coeFn_mk _ _).add (AEEqFun.coeFn_mk _ _)).symm
    exact Eventually.of_forall fun a => by
      simp only [inhomogeneousBlockFun,blockFun,map_add]; rfl
  map_smul' c x := by
    funext j
    rw [RingHom.id_apply,Pi.smul_apply]
    apply AEEqFun.ext
    refine (AEEqFun.coeFn_mk _ _).trans (EventuallyEq.trans ?_ (AEEqFun.coeFn_smul _ _).symm)
    filter_upwards [AEEqFun.coeFn_mk _ (blockMeas r x j).aestronglyMeasurable (μ := volume)] with a ha
    simp only [inhomogeneousBlockFun,blockFun,map_smul,Pi.smul_apply] at *
    rw [ha]
    rfl

lemma Tnorm (r : InhomogeneousResolution d) (f : Bool) (s p q : ℝ) (x : DistSpace d) :
    M f s p q (T r x) = scale r f s p q x := by
  have h : ∀ j, reps (T r x) j =ᵐ[volume] inhomogeneousBlockFun r j x :=
    fun j => AEEqFun.coeFn_mk _ _
  unfold M
  rw [size_congr f s _ _ h]
  cases f <;> rfl

private lemma extendGraph {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (R : V → W → Prop) (z : R 0 0)
    (a : ∀ {x y u v}, R x u → R y v → R (x+y) (u+v))
    (b : ∀ (c : ℂ) {x u}, R x u → R (c • x) (c • u))
    (e : ∀ {x u v}, R x u → R x v → u = v) :
    ∃ L : V →ₗ[ℂ] W, ∀ x u, R x u → L x = u := by
  let S : Submodule ℂ V :=
    { carrier := {x | ∃ u, R x u}
      zero_mem' := ⟨0,z⟩
      add_mem' := by rintro x y ⟨u,h⟩ ⟨v,k⟩; exact ⟨_,a h k⟩
      smul_mem' := by rintro c x ⟨u,h⟩; exact ⟨_,b c h⟩ }
  choose l hl using fun x : S => show ∃ u, R x.val u from x.property
  let D : S →ₗ[ℂ] W :=
    { toFun := l
      map_add' := fun x y => e (hl _) (a (hl x) (hl y))
      map_smul' := fun c x => e (hl _) (b c (hl x)) }
  obtain ⟨L,hL⟩ := D.exists_extend
  refine ⟨L,fun x u h => ?_⟩
  let v : S := ⟨x,u,h⟩
  exact (LinearMap.congr_fun hL v).trans (e (hl v) h)

abbrev Meas (d : ℕ) := Euclidean d →ₘ[volume] ℂ
def Reg (x : Meas d) (u : DistSpace d) :=
  ∀ φ : Schwartz d, Integrable (fun a => φ a * x a) volume ∧ u φ = ∫ a, φ a * x a

lemma regularExtension (d : ℕ) : ∃ L : Meas d →ₗ[ℂ] DistSpace d,
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Lp ℂ p (volume : Measure (Euclidean d))),
      L x.val = Tempered.regularLp x := by
  have H : ∃ L : Meas d →ₗ[ℂ] DistSpace d, ∀ x u, Reg x u → L x = u := by
    apply extendGraph Reg
    · intro φ
      have h : (fun a => φ a * (0 : Meas d) a) =ᵐ[volume] 0 := by
        filter_upwards [AEEqFun.coeFn_zero (μ := (volume : Measure (Euclidean d))) (β := ℂ)] with a ha
        simp [ha]
      exact ⟨integrable_zero _ _ _ |>.congr h.symm, by rw [integral_congr_ae h]; simp⟩
    · intro x y u v hx hy φ
      have h : (fun a => φ a * (x+y) a) =ᵐ[volume]
          (fun a => φ a * x a) + (fun a => φ a * y a) := by
        filter_upwards [AEEqFun.coeFn_add x y] with a ha
        simp [ha,mul_add]
      refine ⟨((hx φ).1.add (hy φ).1).congr h.symm,?_⟩
      rw [integral_congr_ae h]; simp only [Pi.add_apply]; rw [integral_add (hx φ).1 (hy φ).1,← (hx φ).2,← (hy φ).2]
      rfl
    · intro c x u hx φ
      have h : (fun a => φ a * (c • x) a) =ᵐ[volume] c • (fun a => φ a * x a) := by
        filter_upwards [AEEqFun.coeFn_smul c x] with a ha
        simp [ha,mul_left_comm]
      refine ⟨((hx φ).1.smul c).congr h.symm,?_⟩
      rw [integral_congr_ae h]; simp only [Pi.smul_apply]; rw [integral_smul,← (hx φ).2]
      rfl
    · exact fun h k => DFunLike.ext _ _ fun φ => (h φ).2.trans (k φ).2.symm
  obtain ⟨L,hL⟩ := H
  refine ⟨L,?_⟩
  intro p hp x
  apply hL
  intro φ
  have := ENNReal.HolderConjugate.inv_one_sub_inv' hp.out
  exact ⟨(φ.memLp (1-p⁻¹)⁻¹ volume).integrable_mul (Lp.memLp x),
    AN06.Fourier.Tempered.regularLp_apply x φ⟩


/-- Extend the common series algebraically outside its convergence domain.
Only the restrictions to the two endpoints and the intermediate space are used. -/
lemma synthesisExtension (ψ : FiltersValue d) :
    ∃ S : Ambient d →ₗ[ℂ] DistSpace d, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : ComponentsValue d p)
      (u : DistSpace d), HasSynthesisValue ψ x u → S (ambientOf x) = u := by
  obtain ⟨L,hL⟩ := regularExtension d
  let D : Ambient d →ₗ[ℂ] ℕ → DistSpace d :=
    { toFun := fun x j => block (symbolValue ψ j) (L (x j))
      map_add' := fun x y => by funext j; simp
      map_smul' := fun c x => by funext j; simp }
  obtain ⟨S,hS⟩ := extendGraph (fun x u => HasSum (D x) u)
    (by rw [map_zero]; exact hasSum_zero)
    (by intro x y u v h k; rw [map_add]; exact h.add k)
    (by intro c x u h; rw [map_smul]; exact h.const_smul c)
    (fun h k => h.unique k)
  refine ⟨S,?_⟩
  intro p hp x u h
  apply hS
  have e : D (ambientOf x) = synthesisTermValue ψ x := by
    funext j
    exact congrArg (block (symbolValue ψ j)) (hL p (x j))
  rw [e]
  exact h

def BoundedOn {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (L : V →ₗ[ℂ] W) (N : V → ℝ≥0∞) (D : W → ℝ≥0∞) :=
  ∃ K : ℝ, 0 < K ∧ ∀ x, N x < ∞ → D (L x) ≤ ENNReal.ofReal K * N x

lemma retract (r : InhomogeneousResolution d) (f : Bool) :
    ∃ S : Ambient d →ₗ[ℂ] DistSpace d,
      ∀ (s p q : ℝ), 1 < p → 1 < q →
      BoundedOn S (M f s p q) (scale r f s p q) ∧
      ∀ x, scale r f s p q x < ∞ → S (T r x) = x := by
  obtain ⟨⟨C,hC⟩,H⟩ := C06_03.common r
  obtain ⟨R,hR,hr⟩ := r.low.compactSupport.isBounded.subset_ball_lt 0 (0 : Euclidean d)
  obtain ⟨a,ha,ha'⟩ := exists_between r.annular.innerRadius_pos
  obtain ⟨ψ,-,hb,hf⟩ := H R a (r.annular.outerRadius+1) hR hr ha ha' (by linarith)
  obtain ⟨S,hS⟩ := synthesisExtension ψ
  refine ⟨S,fun s p q hp hq => ?_⟩
  let : Fact (1 ≤ P p) := ⟨(ENNReal.one_lt_ofReal.mpr hp).le⟩
  let : Fact (1 ≤ P q) := ⟨(ENNReal.one_lt_ofReal.mpr hq).le⟩
  let : Fact (P p < ∞) := ⟨ENNReal.ofReal_lt_top⟩
  let m := fun g : A d p => M f s p q (ambientOf g)
  have h : Retracts r ψ {x | scale r f s p q x < ∞} {g | m g < ∞} (scale r f s p q) m := by
    cases f
    · exact hb s (P p) (P q)
    · have he : fDomain d C s (P p) (P q) = fSpaceValue d s (P p) (P q) := by
        ext g
        simp [fDomain,show P p ≠ 1 from (ENNReal.one_lt_ofReal.mpr hp).ne']
      have hh := hf C hC s (P p) (P q)
      rw [he] at hh
      exact hh
  obtain ⟨h1,K,hK,hK',h2⟩ := h
  constructor
  · refine ⟨K.toReal,ENNReal.toReal_pos hK.ne' hK'.ne,fun u hu => ?_⟩
    obtain ⟨g,rfl,-⟩ := (components_iff f s (P p) (StripLower.pos hq) u).mp hu
    obtain ⟨hs,-,he⟩ := h2 g hu
    rw [hS _ g _ hs,ENNReal.ofReal_toReal hK'.ne]
    exact he
  · intro x hx
    obtain ⟨g,⟨hg,hm,-,he⟩,-⟩ := h1 x hx
    have e : T r x = ambientOf g := funext fun j => AEEqFun.ext
      ((AEEqFun.coeFn_mk _ (blockMeas r x j).aestronglyMeasurable).trans (hg j).symm)
    rw [e,hS _ g _ (h2 g hm).1,he]


open private subSeq from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.StripUpper
section Transfer
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {N₀ N₁ : V → ℝ≥0∞} {D₀ D₁ : W → ℝ≥0∞}
  {s₀ s₁ p₀ p₁ q₀ q₁ : ℝ}

lemma Endpoint.fin {N : V → ℝ≥0∞} (X : Endpoint N) (x : X.E) : N (X.incl x) < ∞ := by
  rw [← X.norm_eq]
  exact enorm_lt_top

lemma compatible (X : Endpoint N₀) (Y : Endpoint N₁)
    (hp₀ : 1 < p₀) (hp₁ : 1 < p₁) (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (L : V →ₗ[ℂ] Ambient d) (S : Ambient d →ₗ[ℂ] V)
    (e₀ : ∀ x, M f s₀ p₀ q₀ (L x) = N₀ x)
    (e₁ : ∀ x, M f s₁ p₁ q₁ (L x) = N₁ x)
    (i₀ : ∀ x, N₀ x < ∞ → S (L x) = x)
    (i₁ : ∀ x, N₁ x < ∞ → S (L x) = x) :
    IsClosed {z : X.E × Y.E | X.incl z.1 + Y.incl z.2 = 0} := by
  apply IsSeqClosed.isClosed
  intro u z hu hz
  let a := fun n => L (X.incl (z.1 - (u n).1))
  let b := fun n => L (Y.incl (z.2 - (u n).2))
  have ha : Tendsto (fun n => M f s₀ p₀ q₀ (a n)) atTop (𝓝 0) := by
    simp only [a,e₀,← X.norm_eq]
    simpa using (hz.fst_nhds.const_sub z.1).enorm
  have hb : Tendsto (fun n => M f s₁ p₁ q₁ (b n)) atTop (𝓝 0) := by
    simp only [b,e₁,← Y.norm_eq]
    simpa using (hz.snd_nhds.const_sub z.2).enorm
  let v := L (X.incl z.1 + Y.incl z.2)
  have h (n) : v = a n + b n := by
    have e : X.incl (u n).1 + Y.incl (u n).2 = 0 := hu n
    unfold a b v
    rw [← map_add,map_sub,map_sub,sub_add_sub_comm,e,sub_zero]
  have hv : v = 0 := by
    funext j
    obtain ⟨i,hi,ai⟩ := subSeq (StripLower.pos hp₀) (StripLower.pos hq₀) ha j
    obtain ⟨k,hk,ak⟩ := subSeq (StripLower.pos hp₁) (StripLower.pos hq₁)
      (u := b ∘ i) (hb.comp hi.tendsto_atTop) j
    have ee (n) : reps v j =ᵐ[volume] reps (a n) j + reps (b n) j := by
      rw [h n]
      exact AEEqFun.coeFn_add _ _
    apply AEEqFun.ext
    refine EventuallyEq.trans (g := 0) ?_ AEEqFun.coeFn_zero.symm
    filter_upwards [ai,ak,ae_all_iff.mpr ee] with x hx hy he
    have H := (hx.comp hk.tendsto_atTop).add hy
    rw [add_zero] at H
    exact tendsto_nhds_unique tendsto_const_nhds
      (H.congr' (Eventually.of_forall fun n => (he (i (k n))).symm))
  have hh := congrArg S hv
  unfold v at hh
  rw [map_add,map_add,i₀ _ (X.fin _),i₁ _ (Y.fin _),map_zero] at hh
  exact hh

lemma liftEndpoint {N : V → ℝ≥0∞} {D : W → ℝ≥0∞} (X : Endpoint N) (Y : Endpoint D)
    (L : V →ₗ[ℂ] W) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ x, N x < ∞ → D (L x) ≤ ENNReal.ofReal K * N x) :
    ∃ A : X.E →L[ℂ] Y.E, (∀ x, Y.incl (A x) = L (X.incl x)) ∧ ∀ x, ‖A x‖ ≤ K * ‖x‖ := by
  choose g hg using fun x => Y.onto (L (X.incl x))
    ((h _ (X.fin x)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (X.fin x)))
  let A : X.E →ₗ[ℂ] Y.E :=
    { toFun := g
      map_add' := fun x y => Y.inj (by simp [hg])
      map_smul' := fun c x => Y.inj (by simp [hg]) }
  have hb (x) : ‖A x‖ ≤ K * ‖x‖ := by
    have t := h _ (X.fin x)
    rw [← hg,← Y.norm_eq,← X.norm_eq] at t
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK] using!
      ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top).ne t
  exact ⟨A.mkContinuous K hb,hg,hb⟩


open private i₀ i₁ val₀ val₁ from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.StripUpper
variable {X Y U Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  (C : RealCouple ℂ V X Y) (D : RealCouple ℂ W U Z)

/-- Descend the pair of endpoint maps to the quotient sum and transport both traces. -/
lemma transport (L : V →ₗ[ℂ] W) (a : X →L[ℂ] U) (b : Y →L[ℂ] Z)
    (ha : ∀ x, D.left (a x) = L (C.left x)) (hb : ∀ y, D.right (b y) = L (C.right y))
    (K : ℝ) (hK : 0 ≤ K) (ba : ∀ x, ‖a x‖ ≤ K * ‖x‖) (bb : ∀ y, ‖b y‖ ≤ K * ‖y‖)
    (F : C.Strip) :
    ∃ G : D.Strip, (∀ z, D.sumValue (G.map z) = L (C.sumValue (F.map z))) ∧
      D.boundaryNorm G ≤ K * C.boundaryNorm F := by
  let R : WithLp 1 (X × Y) →ₗ[ℂ] D.StripSum :=
    (((i₀ D).comp a).toLinearMap.coprod ((i₁ D).comp b).toLinearMap).comp
      (WithLp.linearEquiv 1 ℂ (X × Y)).toLinearMap
  have hr (w : WithLp 1 (X × Y)) : D.sumValue (R w) = L (C.left w.fst + C.right w.snd) := by
    change D.sumValue (i₀ D (a w.fst) + i₁ D (b w.snd)) = _
    rw [map_add,val₀,val₁,ha,hb,map_add]
  have hk : LinearMap.ker C.sumMap ≤ LinearMap.ker R := by
    intro w hw
    apply D.sumValue_injective
    rw [hr,show C.left w.fst + C.right w.snd = 0 from hw,map_zero,map_zero]
  let H : C.StripSum →L[ℂ] D.StripSum :=
    ⟨(LinearMap.ker C.sumMap).liftQ R hk,by
      apply (Submodule.isQuotientMap_mkQ (LinearMap.ker C.sumMap)).continuous_iff.mpr
      exact ((i₀ D).continuous.comp (a.continuous.comp (WithLp.continuous_fst 1 X Y))).add
        ((i₁ D).continuous.comp (b.continuous.comp (WithLp.continuous_snd 1 X Y)))⟩
  have he (x) : D.sumValue (H x) = L (C.sumValue x) := by
    obtain ⟨w,rfl,-⟩ := Submodule.Quotient.norm_mk_lt x zero_lt_one
    rw [C.sumValue_mk]
    exact hr w
  have h0 t := (ba (F.trace₀ t)).trans (mul_le_mul_of_nonneg_left (C.trace₀_le_boundaryNorm F t) hK)
  have h1 t := (bb (F.trace₁ t)).trans (mul_le_mul_of_nonneg_left (C.trace₁_le_boundaryNorm F t) hK)
  refine ⟨{ map := H ∘ F.map
            cont := H.continuous.comp_continuousOn F.cont
            bounded := ?_
            holo := H.differentiable.comp_differentiableOn F.holo
            trace₀ := a ∘ F.trace₀
            trace₁ := b ∘ F.trace₁
            cont₀ := a.continuous.comp F.cont₀
            cont₁ := b.continuous.comp F.cont₁
            bounded₀ := ⟨_,Set.forall_mem_range.mpr h0⟩
            bounded₁ := ⟨_,Set.forall_mem_range.mpr h1⟩
            eq₀ := fun t => (he _).trans (by rw [F.eq₀,← ha]; rfl)
            eq₁ := fun t => (he _).trans (by rw [F.eq₁,← hb]; rfl) },
          fun _ => he _,max_le (ciSup_le h0) (ciSup_le h1)⟩
  use ‖H‖ * C.boundaryNorm F
  rintro _ ⟨z,hz,rfl⟩
  exact (H.le_opNorm _).trans (mul_le_mul_of_nonneg_left (strip_le C F z hz) (norm_nonneg _))
end Transfer


theorem interpolation : interpolationType := by
  intro d r f θ s₀ s₁ p₀ p₁ q₀ q₁ p q ht ht' a b c e ep eq N₀ N₁ N
  have hp := (StripLower.exponent ht ht' a b ep).1
  have hq := (StripLower.exponent ht ht' c e eq).1
  refine ⟨scaleExists r f _ a c,scaleExists r f _ b e,?_⟩
  intro X Y
  let s := (1-θ)*s₀ + θ*s₁
  obtain ⟨U⟩ := arraysExist d f s₀ a c
  obtain ⟨Z⟩ := arraysExist d f s₁ b e
  obtain ⟨S,hS⟩ := retract r f
  obtain ⟨⟨k,hk,h₀⟩,i₀⟩ := hS s₀ p₀ q₀ a c
  obtain ⟨⟨l,hl,h₁⟩,i₁⟩ := hS s₁ p₁ q₁ b e
  have hi := (hS s p q hp hq).2
  let C : RealCouple ℂ (DistSpace d) X.E Y.E :=
    ⟨X.incl,Y.incl,X.inj,Y.inj,compatible X Y a b c e (T r) S
      (Tnorm r f s₀ p₀ q₀) (Tnorm r f s₁ p₁ q₁) i₀ i₁⟩
  let D : RealCouple ℂ (Ambient d) U.E Z.E :=
    ⟨U.incl,Z.incl,U.inj,Z.inj,compatible (f := f) (s₀ := s₀) (s₁ := s₁)
      U Z a b c e LinearMap.id LinearMap.id (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl)⟩
  obtain ⟨A₀,ha₀,ba₀⟩ := liftEndpoint X U (T r) 1 zero_le_one
    (fun x _ => by rw [Tnorm,ENNReal.ofReal_one,one_mul])
  obtain ⟨A₁,ha₁,ba₁⟩ := liftEndpoint Y Z (T r) 1 zero_le_one
    (fun x _ => by rw [Tnorm,ENNReal.ofReal_one,one_mul])
  obtain ⟨B₀,hb₀,bb₀⟩ := liftEndpoint U X S k hk.le h₀
  obtain ⟨B₁,hb₁,bb₁⟩ := liftEndpoint Z Y S l hl.le h₁
  have lower (F : C.Strip) : N (C.sumValue (F.map θ)) ≤ ENNReal.ofReal (C.boundaryNorm F) := by
    obtain ⟨G,hG,hb⟩ := transport C D (T r) A₀ A₁ ha₀ ha₁ 1 zero_le_one ba₀ ba₁ F
    rw [one_mul] at hb
    have h := StripLower.lower D f θ s₀ s₁ p₀ p₁ q₀ q₁ p q ht ht' a b c e ep eq
      (fun x => (U.norm_eq x).ge) (fun x => (Z.norm_eq x).ge) G
    rw [hG] at h
    rw [show N = scale r f s p q from rfl,← Tnorm]
    exact h.trans (ENNReal.ofReal_le_ofReal hb)
  let K := max k l
  have hK : 0 < K := hk.trans_le (le_max_left _ _)
  have upperBound (x : DistSpace d) (hx : N x < ∞) :
      ∃ F : C.Strip, C.sumValue (F.map θ) = x ∧ C.boundaryNorm F ≤ K * 4 * (N x).toReal := by
    have m : M f s p q (T r x) = N x := Tnorm r f s p q x
    have ep' : 1/(P p).toReal = (1-θ)/(P p₀).toReal + θ/(P p₁).toReal := by
      simpa only [P,ENNReal.toReal_ofReal (zero_le_one.trans hp.le),
        ENNReal.toReal_ofReal (zero_le_one.trans a.le),ENNReal.toReal_ofReal (zero_le_one.trans b.le)]
        using ep
    have eq' : 1/(P q).toReal = (1-θ)/(P q₀).toReal + θ/(P q₁).toReal := by
      simpa only [P,ENNReal.toReal_ofReal (zero_le_one.trans hq.le),
        ENNReal.toReal_ofReal (zero_le_one.trans c.le),ENNReal.toReal_ofReal (zero_le_one.trans e.le)]
        using eq
    obtain ⟨G,hG,hb⟩ := StripUpper.upper D f θ s₀ s₁ (P p₀) (P p₁) (P q₀) (P q₁) (P p) (P q)
      ht ht' (ENNReal.one_lt_ofReal.mpr a) ENNReal.ofReal_lt_top
      (ENNReal.one_lt_ofReal.mpr b) ENNReal.ofReal_lt_top
      (ENNReal.one_lt_ofReal.mpr c) ENNReal.ofReal_lt_top
      (ENNReal.one_lt_ofReal.mpr e) ENNReal.ofReal_lt_top
      (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_lt_top
      (ENNReal.one_lt_ofReal.mpr hq) ENNReal.ofReal_lt_top ep' eq'
      ⟨U.norm_eq,U.onto⟩ ⟨Z.norm_eq,Z.onto⟩ (T r x) (m.trans_lt hx)
    obtain ⟨F,hF,hb'⟩ := transport D C S B₀ B₁ hb₀ hb₁ K hK.le
      (fun y => (bb₀ y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (fun y => (bb₁ y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) G
    refine ⟨F,(hF θ).trans (by rw [hG,hi x hx]),hb'.trans ?_⟩
    rw [mul_assoc,← m]
    exact mul_le_mul_of_nonneg_left hb hK.le
  have fin (x : C.complexSpace θ) : N x.val < ∞ := by
    obtain ⟨F,h⟩ := x.property.2
    rw [← h]
    exact (lower F).trans_lt ENNReal.ofReal_lt_top
  refine ⟨C,rfl,rfl,Set.ext fun x => ⟨fun h => fin ⟨x,h⟩,fun h => ?_⟩,K*4,by positivity,?_⟩
  · obtain ⟨F,hF,-⟩ := upperBound x h
    exact ⟨⟨ht,ht'⟩,F,hF⟩
  intro x
  obtain ⟨F,hF,hb⟩ := upperBound x.val (fin x)
  refine ⟨C.le_complexNorm x ?_,(C.complexNorm_le x F hF).trans hb⟩
  intro G hG
  rw [← hG]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (lower G)).trans_eq
    (ENNReal.toReal_ofReal (C.boundaryNorm_nonneg G))


open Complex.HadamardThreeLines

theorem vanishing : vanishingType := by
  intro V X Y _ _ _ _ _ _ C θ ht ht' x ε hε
  obtain ⟨F,hF,hb⟩ : ∃ F : C.Strip, C.sumValue (F.map θ) = x.val ∧
      C.boundaryNorm F < C.complexNorm θ x + ε := by
    by_contra! h
    exact (lt_add_of_pos_right (C.complexNorm θ x) hε).not_ge (C.le_complexNorm x h)
  have lim : Tendsto (fun δ => Real.exp δ * C.boundaryNorm F) (𝓝[>] (0 : ℝ))
      (𝓝 (C.boundaryNorm F)) := by
    have h : Tendsto Real.exp (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h.mul_const (C.boundaryNorm F)
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hd⟩ := (pos.and (lim.eventually (gt_mem_nhds hb))).exists
  change 0 < δ at hδ
  let w := fun z : ℂ => Complex.exp (δ * (z - θ)^2)
  have dw : Differentiable ℂ w := by unfold w; fun_prop
  have wn (z : ℂ) : ‖w z‖ = Real.exp (δ * ((z.re-θ)^2 - z.im^2)) := by
    simp [w,Complex.norm_exp,pow_two]
  have wb (z : ℂ) (hz : z ∈ verticalClosedStrip 0 1) : ‖w z‖ ≤ Real.exp δ := by
    have h : z.re ∈ Set.Icc (0:ℝ) 1 := hz
    rw [wn,Real.exp_le_exp]
    have hs : (z.re-θ)^2 - z.im^2 ≤ 1 := by
      nlinarith [h.1,h.2,sq_nonneg z.im,mul_nonneg
        (show 0 ≤ 1-(z.re-θ) by linarith [h.2]) (show 0 ≤ 1+(z.re-θ) by linarith [h.1])]
    exact mul_le_of_le_one_right hδ.le hs
  let u := fun t : ℝ => (t : ℂ) * Complex.I
  let v := fun t : ℝ => 1 + (t : ℂ) * Complex.I
  have l (t) : ‖w (u t) • F.trace₀ t‖ ≤ Real.exp δ * C.boundaryNorm F := by
    rw [norm_smul]
    exact mul_le_mul (wb _ (by simp [u,verticalClosedStrip])) (C.trace₀_le_boundaryNorm F t)
      (norm_nonneg _) (Real.exp_pos _).le
  have r (t) : ‖w (v t) • F.trace₁ t‖ ≤ Real.exp δ * C.boundaryNorm F := by
    rw [norm_smul]
    exact mul_le_mul (wb _ (by simp [v,verticalClosedStrip])) (C.trace₁_le_boundaryNorm F t)
      (norm_nonneg _) (Real.exp_pos _).le
  have decay (a : ℝ) : Tendsto (fun t : ℝ => Real.exp (δ * ((a-θ)^2 - t^2)))
      (cobounded ℝ) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t^2) (cobounded ℝ) atTop := by
      simpa [Function.comp_def,Real.norm_eq_abs] using
        (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp (tendsto_norm_cobounded_atTop (E := ℝ))
    have H := (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (h.const_mul_atTop hδ))).const_mul (Real.exp (δ * (a-θ)^2))
    simpa only [Function.comp_def,mul_zero,← Real.exp_add,sub_eq_add_neg,mul_add,mul_neg] using H
  have vanish {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (g : ℝ → ℂ) (y : ℝ → E) (hy : ∀ t, ‖y t‖ ≤ C.boundaryNorm F)
      (hg : Tendsto (fun t => ‖w (g t)‖) (cobounded ℝ) (𝓝 0)) :
      Tendsto (fun t => w (g t) • y t) (cobounded ℝ) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have H := hg.mul_const (C.boundaryNorm F)
    rw [zero_mul] at H
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
      (fun _ => norm_nonneg _) (fun t => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hy t) (norm_nonneg _))
  have cu : Continuous u := by unfold u; fun_prop
  have cv : Continuous v := by unfold v; fun_prop
  refine ⟨{ map := fun z => w z • F.map z
            cont := dw.continuous.continuousOn.smul F.cont
            bounded := ?_
            holo := dw.differentiableOn.smul F.holo
            trace₀ := fun t => w (u t) • F.trace₀ t
            trace₁ := fun t => w (v t) • F.trace₁ t
            cont₀ := (dw.continuous.comp cu).smul F.cont₀
            cont₁ := (dw.continuous.comp cv).smul F.cont₁
            bounded₀ := ⟨_,Set.forall_mem_range.mpr l⟩
            bounded₁ := ⟨_,Set.forall_mem_range.mpr r⟩
            eq₀ := fun t => by rw [map_smul,F.eq₀,map_smul]
            eq₁ := fun t => by rw [map_smul,F.eq₁,map_smul] },
          ?_,vanish u _ (C.trace₀_le_boundaryNorm F) ?_,vanish v _ (C.trace₁_le_boundaryNorm F) ?_,
          (max_le (ciSup_le l) (ciSup_le r)).trans_lt hd⟩
  · use Real.exp δ * C.boundaryNorm F
    rintro _ ⟨z,hz,rfl⟩
    simp only [Function.comp_apply,norm_smul]
    exact mul_le_mul (wb z hz) (strip_le C F z hz) (norm_nonneg _) (Real.exp_pos _).le
  · change C.sumValue (w θ • F.map θ) = _
    simp [w,hF]
  · simpa [wn,u] using decay 0
  · simpa [wn,v] using decay 1

end JointAnalysis.AN11.C06_05

