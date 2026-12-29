import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GermAlgebra
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Identity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Germs
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

noncomputable section
open Filter Topology Set Metric
namespace FourVolumes.AN05
variable {n : ℕ}

theorem germUnit (u : Rn n) : IsUnit u ↔ germValue 0 u ≠ 0 := by
  refine ⟨fun h => (h.map (germValue 0)).ne_zero, ?_⟩
  rcases u with ⟨_, f, ⟨U,o,h,F⟩,rfl⟩
  intro hn
  change f 0 ≠ 0 at hn
  have hd := powerDifferentiable F
  obtain ⟨V,hV,p,k⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (o.mem_nhds h) ((hd.continuousOn.continuousAt (o.mem_nhds h))
      (isOpen_ne.mem_nhds hn)))
  have G : HolomorphicOn (fun z => (f z)⁻¹) V :=
    (holomorphicIff p).2 ((hd.mono fun _ hz => (hV hz).1).inv fun _ hz => (hV hz).2)
  refine isUnit_iff_exists_inv.mpr ⟨(⟨_,fun z => (f z)⁻¹,⟨V,p,k,G⟩,rfl⟩ : Rn n),?_⟩
  apply Subtype.ext
  exact Germ.coe_eq.mpr (show (fun z => f z * (f z)⁻¹) =ᶠ[𝓝 0] (fun _ => 1) from
    (p.eventually_mem k).mono fun _ hz => mul_inv_cancel₀ (hV hz).2)

instance germLocal (n : ℕ) : IsLocalRing (Rn n) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  rw [germUnit, germUnit, map_sub, map_one]
  by_cases h : germValue 0 a = 0 <;> simp [h]

theorem germMaximal (n : ℕ) [IsLocalRing (Rn n)] :
    IsLocalRing.maximalIdeal (Rn n) = RingHom.ker (germValue (0 : Cn n)) := by
  ext x
  change ¬IsUnit x ↔ germValue 0 x = 0
  simp [germUnit]

theorem germZeroDim : Function.Bijective (germValue (0 : Cn 0)) := by
  constructor
  · rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩ h
    apply Subtype.ext
    exact Germ.coe_eq.mpr (show f =ᶠ[𝓝 0] g from Eventually.of_forall fun z => by
      rw [Subsingleton.elim z 0]; exact h)
  · intro c
    exact ⟨⟨_,fun _ => c,⟨univ,isOpen_univ,mem_univ _,(holomorphicIff isOpen_univ).2
      (differentiableOn_const _)⟩,rfl⟩,rfl⟩

theorem germNoZero : NoZeroDivisors (Rn n) := by
  constructor
  rintro ⟨_,f,⟨U,o,h,F⟩,rfl⟩ ⟨_,g,⟨V,p,k,G⟩,rfl⟩ he
  have e : (fun z => f z * g z) =ᶠ[𝓝 0] (fun _ => 0) :=
    Germ.coe_eq.mp (congrArg Subtype.val he)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (o.mem_nhds h) (p.mem_nhds k)) e)
  let B := ball (0 : Cn n) r
  have H : HolomorphicOn g B := (holomorphicIff isOpen_ball).2
    ((powerDifferentiable G).mono fun _ hz => (hs hz).1.2)
  by_cases hf : ∀ z ∈ B, f z = 0
  · left
    exact Subtype.ext (Germ.coe_eq.mpr (show f =ᶠ[𝓝 0] (fun _ => 0) from
      (isOpen_ball.eventually_mem (mem_ball_self hr)).mono hf))
  right
  push Not at hf
  obtain ⟨z,hz,hf⟩ := hf
  have hc := (powerDifferentiable F).continuousOn.continuousAt (o.mem_nhds (hs hz).1.1)
  obtain ⟨W,w,ow,hw⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hz) (hc (isOpen_ne.mem_nhds hf)))
  have E := identityOnDomain isOpen_ball
    ⟨⟨z,hz⟩,(convex_ball (0 : Cn n) r).isPreconnected⟩ H
    ((holomorphicIff isOpen_ball).2 (differentiableOn_const (0 : ℂ))) ow ⟨z,hw⟩
    (fun _ hy => (w hy).1) (fun y hy => (mul_eq_zero.mp (hs (w hy).1).2).resolve_left (w hy).2)
  exact Subtype.ext (Germ.coe_eq.mpr (show g =ᶠ[𝓝 0] (fun _ => 0) from
    (isOpen_ball.eventually_mem (mem_ball_self hr)).mono fun _ hy => E hy))

instance germDomain (n : ℕ) : _root_.IsDomain (Rn n) := by
  let := germNoZero (n := n)
  exact NoZeroDivisors.to_isDomain _

namespace GermSeries
variable {p q : Cn n → Cn n} {U V : Set (Cn n)}

def pull (hp : HolomorphicMapOn p U) (h : 0 ∈ U) (e : p 0 = 0) : Rn n →+* Rn n :=
  let D := (holomorphicMapIff hp.1).mp hp
  let t : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [e] using (D.continuousOn.continuousAt (hp.1.mem_nhds h)).tendsto
  { toFun := fun u => ⟨u.val.compTendsto p t, by
      obtain ⟨f,⟨W,o,k,F⟩,hu⟩ := u.property
      rw [← hu]
      obtain ⟨A,a,b,c⟩ := _root_.mem_nhds_iff.mp
        (inter_mem (hp.1.mem_nhds h) (t (o.mem_nhds k)))
      exact ⟨f ∘ p,⟨A,b,c,(holomorphicIff b).2
        ((powerDifferentiable F).comp (D.mono fun _ hz => (a hz).1) fun _ hz => (a hz).2)⟩,rfl⟩⟩
    map_zero' := Subtype.ext rfl
    map_one' := Subtype.ext rfl
    map_add' := by
      rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
      exact Subtype.ext rfl
    map_mul' := by
      rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
      exact Subtype.ext rfl }

lemma cancel (hp : HolomorphicMapOn p U) (hq : HolomorphicMapOn q V)
    (h : 0 ∈ U) (k : 0 ∈ V) (e : p 0 = 0) (d : q 0 = 0)
    (H : p ∘ q =ᶠ[𝓝 0] id) : Function.LeftInverse (pull hq k d) (pull hp h e) := by
  rintro ⟨_,f,_,rfl⟩
  exact Subtype.ext (Germ.coe_eq.mpr (show (f ∘ p) ∘ q =ᶠ[𝓝 0] f from
    H.mono fun _ hz => congrArg f hz))

end GermSeries

theorem germChange : Expected.germChange := by
  intro n p q U V hp hq h k e d H K
  refine ⟨RingEquiv.ofRingHom (GermSeries.pull hp h e) (GermSeries.pull hq k d)
    (RingHom.ext (GermSeries.cancel hq hp k h d e H))
    (RingHom.ext (GermSeries.cancel hp hq h k e d K)), ?_⟩
  rintro ⟨u,hu⟩ f hf
  change (f : Germ (𝓝 (0 : Cn n)) ℂ) = u at hf
  subst u
  rfl

namespace GermSeries
variable {c d : MultiIndex n → ℂ} {u v : Rn n} {r : Polyradius n}

lemma discOpen (r : Polyradius n) : IsOpen (polydisc 0 r) := by
  simp only [polydisc, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const

lemma discZero (r : Polyradius n) : 0 ∈ polydisc 0 r :=
  fun j => by simpa using r.property j

def Represents (u : Rn n) (c : MultiIndex n → ℂ) :=
  ∃ f : Cn n → ℂ, (f : Germ (𝓝 (0 : Cn n)) ℂ) = u.val ∧
    ∀ᶠ z in 𝓝 (0 : Cn n), HasSum (fun α => c α * multiPow z α) (f z)

lemma ofSeries {f : Cn n → ℂ} (e : (f : Germ (𝓝 (0 : Cn n)) ℂ) = u.val)
    (h : HasPolydiscSeries f c 0 r) : Represents u c :=
  ⟨f,e,((discOpen r).eventually_mem (discZero r)).mono fun z hz => by
    simpa using h.2 z hz⟩

lemma existsRep (u : Rn n) : ∃ c, Represents u c := by
  obtain ⟨f,⟨U,_,h,F⟩,e⟩ := u.property
  obtain ⟨_,_,c,H⟩ := F _ h
  exact ⟨c,ofSeries e H⟩

lemma localSeries {f : Cn n → ℂ}
    (h : ∀ᶠ z in 𝓝 (0 : Cn n), HasSum (fun α => c α * multiPow z α) (f z)) :
    ∃ r, HasPolydiscSeries f c 0 r := by
  obtain ⟨ε,he,H⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨⟨fun _ => ε,fun _ => he⟩,powerOfSum fun z hz => ?_⟩
  simp only [sub_zero]
  apply H
  rw [mem_ball, dist_pi_lt_iff he]
  exact fun j => by rw [dist_eq_norm]; exact hz j

lemma Represents.unique (h : Represents u c) (k : Represents u d) : c = d := by
  obtain ⟨f,e,H⟩ := h
  obtain ⟨g,b,K⟩ := k
  obtain ⟨_,F⟩ := localSeries H
  have E := Germ.coe_eq.mp (b.trans e.symm)
  obtain ⟨_,G⟩ := localSeries (f := f) (c := d)
    ((K.and E).mono fun z hz => hz.2 ▸ hz.1)
  exact powerUnique F G

lemma Represents.add (h : Represents u c) (k : Represents v d) : Represents (u+v) (c+d) := by
  obtain ⟨f,e,H⟩ := h
  obtain ⟨g,b,K⟩ := k
  refine ⟨fun z => f z + g z,?_,(H.and K).mono fun z hz => ?_⟩
  · change _ = u.val + v.val
    rw [← e,← b]; rfl
  · simpa only [Pi.add_apply,add_mul] using hz.1.add hz.2

lemma repZero : Represents (0 : Rn n) 0 :=
  ⟨fun _ => 0,rfl,Eventually.of_forall fun z => by simp⟩

def coeff (n : ℕ) : Rn n →+ (MultiIndex n → ℂ) where
  toFun u := (existsRep u).choose
  map_zero' := (existsRep _).choose_spec.unique repZero
  map_add' u v := (existsRep _).choose_spec.unique
    ((existsRep u).choose_spec.add (existsRep v).choose_spec)

lemma rep (u : Rn n) : Represents u (coeff n u) := (existsRep u).choose_spec

lemma coeff_injective : Function.Injective (coeff n) := by
  intro x y h
  obtain ⟨f,e,F⟩ := rep x
  obtain ⟨g,b,G⟩ := rep y
  rw [h] at F
  exact Subtype.ext (e.symm.trans ((Germ.coe_eq.mpr
    ((F.and G).mono fun _ hz => hz.1.unique hz.2)).trans b))

lemma coeff_zero (u : Rn n) : coeff n u 0 = germValue 0 u := by
  obtain ⟨f,e,F⟩ := rep u
  have H := F.self_of_nhds
  have K := hasSum_single (f := fun α => coeff n u α * multiPow 0 α) 0 (by
    intro α h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change α i ≠ 0 at hi
    rw [multiPow, Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero])
  have E : f 0 = germValue 0 u := congrArg Germ.value e
  simpa [multiPow] using (K.unique H).trans E

lemma realize (h : Summable (fun α => ‖c α‖ * radiusPow r α)) :
    ∃ u : Rn n, coeff n u = c := by
  let f := fun z : Cn n => ∑' α, c α * multiPow z α
  have H : HasPolydiscSeries f c 0 r := by
    apply powerOfSum
    intro z hz
    rw [sub_zero]
    apply Summable.hasSum
    apply Summable.of_norm_bounded h
    intro α
    rw [norm_mul, multiPow, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using (hz i).le) _
  let u : Rn n := ⟨_,f,⟨_,discOpen r,discZero r,powerReexpand H⟩,rfl⟩
  exact ⟨u,(rep u).unique (ofSeries rfl H)⟩

def step (i : Fin n) : MultiIndex n := fun j => if j = i then 1 else 0

lemma deg_step (α : MultiIndex n) (i : Fin n) :
    ∑ j, (α + step i) j = (∑ j, α j) + 1 := by
  simp [step,Finset.sum_add_distrib]

lemma step_le {α : MultiIndex n} {i : Fin n} : step i ≤ α ↔ 0 < α i := by
  constructor
  · intro h
    change 1 ≤ α i
    simpa [step] using h i
  · intro h j
    change 1 ≤ α i at h
    by_cases e : j = i <;> simp [step,e,h]

lemma step_inj (i : Fin n) : Function.Injective (fun α => α + step i) :=
  fun _ _ => add_right_cancel

lemma coeff_mul (u : Rn n) (i : Fin n) (α : MultiIndex n) :
    coeff n (u * coordinateGerm i) α =
      if step i ≤ α then coeff n u (α - step i) else 0 := by
  let d := fun β => if step i ≤ β then coeff n u (β - step i) else 0
  suffices h : Represents (u * coordinateGerm i) d from
    congrFun ((rep _).unique h) α
  obtain ⟨f,e,F⟩ := rep u
  refine ⟨fun z => f z * z i,?_,F.mono fun z hz => ?_⟩
  · change _ = u.val * (coordinateGerm i).val
    rw [← e]; rfl
  · apply ((step_inj i).hasSum_iff ?_).mp
    · apply (hz.mul_right (z i)).congr_fun
      intro β
      have h : step i ≤ β + step i := le_add_self
      simp only [Function.comp_apply,d,ite_eq_left h,show β + step i - step i = β by ext; simp,multiPow,
        Pi.add_apply,pow_add,Finset.prod_mul_distrib,mul_assoc]
      simp [step]
    · intro β h
      have k : ¬step i ≤ β := fun l => h ⟨β - step i,by ext j; exact Nat.sub_add_cancel (l j)⟩
      simp [d,k]

lemma divide (u : Rn n) (i : Fin n) :
    ∃ v : Rn n, ∀ α, coeff n v α = coeff n u (α + step i) := by
  obtain ⟨_,_,F⟩ := rep u
  obtain ⟨r,H⟩ := localSeries F
  obtain ⟨s,hs,_⟩ := Power.inside (discZero r)
  have S := ((H.1 s hs).comp_injective (step_inj i)).div_const (s.val i)
  suffices h : Summable (fun α => ‖coeff n u (α + step i)‖ * radiusPow s α) by
    obtain ⟨v,e⟩ := realize (c := fun α => coeff n u (α + step i)) h
    exact ⟨v,congrFun e⟩
  apply S.congr
  intro α
  have E : radiusPow s (step i) = s.val i := by
    simp [radiusPow,step]
  have A : radiusPow s (α + step i) = radiusPow s α * radiusPow s (step i) := by
    simp [radiusPow,pow_add,Finset.prod_mul_distrib]
  simp only [Function.comp_apply,A,E,← mul_assoc,mul_div_cancel_right₀ _ (s.property i).ne']

abbrev coordIdeal (n : ℕ) := Ideal.span (Set.range (@coordinateGerm n))

def Vanish (k : ℕ) (u : Rn n) := ∀ α : MultiIndex n, ∑ j, α j < k → coeff n u α = 0

lemma decompose (k : ℕ) (ih : ∀ v : Rn n, Vanish k v → v ∈ coordIdeal n ^ k)
    (S : Finset (Fin n)) (u : Rn n) (h : Vanish (k+1) u)
    (hs : ∀ α, coeff n u α ≠ 0 → ∃ i ∈ S, 0 < α i) :
    u ∈ coordIdeal n ^ (k+1) := by
  induction S using Finset.induction_on generalizing u with
  | empty =>
    have E : u = 0 := by
      apply coeff_injective
      rw [map_zero]
      funext α
      by_contra H
      obtain ⟨i,hi,_⟩ := hs α H
      simp at hi
    simp [E]
  | @insert i S _ rec =>
    obtain ⟨v,e⟩ := divide u i
    have hv : Vanish k v := by
      intro α ha
      rw [e]
      apply h
      rw [deg_step]
      omega
    have E (α) : coeff n (u - v * coordinateGerm i) α =
        if step i ≤ α then 0 else coeff n u α := by
      rw [map_sub, Pi.sub_apply, coeff_mul]
      split
      · rename_i l
        rw [e,show α - step i + step i = α by ext j; exact Nat.sub_add_cancel (l j),sub_self]
      · rw [sub_zero]
    have H : u - v * coordinateGerm i ∈ coordIdeal n ^ (k+1) := by
      apply rec
      · intro α ha
        simp [E,h α ha]
      · intro α ha
        simp only [E,step_le] at ha
        split at ha
        · contradiction
        · rename_i l
          obtain ⟨j,hj,p⟩ := hs α ha
          exact ⟨j,(Finset.mem_insert.mp hj).resolve_left (by rintro rfl; contradiction),p⟩
    have K : v * coordinateGerm i ∈ coordIdeal n ^ (k+1) := by
      rw [pow_succ]
      exact Ideal.mul_mem_mul (ih v hv) (Ideal.subset_span (Set.mem_range_self i))
    simpa using (coordIdeal n ^ (k+1)).add_mem H K

lemma mem_pow (k : ℕ) (u : Rn n) (h : Vanish k u) : u ∈ coordIdeal n ^ k := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    apply decompose k ih Finset.univ u h
    intro α ha
    by_contra! H
    exact ha (h α (by simp [show α = 0 by ext i; exact Nat.eq_zero_of_le_zero (H i (Finset.mem_univ i))]))

lemma vanish_pow (k : ℕ) (u : Rn n) (h : u ∈ coordIdeal n ^ k) : Vanish k u := by
  induction k generalizing u with
  | zero => intro α ha; omega
  | succ k ih =>
    rw [pow_succ] at h
    obtain ⟨a,ha,rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum
      (coordIdeal n ^ k) coordinateGerm u).mp h
    intro α hα
    simp only [Finsupp.sum,smul_eq_mul,map_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_mul]
    split
    · rename_i l
      apply ih _ (ha i)
      have E := deg_step (α - step i) i
      rw [show α - step i + step i = α by ext j; exact Nat.sub_add_cancel (l j)] at E
      omega
    · rfl

lemma realizeJet (k : ℕ) (f : JetIndex n k → ℂ) :
    ∃ u : Rn n, ∀ α : JetIndex n k, coeff n u α.val = f α := by
  let c := fun α : MultiIndex n => if h : ∑ j, α j < k then f ⟨α,h⟩ else 0
  let r : Polyradius n := ⟨fun _ => 1,fun _ => one_pos⟩
  have H : Summable (fun α => ‖c α‖ * radiusPow r α) := by
    apply summable_of_ne_finset_zero (s := Finset.univ.image (fun b : Fin n → Fin (k+1) => fun j => (b j).val))
    intro α ha
    have K : ¬ ∑ j, α j < k := by
      intro l
      apply ha
      have B (i : Fin n) : α i ≤ k := le_trans (Finset.single_le_sum (f := α)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) l.le
      exact Finset.mem_image.mpr ⟨fun i => ⟨α i,Nat.lt_succ_of_le (B i)⟩,Finset.mem_univ _,rfl⟩
    simp [c,K]
  obtain ⟨u,e⟩ := realize H
  exact ⟨u,fun α => by simp [e,c,α.property]⟩

end GermSeries
open GermSeries

theorem germCoordinates (n : ℕ) :
    RingHom.ker (germValue (0 : Cn n)) = Ideal.span (Set.range (@coordinateGerm n)) := by
  ext u
  rw [RingHom.mem_ker, ← coeff_zero]
  constructor
  · intro h
    have H : Vanish 1 u := by
      intro α ha
      have E : α = 0 := by
        funext i
        exact (Finset.sum_eq_zero_iff.mp (Nat.lt_one_iff.mp ha)) i (Finset.mem_univ i)
      rwa [E]
    simpa only [pow_one] using mem_pow 1 u H
  · intro h
    exact vanish_pow 1 u (by rwa [pow_one]) 0 (by simp)

theorem germJets : Expected.germJets := by
  intro n k
  let J : Rn n →+ (JetIndex n k → ℂ) :=
    { toFun := fun u α => coeff n u α.val
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  refine ⟨J,?_,?_,?_⟩
  · intro f
    obtain ⟨u,h⟩ := realizeJet k f
    exact ⟨u,funext h⟩
  · intro u
    rw [germCoordinates]
    exact ⟨fun h => mem_pow k u fun α ha => congrFun h ⟨α,ha⟩,
      fun h => funext fun α => vanish_pow k u h α.val α.property⟩
  · intro u f c r e h α
    exact congrFun ((rep u).unique (ofSeries e h)) α.val

end FourVolumes.AN05
