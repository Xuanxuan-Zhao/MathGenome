import Mathlib.Topology.Sheaves.Sheafify
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SolutionComplex
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DivisorResolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DivisorSolution
import Mathlib.Topology.Sheaves.Abelian
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.HolomorphicJets
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Algebra.Homology.Embedding.TruncGEHomology
import Mathlib.Algebra.Homology.SingleHomology

noncomputable section
universe u
namespace JointExpansions.AN19.DivisorSol
open FourVolumes.AN05 GermSeries Filter Topology
set_option maxHeartbeats 700000
variable {n m : ℕ}

/-- Pullback on analytic germs along a pointed holomorphic map. -/
def pullback (p : Cn n → Cn m) (d : Differentiable ℂ p) (e : p 0 = 0) :
    Rn m →+* Rn n where
  toFun a := ⟨a.val.compTendsto p (by simpa only [e] using d.continuous.tendsto 0), by
    obtain ⟨f,⟨U,o,h,F⟩,ha⟩ := a.property
    rw [← ha]
    have op := o.preimage d.continuous
    exact ⟨f ∘ p,⟨_,op,show p 0 ∈ U by rwa [e],(holomorphicIff op).2
      ((powerDifferentiable F).comp d.differentiableOn (fun _ hz => hz))⟩,rfl⟩⟩
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' := by
    rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
    exact Subtype.ext rfl
  map_mul' := by
    rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩
    exact Subtype.ext rfl

def embed (w : Cn n) : Cn (n+1) := Fin.cons 0 w

lemma embed_diff : Differentiable ℂ (embed (n := n)) := by
  apply differentiable_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => simp only [embed,Fin.cons_zero]; fun_prop
  | succ i => simp only [embed,Fin.cons_succ]; fun_prop

lemma embed_zero : embed (0 : Cn n) = 0 := by
  ext i
  cases i using Fin.cases <;> simp [embed]

def slice (n : ℕ) := pullback (embed (n := n)) embed_diff embed_zero

lemma slice_val (a : Rn (n+1)) (f : Cn (n+1) → ℂ)
    (h : (f : Filter.Germ (𝓝 (0 : Cn (n+1))) ℂ) = a.val) :
    (slice n a).val = (fun w => f (embed w) : Filter.Germ (𝓝 (0 : Cn n)) ℂ) := by
  unfold slice pullback
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ← h]
  rfl

lemma onto (n : ℕ) : Function.Surjective (slice n) := by
  let t : Cn (n+1) → Cn n := fun z i => z i.succ
  rintro ⟨_,f,h,rfl⟩
  refine ⟨pullback t (by unfold t; fun_prop) rfl ⟨_,f,h,rfl⟩,Subtype.ext ?_⟩
  rw [slice_val _ (f ∘ t) rfl]
  have hte (w : Cn n) : t (embed w) = w := by ext; simp [t,embed]
  simp only [Function.comp_apply,hte]

def pad (α : MultiIndex n) : MultiIndex (n+1) := Fin.cons 0 α

lemma slice_coeff (a : Rn (n+1)) (α : MultiIndex n) :
    coeff n (slice n a) α = coeff (n+1) a (pad α) := by
  have hi : Function.Injective (pad (n := n)) := by
    intro a b h
    funext i
    simpa [pad] using congrFun h i.succ
  suffices h : Represents (slice n a) (fun β => coeff (n+1) a (pad β)) from
    congrFun ((rep _).unique h) α
  obtain ⟨f,e,H⟩ := rep a
  have t : Tendsto (embed (n := n)) (𝓝 0) (𝓝 0) := by
    simpa only [embed_zero] using (embed_diff (n := n)).continuous.tendsto 0
  refine ⟨_,(slice_val a f e).symm,(t.eventually H).mono fun w hw => ?_⟩
  apply (hi.hasSum_iff ?_).mpr hw |>.congr_fun
  · intro β
    simp [pad,embed,multiPow,Fin.prod_univ_succ]
  · intro γ hg
    have ne : γ 0 ≠ 0 := by
      intro eq
      apply hg
      exact ⟨Fin.tail γ,by unfold pad; rw [← eq,Fin.cons_self_tail]⟩
    simp [multiPow,Fin.prod_univ_succ,embed,zero_pow ne]

theorem normalExact : normalColumn := by
  intro n
  refine ⟨?_,slice n,onto n,slice_val,?_⟩
  · intro a b h
    apply coeff_injective
    funext α
    have E := congrArg (fun u => coeff (n+1) u (α + step 0)) h
    have le : step (0 : Fin (n+1)) ≤ α + step 0 := le_add_self
    have sub : α + step 0 - step 0 = α := by ext; simp
    simpa only [coeff_mul,ite_eq_left le,sub] using E
  · intro a
    constructor
    · intro h
      obtain ⟨b,hb⟩ := divide a 0
      refine ⟨b,coeff_injective ?_⟩
      funext γ
      rw [coeff_mul]
      split
      next le =>
        rw [hb,show γ - step 0 + step 0 = γ by ext i; exact Nat.sub_add_cancel (le i)]
      next hn =>
        have eq : γ 0 = 0 := Nat.eq_zero_of_not_pos (mt step_le.mpr hn)
        have E := slice_coeff a (Fin.tail γ)
        rw [pad,← eq,Fin.cons_self_tail,h,map_zero] at E
        exact E.symm
    · rintro ⟨b,rfl⟩
      have hz : slice n (coordinateGerm 0) = 0 := by
        apply Subtype.ext
        rw [slice_val _ (fun z => z 0) rfl]
        simp only [embed,Fin.cons_zero]
        rfl
      rw [map_mul,hz,mul_zero]


/-- Differentiate a convergent germ, keeping the coefficient formula and
a representative for comparison with the operator action. -/
lemma derivative_exists (j : Fin n) (a : Rn n) :
    ∃ b : Rn n, (∀ α, coeff n b α = coeff n a (α + step j) * ((α j : ℂ) + 1)) ∧
      ∀ f : Cn n → ℂ, (f : Filter.Germ (𝓝 (0 : Cn n)) ℂ) = a.val →
        b.val = (coordinateDeriv j f : Filter.Germ (𝓝 (0 : Cn n)) ℂ) := by
  obtain ⟨f,e,H⟩ := rep a
  obtain ⟨r,hr⟩ := localSeries H
  have S := (Power.base hr).step j
  let b : Rn n := ⟨_,coordinateDeriv j f,⟨_,discOpen r,discZero r,S.holo⟩,rfl⟩
  refine ⟨b,?_,?_⟩
  · let c := fun α => coeff n a (α + step j) * ((α j : ℂ) + 1)
    suffices h : Represents b c from congrFun ((rep _).unique h)
    refine ⟨coordinateDeriv j f,rfl,((discOpen r).eventually_mem (discZero r)).mono fun z hz => ?_⟩
    have term (α : MultiIndex n) :
        coordinateDeriv j (fun w => coeff n a α * multiPow (w - 0) α) z =
        coeff n a α * α j * multiPow z (α - step j) := by
      rw [← Power.jet_zero,Power.jet_step,Power.jet,Finset.prod_mul_distrib,← mul_assoc]
      have E : Function.update (0 : MultiIndex n) j ((0 : MultiIndex n) j + 1) = step j := by
        ext i
        simp [step, Function.update_apply]
      rw [E]
      have eq : ∏ i, ((α i).descFactorial (step j i) : ℂ) = α j := by
        rw [Finset.prod_eq_single j]
        · simp [step]
        · intro i _ ne
          simp [step,ne]
        · simp
      simp [eq,multiPow]
    apply ((step_inj j).hasSum_iff ?_).mpr (S.sum z hz) |>.congr_fun
    · intro β
      have sub : β + step j - step j = β := by ext; simp
      simp only [Function.comp_apply,term,sub,c,Pi.add_apply,step,ite_true,Nat.cast_add,Nat.cast_one]
    · intro β h
      have zero : β j = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro pos
        exact h ⟨β - step j,by ext i; exact Nat.sub_add_cancel (step_le.mpr pos i)⟩
      rw [term,zero]; simp
  · intro g hg
    have ev := Germ.coe_eq.mp (e.trans hg.symm)
    apply Germ.coe_eq.mpr
    filter_upwards [eventually_eventually_nhds.mpr ev] with z hz
    unfold coordinateDeriv
    apply Filter.EventuallyEq.deriv_eq
    have ht : Tendsto (fun w => Function.update z j w) (𝓝 (z j)) (𝓝 z) := by
      simpa using (show Continuous (fun w : ℂ => Function.update z j w) from continuous_const.update j continuous_id).tendsto (z j)
    exact ht.eventually hz

def partialGerm (j : Fin n) (a : Rn n) := (derivative_exists j a).choose

lemma partial_coeff (j : Fin n) (a : Rn n) (α : MultiIndex n) :
    coeff n (partialGerm j a) α = coeff n a (α + step j) * ((α j : ℂ) + 1) :=
  (derivative_exists j a).choose_spec.1 α

lemma restrict_partial (j : Fin n) (a : Rn (n+1)) :
    slice n (partialGerm j.succ a) = partialGerm j (slice n a) := by
  apply coeff_injective
  funext α
  have e : pad (α + step j) = pad α + step j.succ := by
    ext i
    cases i using Fin.cases <;> simp [pad,step,Ne.symm (Fin.succ_ne_zero j)]
  rw [slice_coeff,partial_coeff,partial_coeff,slice_coeff,e]
  simp [pad]

lemma partial_zero (j : Fin n) (a : Rn n) :
    partialGerm j a = 0 ↔ ∀ α : MultiIndex n, 0 < α j → coeff n a α = 0 := by
  constructor
  · intro h α pos
    have e := partial_coeff j a (α - step j)
    rw [h,map_zero,Pi.zero_apply,show α - step j + step j = α by
      ext i; exact Nat.sub_add_cancel (step_le.mpr pos i)] at e
    exact (mul_eq_zero.mp e.symm).resolve_right (by norm_cast)
  · intro h
    apply coeff_injective
    funext α
    rw [partial_coeff,h _ (by simp [step]),zero_mul,map_zero,Pi.zero_apply]

/-- Integration in one variable preserves the simultaneous kernel of all
previous tangential derivatives. This also works in the last cone step. -/
lemma primitive (j : Fin n) (a : Rn n) : ∃ b : Rn n, partialGerm j b = a ∧
    ∀ i, i ≠ j → partialGerm i a = 0 → partialGerm i b = 0 := by
  obtain ⟨_,_,F⟩ := rep a
  obtain ⟨r,H⟩ := localSeries F
  obtain ⟨s,hs,_⟩ := Power.inside (discZero r)
  let c := fun α : MultiIndex n => coeff n a (α - step j) / (α j : ℂ)
  have eq (α : MultiIndex n) : c (α + step j) = coeff n a α / ((α j : ℂ) + 1) := by
    unfold c
    rw [show α + step j - step j = α by ext; simp]
    simp [step]
  have sum : Summable (fun α => ‖c α‖ * radiusPow s α) := by
    refine ((step_inj j).summable_iff ?_).mp ?_
    · intro β h
      have zero : β j = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro pos
        exact h ⟨β - step j,by ext i; exact Nat.sub_add_cancel (step_le.mpr pos i)⟩
      simp [c,zero]
    · apply Summable.of_nonneg_of_le _ _ ((H.1 s hs).mul_right (s.val j))
      · intro α
        exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (s.property i).le _)
      intro α
      have A : radiusPow s (α + step j) = radiusPow s α * s.val j := by
        have B : radiusPow s (step j) = s.val j := by simp [radiusPow,step]
        exact (show radiusPow s (α + step j) = radiusPow s α * radiusPow s (step j) by
          simp [radiusPow,pow_add,Finset.prod_mul_distrib]).trans (congrArg (radiusPow s α * ·) B)
      simp only [Function.comp_apply,eq,A,norm_div,mul_assoc]
      apply mul_le_mul_of_nonneg_right
      · apply div_le_self (norm_nonneg _)
        rw [← Nat.cast_one (R := ℂ),← Nat.cast_add,Complex.norm_natCast]
        simp
      · exact mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (s.property i).le _) (s.property j).le
  obtain ⟨b,hb⟩ := realize sum
  refine ⟨b,coeff_injective ?_,?_⟩
  · funext α
    rw [partial_coeff,hb,eq,div_mul_cancel₀ _ (by norm_cast)]
  · intro i ne ha
    rw [partial_zero] at ha ⊢
    intro α pos
    rw [hb]
    unfold c
    rw [ha _ (by simpa [step,ne]),zero_div]

lemma horizontal (a : Rn n) (h : ∀ j, partialGerm j a = 0) :
    a.val = (fun _ : Cn n => germValue 0 a : Filter.Germ (𝓝 (0 : Cn n)) ℂ) := by
  obtain ⟨f,e,H⟩ := rep a
  rw [← e]
  apply Germ.coe_eq.mpr
  filter_upwards [H] with z hz
  have K := hasSum_single (f := fun α => coeff n a α * multiPow z α) 0 (by
    intro α ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    rw [(partial_zero i a).mp (h i) α (Nat.pos_of_ne_zero hi),zero_mul])
  simpa [multiPow,coeff_zero] using hz.unique K


def diff (j : Fin n) : Rn n →+ Rn n where
  toFun := partialGerm j
  map_zero' := by apply coeff_injective; ext; simp [partial_coeff]
  map_add' := by
    intro a b
    apply coeff_injective
    funext α
    simp [partial_coeff,add_mul]

lemma commute_diff (i j : Fin n) (a : Rn n) :
    diff i (diff j a) = diff j (diff i a) := by
  by_cases e : i = j
  · rw [e]
  apply coeff_injective
  funext α
  simp only [diff,AddMonoidHom.coe_mk,ZeroHom.coe_mk,partial_coeff]
  rw [add_right_comm α (step i) (step j)]
  simp [step,e,Ne.symm e,mul_right_comm]

lemma commute_normal (i : Fin n) (a : Rn (n+1)) :
    diff i.succ (a * coordinateGerm 0) = diff i.succ a * coordinateGerm 0 := by
  apply coeff_injective
  funext α
  change coeff _ (partialGerm _ _) _ = coeff _ (partialGerm _ _ * _) _
  rw [partial_coeff,coeff_mul,coeff_mul]
  have h : step 0 ≤ α + step i.succ ↔ step 0 ≤ α := by
    simp [step_le,step,Ne.symm (Fin.succ_ne_zero i)]
  rw [if_congr h rfl rfl]
  split
  next =>
    have E : α + step i.succ - step 0 = α - step 0 + step i.succ := by
      ext k
      cases k using Fin.cases <;> simp [step,Ne.symm (Fin.succ_ne_zero i)]
    rw [partial_coeff,E]
    simp [step]
  next => rw [zero_mul]

/-- Degree zero stays fixed when forming the dual of a Koszul cone.
The field V k denotes the term in degree k+1. -/
structure Column (n : ℕ) where
  V : ℕ → Type
  [ab : ∀ k, AddCommGroup (V k)]
  d₀ : Rn (n+1) →+ V 0
  d : ∀ k, V k →+ V (k+1)
  D : Fin n → ∀ k, V k →+ V k
  π : V 0 →+ Rn n

attribute [instance] Column.ab
namespace Column
variable (C : Column n)

structure Laws : Prop where
  sq₀ : ∀ x, C.d 0 (C.d₀ x) = 0
  sq : ∀ k x, C.d (k+1) (C.d k x) = 0
  comm₀ : ∀ i x, C.D i 0 (C.d₀ x) = C.d₀ (diff i.succ x)
  comm : ∀ i k x, C.D i (k+1) (C.d k x) = C.d k (C.D i k x)
  pair : ∀ i j k x, C.D i k (C.D j k x) = C.D j k (C.D i k x)
  res : ∀ i x, C.π (C.D i 0 x) = diff i (C.π x)
  kills : ∀ x, C.π (C.d₀ x) = 0

structure Computes (s : List (Fin n)) : Prop extends C.Laws where
  inject : ∀ x, C.d₀ x = 0 → x = 0
  kernel : ∀ x, C.d 0 x = 0 → C.π x = 0 → ∃ y, C.d₀ y = x
  image : ∀ x, C.d 0 x = 0 → ∀ i ∈ s, diff i (C.π x) = 0
  lift : ∀ a, (∀ i ∈ s, diff i a = 0) → ∃ x, C.d 0 x = 0 ∧ C.π x = a
  exact : ∀ k x, C.d (k+1) x = 0 → ∃ y, C.d k y = x

def start (n : ℕ) : Column n where
  V
    | 0 => Rn (n+1)
    | _+1 => Fin 0 → ℂ
  ab
    | 0 => inferInstanceAs (AddCommGroup (Rn (n+1)))
    | _+1 => inferInstanceAs (AddCommGroup (Fin 0 → ℂ))
  d₀ := AddMonoidHom.mulRight (coordinateGerm (0 : Fin (n+1)))
  d _ := 0
  D i
    | 0 => diff i.succ
    | _+1 => 0
  π := (slice n).toAddMonoidHom

def cone (j : Fin n) : Column n where
  V
    | 0 => C.V 0 × Rn (n+1)
    | k+1 => C.V (k+1) × C.V k
  ab
    | 0 => inferInstanceAs (AddCommGroup (C.V 0 × Rn (n+1)))
    | k+1 => inferInstanceAs (AddCommGroup (C.V (k+1) × C.V k))
  d₀ := C.d₀.prod (diff j.succ)
  d
    | 0 => ((C.d 0).comp (AddMonoidHom.fst _ _)).prod
        (((C.D j 0).comp (AddMonoidHom.fst _ _)) - C.d₀.comp (AddMonoidHom.snd _ _))
    | k+1 => ((C.d (k+1)).comp (AddMonoidHom.fst _ _)).prod
        (((C.D j (k+1)).comp (AddMonoidHom.fst _ _)) - (C.d k).comp (AddMonoidHom.snd _ _))
  D i
    | 0 => (C.D i 0).prodMap (diff i.succ)
    | k+1 => (C.D i (k+1)).prodMap (C.D i k)
  π := C.π.comp (AddMonoidHom.fst _ _)

lemma start_computes (n : ℕ) : (start n).Computes [] := by
  obtain ⟨inj,r,_,hr,hker⟩ := normalExact n
  have E : r = slice n := by
    apply RingHom.ext
    intro a
    obtain ⟨f,e,_⟩ := rep a
    exact Subtype.ext ((hr a f e).trans (slice_val a f e).symm)
  subst r
  constructor
  · constructor
    · intro x; rfl
    · intro k x; rfl
    · exact commute_normal
    · intro i k x; exact map_zero ((start n).D i (k+1))
    · intro i j k
      cases k with
      | zero => exact commute_diff i.succ j.succ
      | succ k => intro x; rfl
    · exact restrict_partial
    · intro x; exact (hker _).mpr ⟨x,rfl⟩
  · intro x h
    exact inj (h.trans (map_zero (start n).d₀).symm)
  · intro x _ h
    obtain ⟨y,hy⟩ := (hker x).mp h
    exact ⟨y,hy.symm⟩
  · simp
  · intro a _
    obtain ⟨x,hx⟩ := onto n a
    exact ⟨x,rfl,hx⟩
  · intro k x _
    exact ⟨0,show (0 : Fin 0 → ℂ) = x from Subsingleton.elim _ _⟩

lemma laws_cone (j : Fin n) (h : C.Laws) : (C.cone j).Laws := by
  constructor
  · intro x
    exact Prod.ext (h.sq₀ x) (sub_eq_zero.mpr (h.comm₀ j x))
  · rintro (_|k) ⟨x,y⟩
    · refine Prod.ext (h.sq 0 x) (sub_eq_zero.mpr ?_)
      change C.D j 1 (C.d 0 x) = C.d 0 (C.D j 0 x - C.d₀ y)
      rw [h.comm,map_sub,h.sq₀,sub_zero]
    · refine Prod.ext (h.sq (k+1) x) (sub_eq_zero.mpr ?_)
      change C.D j (k+2) (C.d (k+1) x) = C.d (k+1) (C.D j (k+1) x - C.d k y)
      rw [h.comm,map_sub,h.sq,sub_zero]
  · intro i x
    exact Prod.ext (h.comm₀ i x) (commute_diff i.succ j.succ x)
  · rintro i (_|k) ⟨x,y⟩
    · refine Prod.ext (h.comm i 0 x) ?_
      change C.D i 0 (C.D j 0 x - C.d₀ y) = C.D j 0 (C.D i 0 x) - C.d₀ (diff i.succ y)
      rw [map_sub,h.pair,h.comm₀]
    · refine Prod.ext (h.comm i (k+1) x) ?_
      change C.D i (k+1) (C.D j (k+1) x - C.d k y) =
        C.D j (k+1) (C.D i (k+1) x) - C.d k (C.D i k y)
      rw [map_sub,h.pair,h.comm]
  · rintro i l (_|k) ⟨x,y⟩
    · exact Prod.ext (h.pair i l 0 x) (commute_diff i.succ l.succ y)
    · exact Prod.ext (h.pair i l (k+1) x) (h.pair i l k y)
  · rintro i ⟨x,y⟩
    exact h.res i x
  · exact h.kills

lemma computes_cone {s : List (Fin n)} (j : Fin n) (fresh : j ∉ s)
    (h : C.Computes s) : (C.cone j).Computes (s ++ [j]) := by
  refine ⟨laws_cone C j h.toLaws,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact h.inject x (congrArg Prod.fst hx)
  · rintro ⟨x,y⟩ eq hx
    have dx : C.d 0 x = 0 := congrArg Prod.fst eq
    have dy : C.D j 0 x = C.d₀ y := sub_eq_zero.mp (congrArg Prod.snd eq)
    obtain ⟨a,ha⟩ := h.kernel x dx hx
    refine ⟨a,Prod.ext ha (sub_eq_zero.mp (h.inject _ ?_))⟩
    change C.d₀ (diff j.succ a - y) = 0
    rw [map_sub,← h.comm₀,ha,dy,sub_self]
  · rintro ⟨x,y⟩ eq i hi
    have dx : C.d 0 x = 0 := congrArg Prod.fst eq
    have dy : C.D j 0 x = C.d₀ y := sub_eq_zero.mp (congrArg Prod.snd eq)
    rcases List.mem_append.mp hi with hi|hi
    · exact h.image x dx i hi
    · obtain rfl := List.mem_singleton.mp hi
      exact (h.res _ _).symm.trans ((congrArg C.π dy).trans (h.kills y))
  · intro a ha
    obtain ⟨x,dx,hx⟩ := h.lift a fun i hi => ha i (List.mem_append_left _ hi)
    obtain ⟨y,hy⟩ := h.kernel (C.D j 0 x)
      (by rw [← h.comm,dx,map_zero]) (by rw [h.res,hx]; exact ha j (by simp))
    exact ⟨(x,y),Prod.ext dx (sub_eq_zero.mpr hy.symm),hx⟩
  · rintro k ⟨x,y⟩ eq
    have dx : C.d (k+1) x = 0 := congrArg Prod.fst eq
    have dy : C.D j (k+1) x = C.d k y := sub_eq_zero.mp (congrArg Prod.snd eq)
    obtain ⟨u,hu⟩ := h.exact k x dx
    have closed : C.d k (C.D j k u - y) = 0 := by rw [map_sub,← h.comm,hu,dy,sub_self]
    cases k with
    | succ k =>
      obtain ⟨v,hv⟩ := h.exact k _ closed
      refine ⟨(u,v),Prod.ext hu ?_⟩
      change C.D j (k+1) u - C.d k v = y
      rw [hv,sub_sub_cancel]
    | zero =>
      obtain ⟨a,ha,hi⟩ := primitive j (C.π (C.D j 0 u - y))
      obtain ⟨w,dw,hw⟩ := h.lift a fun i mem =>
        hi i (by rintro rfl; contradiction) (h.image _ closed i mem)
      obtain ⟨v,hv⟩ := h.kernel (C.D j 0 (u - w) - y)
        (by rw [map_sub,← h.comm,map_sub,hu,dw,sub_zero,dy,sub_self])
        (by rw [map_sub (C.D j 0),sub_right_comm,map_sub,h.res,hw]; exact sub_eq_zero.mpr ha.symm)
      refine ⟨(u-w,v),Prod.ext (show C.d 0 (u-w) = x by rw [map_sub,hu,dw,sub_zero]) ?_⟩
      change C.D j 0 (u-w) - C.d₀ v = y
      rw [hv,sub_sub_cancel]

def koszul (s : List (Fin n)) := s.foldl cone (start n)

theorem computes (s : List (Fin n)) (hs : s.Nodup) : (koszul s).Computes s := by
  induction s using List.reverseRecOn with
  | nil => exact start_computes n
  | append_singleton s i ih =>
    rw [List.nodup_append] at hs
    unfold koszul
    rw [List.foldl_append]
    exact computes_cone _ i (fun h => hs.2.2 i h i (by simp) rfl) (ih hs.1)


abbrev full (n : ℕ) := koszul (List.finRange n)

theorem full_computes (n : ℕ) : (full n).Computes (List.finRange n) :=
  computes _ (List.nodup_finRange n)

/-- Evaluation of the restricted normal component identifies the sole
surviving group with ℂ. The statements are on cocycles before quotient. -/
theorem degree_one (n : ℕ) :
    let K := full n
    (∀ x, K.d 0 x = 0 → (germValue 0 (K.π x) = 0 ↔ ∃ y, K.d₀ y = x)) ∧
    (∀ c : ℂ, ∃ x, K.d 0 x = 0 ∧ germValue 0 (K.π x) = c) := by
  let K := full n
  have h := full_computes n
  constructor
  · intro x dx
    constructor
    · intro e
      apply h.kernel x dx
      apply Subtype.ext
      have t := horizontal (K.π x) (fun j => h.image x dx j (List.mem_finRange j))
      change germValue 0 (K.π x) = 0 at e
      rw [e] at t
      exact t
    · rintro ⟨y,rfl⟩
      rw [h.kills,map_zero]
  · intro c
    let f : Cn n → ℂ := fun _ => c
    let a : Rn n := ⟨_,f,⟨Set.univ,isOpen_univ,trivial,
      (holomorphicIff isOpen_univ).mpr (by unfold f; fun_prop)⟩,rfl⟩
    have ha (j : Fin n) : diff j a = 0 := by
      apply Subtype.ext
      change (partialGerm j a).val = _
      unfold partialGerm
      rw [(derivative_exists j a).choose_spec.2 f rfl]
      have zero : coordinateDeriv j f = 0 := by ext; simp [coordinateDeriv,f]
      rw [zero]
      rfl
    obtain ⟨x,dx,hx⟩ := h.lift a (fun i _ => ha i)
    refine ⟨x,dx,?_⟩
    rw [hx]
    rfl

end Column

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SolutionSpec

section
variable {B : Type*} [Category* B] [Abelian B]

lemma single_map (K : CochainComplex B ℕ) (A : B)
    (e : A ≅ K.homology 1) (zero : K.d 0 1 = 0)
    (h : ∀ i, i ≠ 1 → K.ExactAt i) :
    ∃ b : (single B up 1).obj A ⟶ K, QuasiIso b := by
  let g := e ≪≫ (K.isoHomologyπ 0 1 (by simp) zero).symm
  let b := mkHomFromSingle (K := K) (j := 1) (g.hom ≫ K.iCycles 1)
    (by intro i _; rw [Category.assoc,iCycles_d,comp_zero])
  refine ⟨b, (quasiIso_iff _).mpr ?_⟩
  intro i
  by_cases hi : i = 1
  · subst i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have eq : cyclesMap b 1 = (singleObjCyclesSelfIso up 1 A).hom ≫ g.hom := by
      apply (cancel_mono (K.iCycles 1)).mp
      rw [cyclesMap_i,singleObjCyclesSelfIso_hom]
      simp only [b,mkHomFromSingle_f,Category.assoc]
    have E : homologyMap b 1 = (singleObjHomologySelfIso up 1 A).hom ≫ e.hom := by
      apply (cancel_epi (((single B up 1).obj A).homologyπ 1)).mp
      rw [homologyπ_naturality,eq]
      simp [g,singleObjCyclesSelfIso_hom]
    rw [E]
    infer_instance
  · exact (quasiIsoAt_iff_exactAt b i (exactAt_single_obj up 1 A i hi)).mpr (h i hi)

/-- Good truncation gives actual chain maps realizing the shift. -/
lemma shifted (K : CochainComplex B ℕ) (A : B)
    (e : A ≅ K.homology 1) (h : ∀ i, i ≠ 1 → K.ExactAt i) :
    ∃ (L : CochainComplex B ℕ) (a : K ⟶ L) (b : (single B up 1).obj A ⟶ L),
      QuasiIso a ∧ QuasiIso b := by
  let t : ComplexShape.Embedding up up := ComplexShape.embeddingUp'Add (1 : ℕ) 1
  let : t.IsTruncGE := inferInstanceAs (ComplexShape.embeddingUp'Add (1 : ℕ) 1).IsTruncGE
  have q : QuasiIso (K.πTruncGE t) := by
    rw [quasiIso_πTruncGE_iff_isSupported]
    exact ⟨fun i hi => h i (fun eq => hi 0 eq.symm)⟩
  have z := (K.truncGE t).isZero_X_of_isStrictlySupported t 0
    (by intro i; change i + 1 ≠ 0; omega)
  obtain ⟨b,hb⟩ := single_map (K.truncGE t) A
    (e ≪≫ asIso (homologyMap (K.πTruncGE t) 1)) (z.eq_of_src _ _)
    (fun i hi => (exactAt_iff_of_quasiIsoAt (K.πTruncGE t) i).mp (h i hi))
  exact ⟨_,_,b,q,hb⟩

end

open TopologicalSpace FourVolumes.AN05 SheafSpec AnalyticSpec OperatorSpec JetSpec
attribute [local instance] SolutionSpec.vecFiltered
set_option synthInstance.maxHeartbeats 50000

/-- Remaining comparison at the level of ordinary internal Hom. -/
def ordinaryCalculation : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {n : ℕ} (e : coordinateChart A (n+1)) (U : Opens X), U ≤ chartDomain e →
    ∀ (z : Scalars O.ring U) (Z : filtration O U 0) (P : Fin n → filtration O U 1),
      (∀ x : U, O.eval U z x = e.val x.val 0) →
      (∀ x : U, Z.val.val x = AddMonoid.End.mulLeft
        (TopCat.Presheaf.germ O.ring.obj U x.val x.property z)) →
      (∀ j, ∃ a : Coefficients O (n+1) 1 U, Normal O e (P j).val.val a ∧
        ∀ α, a α = if α.val = Pi.single j.succ 1 then 1 else 0) →
      ∀ T : Target O, ∃ Q : Resolution (quotient O U Z P),
        let K := ordinary (scalarsOn T.scalars U) Q.P
          ((restrictModules (operatorSheaf O) U).obj T.obj)
        Nonempty (supported e U ≅ K.homology 1) ∧ ∀ i, i ≠ 1 → K.ExactAt i

lemma transfer {B : Type*} [Category* B] [Abelian B]
    {D O K : CochainComplex B ℕ} {A : B} (a : D ⟶ K) (b : O ⟶ K)
    [ha : QuasiIso a] [hb : QuasiIso b]
    (e : A ≅ O.homology 1) (h : ∀ i, i ≠ 1 → O.ExactAt i) :
    ∃ (L : CochainComplex B ℕ) (p : D ⟶ L) (q : (single B up 1).obj A ⟶ L),
      QuasiIso p ∧ QuasiIso q := by
  refine shifted _ _ (e ≪≫ asIso (homologyMap b 1) ≪≫ (asIso (homologyMap a 1)).symm) ?_
  intro i hi
  rw [exactAt_iff_of_quasiIsoAt a i,← exactAt_iff_of_quasiIsoAt b i]
  exact h i hi

theorem via_ordinary (cmp : SolutionSpec.comparison.{u}) (ordinaryProof : ordinaryCalculation.{u}) :
    expected.{u} := by
  intro X A O n e U h z Z P hz hZ hP T I
  obtain ⟨Q,⟨f⟩,ex⟩ := ordinaryProof O e U h z Z P hz hZ hP T
  obtain ⟨inst,a,b,ha,hb,_,_⟩ := cmp (scalarsOn T.scalars U) Q I
  exact transfer a b (ha := ha) (hb := hb) f ex


lemma derivative_translate (j : Fin n) (g : Cn n → ℂ) (a w : Cn n) :
    coordinateDeriv j (fun z => g (z + a)) w = coordinateDeriv j g (w+a) := by
  have e (t : ℂ) : Function.update w j t + a = Function.update (w+a) j (t + a j) := by
    funext i
    by_cases h : i = j <;> simp [h]
  unfold coordinateDeriv
  simp_rw [e]
  exact deriv_comp_add_const (fun t => g (Function.update (w+a) j t)) (a j) (w j)

section
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  (e : coordinateChart A n) {U : Opens X} (h : U ≤ chartDomain e)
open TopCat.Presheaf

lemma chart_partial (i : Fin n) (P : filtration O U 1)
    (hp : ∃ a : Coefficients O n 1 U, Normal O e P.val.val a ∧
        ∀ α, a α = if α.val = Pi.single i 1 then 1 else 0)
    (x : U) (b : OperatorSpec.Germ O x.val) :
    Jets.E O e x.val (h x.property) (P.val.val x b) =
      diff i (Jets.E O e x.val (h x.property) b) := by
  obtain ⟨a,ha,H⟩ := hp
  obtain ⟨V,hV,hx,s,rfl⟩ := exists_le_germ_eq O.ring.obj b x.property
  let j : V ⟶ U := homOfLE hV
  obtain ⟨t,ht,F⟩ := ha j s
  have eq := ht ⟨x.val,hx⟩
  change P.val.val x (germ O.ring.obj V x.val hx s) = _ at eq
  rw [eq]
  obtain ⟨g,hg⟩ := Jets.localRep O e s x.val hx (h x.property)
  have ht' : ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ V, O.eval V t ⟨y,hy⟩ = coordinateDeriv i g (e.val y) := by
    filter_upwards [eventually_eventually_nhds.mpr hg] with y hy
    intro m
    let β : Indices n 1 := ⟨Pi.single i 1,by
      simp [GermSpec.below,Pi.single_apply]
      intro k
      split <;> decide⟩
    rw [F ⟨y,m⟩ g hy,Finset.sum_eq_single β]
    · rw [H,ite_eq_left rfl,map_one,Pi.one_apply,one_mul]
      rw [show β.val = step i by ext k; simp [β,step,Pi.single_apply,eq_comm]]
      exact congrFun (Jets.oneStep i g) _
    · intro γ _ ne
      rw [H,ite_eq_right (fun eq => ne (Subtype.ext eq)),map_zero,Pi.zero_apply,zero_mul]
    · simp
  have E := (chartGerms O e x.val (h x.property)).2.2.choose_spec
  apply Subtype.ext
  refine (E V hx t _ ht').trans ?_
  refine Eq.trans ?_ ((derivative_exists i _).choose_spec.2 _ (E V hx s g hg).symm).symm
  exact Filter.Germ.coe_eq.mpr (Eventually.of_forall fun w => (derivative_translate i g _ w).symm)

lemma chart_normal (i : Fin n) (z : Scalars O.ring U)
    (hz : ∀ x : U, O.eval U z x = e.val x.val i)
    (x : U) (hx : e.val x.val i = 0) :
    Jets.E O e x.val (h x.property) (germ O.ring.obj U x.val x.property z) = coordinateGerm i := by
  apply Subtype.ext
  refine ((chartGerms O e x.val (h x.property)).2.2.choose_spec U x.property z
    (fun w => w i) (Eventually.of_forall fun y hy => hz ⟨y,hy⟩)).trans ?_
  exact Filter.Germ.coe_eq.mpr (Eventually.of_forall fun w => by simp [hx])

end

section
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  (e : coordinateChart A (n+1)) {U : Opens X} (h : U ≤ chartDomain e)
  (z : Scalars O.ring U) (Z : filtration O U 0)
  (hz : ∀ x : U, O.eval U z x = e.val x.val 0)
  (hZ : ∀ x : U, Z.val.val x = AddMonoid.End.mulLeft
        (TopCat.Presheaf.germ O.ring.obj U x.val x.property z))

def restrictGerm (x : U) : OperatorSpec.Germ O x.val →+* Rn n :=
  (slice n).comp (Jets.E O e x.val (h x.property)).toRingHom

include hz hZ in
lemma normal_at (x : U) (hx : e.val x.val 0 = 0) :
    Function.Injective (Z.val.val x) ∧ Function.Surjective (restrictGerm O e h x) ∧
    ∀ a, restrictGerm O e h x a = 0 ↔ ∃ b, Z.val.val x b = a := by
  let E := Jets.E O e x.val (h x.property)
  have mul (b : OperatorSpec.Germ O x.val) :
      E (Z.val.val x b) = E b * coordinateGerm 0 := by
    rw [hZ]
    change E (TopCat.Presheaf.germ O.ring.obj U x.val x.property z * b) = _
    rw [map_mul,mul_comm]
    rw [show E _ = coordinateGerm 0 from chart_normal O e h 0 z hz x hx]
  have k := Column.start_computes n
  refine ⟨?_, (onto n).comp E.surjective,?_⟩
  · intro a b eq
    apply E.injective
    apply (normalExact n).1
    exact (mul a).symm.trans ((congrArg E eq).trans (mul b))
  · intro a
    constructor
    · intro ha
      obtain ⟨b,hb⟩ := k.kernel (E a) rfl ha
      refine ⟨E.symm b,E.injective ?_⟩
      rw [mul,E.apply_symm_apply]
      exact hb
    · rintro ⟨b,rfl⟩
      change slice n (E (Z.val.val x b)) = 0
      rw [mul]
      exact k.kills (E b)

include h hz hZ in
lemma normal_away (x : U) (hx : e.val x.val 0 ≠ 0) :
    Function.Bijective (Z.val.val x) := by
  let E := Jets.E O e x.val (h x.property)
  let g := TopCat.Presheaf.germ O.ring.obj U x.val x.property z
  have unit : IsUnit (E g) := (germUnit _).mpr (by
    exact fun eq => hx (((Jets.evalG O e z x.val x.property (h x.property)).trans (hz x)).symm.trans eq))
  have u : IsUnit g := by simpa using unit.map E.symm
  rw [hZ]
  exact Units.mulLeft_bijective u.unit

lemma tangential_at (i : Fin n) (P : filtration O U 1)
    (hp : ∃ a : Coefficients O (n+1) 1 U, Normal O e P.val.val a ∧
        ∀ α, a α = if α.val = Pi.single i.succ 1 then 1 else 0)
    (x : U) (b : OperatorSpec.Germ O x.val) :
    restrictGerm O e h x (P.val.val x b) = diff i (restrictGerm O e h x b) := by
  change slice n (Jets.E O e x.val (h x.property) (P.val.val x b)) = _
  rw [chart_partial O e h i.succ P hp]
  exact restrict_partial i _

end
end JointExpansions.AN19.DivisorSol

namespace JointExpansions.AN19.DivisorSol
open CategoryTheory CategoryTheory.Limits TopologicalSpace FourVolumes.AN05
open SolutionSpec SheafSpec
open ZeroObject
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
universe v w

/-- Unaugmented Koszul data with distinguished term in degree zero.
The right actions are carried along to allow adjoining generators. -/
structure Rows {B : Type v} [Category.{w} B] (T : B) (J : Type u) where
  pos : ℕ → B
  act : J → ∀ k, pos k ⟶ pos k
  first : pos 0 ⟶ T
  higher : ∀ k, pos (k+1) ⟶ pos k

namespace Rows
variable {B : Type v} [Category.{w} B] [Abelian B] {T : B} {J : Type*}
  (r : J → (T ⟶ T)) (C : Rows T J)

def X : ℕ → B
  | 0 => T
  | k+1 => C.pos k

def d : ∀ k, C.X (k+1) ⟶ C.X k
  | 0 => C.first
  | k+1 => C.higher k

def action (j : J) : ∀ k, C.X k ⟶ C.X k
  | 0 => r j
  | k+1 => C.act j k

def empty (T : B) (J : Type u) : Rows T J where
  pos _ := 0
  act _ _ := 0
  first := 0
  higher _ := 0

def step (j : J) : Rows T J where
  pos k := C.pos k ⊞ C.X k
  act i k := biprod.map (C.act i k) (C.action r i k)
  first := biprod.desc C.first (r j)
  higher k := biprod.lift (biprod.desc (C.higher k) (C.act j k))
    (biprod.desc 0 (-C.d k))

def build (r : J → (T ⟶ T)) (s : List J) := s.foldl (step r) (empty T J)

lemma presentation (s : List J) {N : B} (p : T ⟶ N) :
    (build r s).first ≫ p = 0 ↔ ∀ j ∈ s, r j ≫ p = 0 := by
  induction s using List.reverseRecOn with
  | nil => simp [build,empty]
  | append_singleton s j ih =>
    have eq : build r (s ++ [j]) = step r (build r s) j := by simp [build]
    rw [eq]
    constructor
    · intro h i hi
      rcases List.mem_append.mp hi with hi|hi
      · apply ih.mp _ i hi
        simpa [step] using congrArg (biprod.inl ≫ ·) h
      · obtain rfl := List.mem_singleton.mp hi
        simpa [step] using congrArg (biprod.inr ≫ ·) h
    · intro h
      apply biprod.hom_ext'
      · simpa [step] using ih.mpr (fun i hi => h i (List.mem_append_left _ hi))
      · simpa [step] using h j (by simp)

lemma bounded (s : List J) : ∀ k, s.length ≤ k → IsZero ((build r s).pos k) := by
  induction s using List.reverseRecOn with
  | nil => exact fun _ _ => isZero_zero _
  | append_singleton s j ih =>
    intro k hk
    simp only [List.length_append,List.length_singleton] at hk
    have eq : build r (s ++ [j]) = step r (build r s) j := by simp [build]
    rw [eq]
    cases k with
    | zero => omega
    | succ k => exact (biprod_isZero_iff _ _).mpr ⟨ih _ (by omega), ih k (by omega)⟩

end Rows

namespace Rows
variable {Y : TopCat.{u}} {R : Rings Y}
open SheafOfModules

def IsFiniteFree (M : Modules R) : Prop :=
  ∃ ι : Type u, Finite ι ∧ Nonempty (M ≅ free ι)

lemma freeBase : IsFiniteFree (unit R) :=
  ⟨PUnit, inferInstance, ⟨(coproductUniqueIso (fun _ : PUnit.{u+1} => unit R)).symm⟩⟩

lemma freeZero : IsFiniteFree (0 : Modules R) := by
  have h : IsZero (free (R := R) PEmpty.{u+1}) := by
    rw [IsZero.iff_id_eq_zero]
    apply Sigma.hom_ext
    intro i
    exact i.elim
  exact ⟨_,inferInstance,⟨(isZero_zero _).iso h⟩⟩

lemma freePair {M N : Modules R} (m : IsFiniteFree M) (n : IsFiniteFree N) :
    IsFiniteFree (M ⊞ N) := by
  obtain ⟨I,hI,⟨e⟩⟩ := m
  obtain ⟨J,hJ,⟨f⟩⟩ := n
  exact ⟨I ⊕ J,inferInstance,⟨biprod.mapIso e f ≪≫
    (BinaryBiproduct.isColimit _ _).coconePointUniqueUpToIso (coprodIsCoprod _ _) ≪≫
    freeSumIso I J⟩⟩

lemma freeRows {J : Type*} (r : J → (unit R ⟶ unit R)) (s : List J) :
    ∀ k, IsFiniteFree ((build r s).X k) := by
  induction s using List.reverseRecOn with
  | nil =>
    rintro (_|k)
    · exact freeBase
    · exact freeZero
  | append_singleton s j ih =>
    rw [show build r (s ++ [j]) = step r (build r s) j by simp [build]]
    rintro (_|k)
    · exact freeBase
    · exact freePair (ih (k+1)) (ih k)

end Rows

namespace Rows
variable {B : Type v} [Category.{w} B] [Abelian B] {T : B} {J : Type*}
  (F : B ⥤ AddCommGrpCat.{u}) [F.Additive]

lemma sum_apply {M N : AddCommGrpCat.{u}} (f g : M ⟶ N) (x : M) : (f+g) x = f x + g x := rfl
omit [Abelian B] [F.Additive] in
lemma map_apply {M N Q : B} (f : M ⟶ N) (g : N ⟶ Q) (x : F.obj M) :
    F.map g (F.map f x) = F.map (f ≫ g) x := by rw [F.map_comp]; rfl

def pair (M N : B) : F.obj (M ⊞ N) ≃+ (F.obj M × F.obj N) where
  toFun x := (F.map biprod.fst x,F.map biprod.snd x)
  invFun p := F.map biprod.inl p.1 + F.map biprod.inr p.2
  left_inv x := by
    change F.map biprod.inl (F.map biprod.fst x) + F.map biprod.inr (F.map biprod.snd x) = x
    rw [map_apply,map_apply,← sum_apply,← F.map_add,biprod.total,F.map_id]
    rfl
  right_inv p := by
    ext <;> simp [map_apply]
  map_add' x y := by simp

lemma desc {M N Q : B} (f : M ⟶ Q) (g : N ⟶ Q) (x : F.obj (M ⊞ N)) :
    F.map (biprod.desc f g) x =
    F.map f (F.map biprod.fst x) + F.map g (F.map biprod.snd x) := by
  rw [map_apply,map_apply,← sum_apply,← F.map_add]
  congr 3
  apply biprod.hom_ext' <;> simp

variable {D : Type u} [Ring D] {O : Filtered.Order D}
    (e : F.obj T ≃+ D) (r : J → (T ⟶ T)) (p : J → ℕ × D)

structure Models (C : Rows T J) (K : Filtered.Chain O) where
  b : ∀ k, F.obj (C.pos k) ≃+ (K.pos k).M
  action : ∀ i k x, b k (F.map (C.act i k) x) = (K.pos k).right (p i).2 (b k x)
  first : ∀ x, e (F.map C.first x) = K.first.f (b 0 x)
  higher : ∀ k x, b k (F.map (C.higher k) x) = (K.higher k).f (b (k+1) x)

def zeroModel (O : Filtered.Order D) : Models F e p (empty T J) (Filtered.start O) where
  b _ := {
    toFun := fun _ => 0
    invFun := fun _ => 0
    left_inv := by
      intro x
      have h : (𝟙 (F.obj (0 : B))) = 0 := by
        rw [← F.map_id,(isZero_zero _).eq_of_src (𝟙 (0 : B)) 0,F.map_zero]
      exact (congrArg (fun f : F.obj (0 : B) ⟶ F.obj (0 : B) => f x) h).symm
    right_inv := fun _ => (show (0 : Fin 0 → D) = _ from Subsingleton.elim _ _)
    map_add' := by intros; simp }
  action := by intros; rfl
  first := by intro x; change e (F.map 0 x) = 0; simp
  higher := by intros; rfl

variable {C : Rows T J} {K : Filtered.Chain O}
    (hr : ∀ i x, e (F.map (r i) x) = e x * (p i).2)
    (m : Models F e p C K)

def term (K : Filtered.Chain O) : ℕ → Filtered.Term O
  | 0 => Filtered.base O
  | k+1 => K.pos k

def boundary (K : Filtered.Chain O) : ∀ k, (K.pos k).M →ₗ[D] (term K k).M
  | 0 => K.first.f
  | k+1 => (K.higher k).f

def coord (m : Models F e p C K) : ∀ k, F.obj (C.X k) ≃+ (term K k).M
  | 0 => e
  | k+1 => m.b k

omit [Abelian B] [F.Additive] in
include m in
lemma coord_d (k : ℕ) (x : F.obj (C.pos k)) :
    coord F e p m k (F.map (C.d k) x) = boundary K k (m.b k x) := by
  cases k
  · exact m.first x
  · exact m.higher _ x

omit [Abelian B] [F.Additive] in
include m hr in
lemma coord_action (i : J) (k : ℕ) (x : F.obj (C.X k)) :
    coord F e p m k (F.map (C.action r i k) x) =
      (term K k).right (p i).2 (coord F e p m k x) := by
  cases k
  · exact hr i x
  · exact m.action i _ x

def nextCoord (m : Models F e p C K) (k : ℕ) :
    F.obj (C.pos k ⊞ C.X k) ≃+ (K.pos k).M × (term K k).M :=
  (pair F _ _).trans ((m.b k).prodCongr (coord F e p m k))

lemma neg_apply {M N : AddCommGrpCat.{u}} (f : M ⟶ N) (x : M) : (-f) x = -(f x) := rfl

include hr in
lemma nextAction (j i : J) (k : ℕ) (m : Models F e p C K)
    (x : F.obj (C.pos k ⊞ C.X k)) :
    nextCoord F e p m k (F.map ((C.step r j).act i k) x) =
      (((K.pos k).right (p i).2).prodMap ((term K k).right (p i).2)) (nextCoord F e p m k x) := by
  apply Prod.ext
  · change m.b k (F.map biprod.fst (F.map (biprod.map _ _) x)) =
      (K.pos k).right _ (m.b k (F.map biprod.fst x))
    rw [map_apply,biprod.map_fst,← map_apply,m.action]
  · change coord F e p m k (F.map biprod.snd (F.map (biprod.map _ _) x)) =
      (term K k).right _ (coord F e p m k (F.map biprod.snd x))
    rw [map_apply,biprod.map_snd,← map_apply,coord_action F e r p hr]

lemma nextHigher (j : J) (k : ℕ) (m : Models F e p C K)
    (x : F.obj (C.pos (k+1) ⊞ C.pos k)) :
    nextCoord F e p m k (F.map ((C.step r j).higher k) x) =
      (((K.higher k).f.coprod ((K.pos k).right (p j).2)).prod
        (LinearMap.coprod 0 (-(boundary K k)))) (nextCoord F e p m (k+1) x) := by
  apply Prod.ext
  · change m.b k (F.map biprod.fst (F.map ((C.step r j).higher k) x)) =
      (K.higher k).f (m.b (k+1) (F.map biprod.fst x)) +
        (K.pos k).right _ (m.b k (F.map biprod.snd x))
    erw [map_apply]
    simp only [step,biprod.lift_fst,desc,map_add,m.higher]
    exact congrArg (_ + ·) (m.action j k _)
  · change coord F e p m k (F.map biprod.snd (F.map ((C.step r j).higher k) x)) =
      0 + -(boundary K k (m.b k (F.map biprod.snd x)))
    erw [map_apply]
    simp only [step,biprod.lift_snd,desc,F.map_zero,F.map_neg,neg_apply]
    change coord F e p m k (0 + -F.map (C.d k) (F.map biprod.snd x)) = _
    rw [zero_add,map_neg,coord_d,zero_add]
    rfl

def extendModel (hr : ∀ i x, e (F.map (r i) x) = e x * (p i).2)
    (m : Models F e p C K) (j : J) :
    Models F e p (step r C j) (Filtered.extend K (p j)) where
  b
    | 0 => nextCoord F e p m 0
    | k+1 => nextCoord F e p m (k+1)
  action := by
    rintro i (_|k) x
    · exact nextAction F e r p hr j i 0 m x
    · exact nextAction F e r p hr j i (k+1) m x
  first := by
    intro x
    change e (F.map (biprod.desc C.first (r j)) x) =
      (show D from K.first.f (m.b 0 (F.map biprod.fst x))) + e (F.map biprod.snd x) * (p j).2
    erw [desc,map_add,m.first,hr]
    rfl
  higher := by
    rintro (_|k) x
    · exact nextHigher F e r p j 0 m x
    · exact nextHigher F e r p j (k+1) m x

include hr in
lemma models_build (O : Filtered.Order D) (s : List J) :
    Nonempty (Models F e p (build r s) (Filtered.chain O (s.map p))) := by
  induction s using List.reverseRecOn with
  | nil => exact ⟨zeroModel F e p O⟩
  | append_singleton s j ih =>
    simp only [build,Filtered.chain,List.map_append,List.foldl_append,List.map_singleton,
      List.foldl_cons,List.foldl_nil]
    exact ⟨extendModel F e r p hr ih.some j⟩

include m in
omit [Abelian B] [F.Additive] in
lemma mapped_exact {s : List (ℕ × D)} (hk : K = Filtered.chain O s)
    (h : Filtered.resolution O s) (k : ℕ) :
    ∀ x : F.obj (C.pos k), F.map (C.d k) x = 0 ↔
      ∃ y : F.obj (C.pos (k+1)), F.map (C.higher k) y = x := by
  obtain ⟨_,_,_,_,_,sq₀,sq,ex₀,ex,_⟩ := h
  have E : ∀ x, boundary K k x = 0 ↔ ∃ y, (K.higher k).f y = x := by
    subst K
    cases k with
    | zero =>
      intro x
      exact ⟨ex₀ x,by rintro ⟨y,rfl⟩; exact sq₀ y⟩
    | succ l =>
      intro x
      exact ⟨ex l x,by rintro ⟨y,rfl⟩; exact sq l y⟩
  intro x
  rw [← (coord F e p m k).injective.eq_iff, map_zero,coord_d,E]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨(m.b (k+1)).symm y,(m.b k).injective ?_⟩
    rw [m.higher,AddEquiv.apply_symm_apply,hy]
  · rintro ⟨y,rfl⟩
    exact ⟨_,(m.higher k y).symm⟩

end Rows

open Opposite TopCat.Presheaf
section
variable {X : TopCat.{u}} (R : Rings X) {U : Opens X}

abbrev stalkF (x : X) : Modules R ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.toSheaf R ⋙ TopCat.Sheaf.forget _ X ⋙ stalkFunctor _ x

abbrev im (V : Opens (subspace U)) := U.isOpenEmbedding.functor.obj V
lemma memIm (x : U) {V : Opens (subspace U)} (hx : x ∈ V) : x.val ∈ im V :=
  ⟨x,hx,rfl⟩

abbrev localRing (R : Rings X) (U : Opens X) :=
  (SheafOfModules.unit (ringOn R U)).val.presheaf

def germMap (x : U) :
    stalk (localRing R U) x ⟶ AddCommGrpCat.of ↥(stalk R.obj x.val) :=
  colimit.desc ((OpenNhds.inclusion (X := subspace U) x).op ⋙ localRing R U) {
    pt := AddCommGrpCat.of ↥(stalk R.obj x.val)
    ι := {
      app V := AddCommGrpCat.ofHom
        (germ R.obj (im V.unop.val) x.val (memIm x V.unop.property)).hom.toAddMonoidHom
      naturality := by
        intro V W i
        ext s
        exact germ_res_apply R.obj (U.isOpenEmbedding.functor.map
          (show W.unop.val ⟶ V.unop.val from i.unop)) x.val (memIm x W.unop.property) s } }

lemma germMap_apply (x : U) (V : Opens (subspace U)) (hx : x ∈ V) (s : Scalars R (im V)) :
    germMap R x (germ (localRing R U) V x hx s) =
      germ R.obj (im V) x.val (memIm x hx) s := by
  rw [← ConcreteCategory.comp_apply]
  unfold germMap germ
  rw [colimit.ι_desc]
  rfl

lemma shrink (x : U) (V : Opens X) (hx : x.val ∈ V) :
    ∃ W : Opens (subspace U), x ∈ W ∧ im W ≤ V := by
  refine ⟨(Opens.map U.inclusion').obj V,hx,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hy

lemma im_mono {V W : Opens (subspace U)} (h : im V ≤ im W) : V ≤ W := by
  intro x hx
  obtain ⟨y,hy,e⟩ := h (memIm x hx)
  have : y = x := Subtype.ext e
  exact this ▸ hy

lemma germMap_bij (x : U) : Function.Bijective (germMap R x) := by
  constructor
  · intro a b hab
    obtain ⟨V,hv,s,rfl⟩ := exists_germ_eq (localRing R U) a
    obtain ⟨W,hw,t,rfl⟩ := exists_germ_eq (localRing R U) b
    rw [germMap_apply,germMap_apply] at hab
    obtain ⟨A,ha,i,j,eq⟩ := germ_eq R.obj x.val _ _ _ _ hab
    obtain ⟨B,hb,k⟩ := shrink x A ha
    apply germ_ext _ B hb (homOfLE (im_mono (k.trans i.le))) (homOfLE (im_mono (k.trans j.le)))
    have E := congrArg (fun y => R.obj.map (homOfLE k).op y) eq
    simp only [← ConcreteCategory.comp_apply,← R.obj.map_comp] at E
    exact E
  · intro a
    obtain ⟨V,hv,s,rfl⟩ := exists_germ_eq R.obj a
    obtain ⟨W,hw,k⟩ := shrink x V hv
    refine ⟨germ (localRing R U) W x hw (R.obj.map (homOfLE k).op s),?_⟩
    rw [germMap_apply]
    exact germ_res_apply R.obj (homOfLE k) _ _ s

def unitEquiv (x : U) :
    (stalkF (ringOn R U) x).obj (SheafOfModules.unit _) ≃+ ↥(stalk R.obj x.val) :=
  AddEquiv.ofBijective (germMap R x).hom (germMap_bij R x)

lemma unit_right (x : U) (p : Scalars R U) (a) :
    unitEquiv R x ((stalkF (ringOn R U) x).map (right R U p) a) =
      unitEquiv R x a * germ R.obj U x.val x.property p := by
  obtain ⟨V,hv,s,rfl⟩ := exists_germ_eq (localRing R U) a
  let j : im V ⟶ U := homOfLE (by rintro _ ⟨y,_,rfl⟩; exact y.property)
  have eq := stalkFunctor_map_germ_apply V x hv ((PresheafOfModules.toPresheaf _).map (right R U p).val) s
  change _ = germ (localRing R U) V x hv ((show Scalars R (im V) from s) * R.obj.map j.op p) at eq
  refine (congrArg (germMap R x) eq).trans ?_
  refine (germMap_apply R x V hv _).trans ?_
  rw [map_mul,germ_res_apply]
  exact congrArg (· * germ R.obj U x.val x.property p) (germMap_apply R x V hv s).symm

end

section
variable {Y : TopCat.{u}} {R : Rings Y} {L M N : Modules R}

lemma stalk_detect (f : M ⟶ N) (h : ∀ x, (stalkF R x).map f = 0) : f = 0 := by
  apply (SheafOfModules.toSheaf R).map_injective
  rw [Functor.map_zero]
  let F := SheafOfModules.toSheaf R
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  ext t
  apply TopCat.Presheaf.section_ext (F.obj N) V.unop
  intro x hx
  have e := stalkFunctor_map_germ_apply V.unop x hx (F.map f).hom t
  have eq : (stalkFunctor _ x).map (F.map f).hom = 0 := h x
  rw [eq] at e
  exact e.symm.trans (map_zero _).symm

lemma stalk_exact (f : L ⟶ M) (g : M ⟶ N)
    (h : ∀ x (a : (stalkF R x).obj M), (stalkF R x).map g a = 0 ↔
      ∃ b, (stalkF R x).map f b = a) :
    ∃ z : f ≫ g = 0, (ShortComplex.mk f g z).Exact := by
  have z : f ≫ g = 0 := by
    apply stalk_detect
    intro x
    rw [Functor.map_comp]
    ext b
    exact (h x _).mpr ⟨b,rfl⟩
  refine ⟨z,?_⟩
  let := Solution.underlying_colimits R
  rw [← ShortComplex.exact_map_iff_of_faithful _ (SheafOfModules.toSheaf R),
    TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  rw [ShortComplex.ab_exact_iff]
  exact fun a ha => (h x a).mp ha

end

namespace Rows
variable {Y : TopCat.{u}} {R : Rings Y} {J : Type*}
    (r : J → (SheafOfModules.unit R ⟶ SheafOfModules.unit R))
    (s : List J)

def Good (C : Rows (SheafOfModules.unit R) J) : Prop :=
  ∀ k, ∃ z : C.d (k+1) ≫ C.d k = 0, (ShortComplex.mk _ _ z).Exact

def asComplex (C : Rows (SheafOfModules.unit R) J) (h : Good C) : ChainComplex (Modules R) ℕ :=
  ChainComplex.of C.X C.d (fun k => (h k).choose)

lemma asComplex_d (C : Rows (SheafOfModules.unit R) J) (h : Good C) (k : ℕ) :
    (asComplex C h).d (k+1) k = C.d k := ChainComplex.of_d _ _ _

lemma asComplex_exact (C : Rows (SheafOfModules.unit R) J) (h : Good C) (k : ℕ) :
    (asComplex C h).ExactAt (k+1) := by
  rw [HomologicalComplex.exactAt_iff' _ (k+2) (k+1) k (by simp) (by simp)]
  change (ShortComplex.mk ((asComplex C h).d (k+1+1) (k+1)) ((asComplex C h).d (k+1) k) ((asComplex C h).d_comp_d _ _ _)).Exact
  simp only [asComplex_d]
  exact (h k).choose_spec

variable {L : Modules R} (f : L ⟶ SheafOfModules.unit R)
    (hf : ∀ (N : Modules R) (g : SheafOfModules.unit R ⟶ N),
      f ≫ g = 0 ↔ ∀ j ∈ s, r j ≫ g = 0)

include hf in
lemma aug_zero : (build r s).first ≫ cokernel.π f = 0 :=
  (presentation r s _).mpr ((hf _ _).mp (cokernel.condition _))

include hf in
lemma aug_exact : (ShortComplex.mk _ _ (aug_zero r s f hf)).Exact := by
  apply ShortComplex.exact_of_g_is_cokernel
  refine CokernelCofork.IsColimit.ofπ (cokernel.π f) (aug_zero r s f hf)
    (fun g h => cokernel.desc f g ((hf _ _).mpr ((presentation r s g).mp h))) ?_ ?_
  · intros; apply cokernel.π_desc
  · intro N g h m hm
    apply (cancel_epi (cokernel.π f)).mp
    rw [hm,cokernel.π_desc]

def resolve (hf : ∀ (N : Modules R) (g : SheafOfModules.unit R ⟶ N),
      f ≫ g = 0 ↔ ∀ j ∈ s, r j ≫ g = 0)
    (h : Good (build r s)) : Resolution (cokernel f) where
  P := asComplex _ h
  aug := cokernel.π f
  epi := inferInstanceAs (Epi (cokernel.π f))
  zero := by rw [asComplex_d]; exact aug_zero r s f hf
  exactZero := by
    simp only [asComplex_d]
    exact aug_exact r s f hf
  exactSucc := asComplex_exact _ h
  free := freeRows r s
  bounded := by
    refine ⟨s.length,?_⟩
    rintro (_|k) hk
    · omega
    · exact bounded r s k (by omega)

end Rows

section
variable {X : TopCat.{u}} (R : Rings X) (U : Opens X) {J : Type*}
  (ops : J → Scalars R U) (deg : J → ℕ) (s : List J)

def germs (x : U) (i : J) : ℕ × ↥(stalk R.obj x.val) :=
  (deg i, germ R.obj U x.val x.property (ops i))

lemma goodRows (res : ∀ x : U, ∃ O : Filtered.Order ↥(stalk R.obj x.val),
    Filtered.resolution O (s.map (germs R U ops deg x))) :
    Rows.Good (Rows.build (fun j => right R U (ops j)) s) := by
  intro k
  apply stalk_exact
  intro x
  obtain ⟨O,hO⟩ := res x
  let : (stalkF (ringOn R U) x).Additive := by
    constructor
    intro M N f g
    change (stalkFunctor _ x).map ((SheafOfModules.toSheaf _).map (f+g)).hom = _
    rw [show ((SheafOfModules.toSheaf _).map (f+g)).hom = ((SheafOfModules.toSheaf _).map f).hom + ((SheafOfModules.toSheaf _).map g).hom from rfl,Functor.map_add]
    rfl
  obtain ⟨m⟩ := Rows.models_build (stalkF (ringOn R U) x) (unitEquiv R x)
    (fun j => right R U (ops j)) (germs R U ops deg x)
    (fun i => unit_right R x (ops i)) O s
  exact Rows.mapped_exact _ _ _ m rfl hO k

end

open AnalyticSpec OperatorSpec JetSpec
section
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {n : ℕ} (e : coordinateChart A (n+1)) (U : Opens X)
  (Z : filtration O U 0) (P : Fin n → filtration O U 1)

def ops (i : Fin (n+1)) : Scalars (operatorSheaf O) U :=
  Fin.cases Z.val (fun j => (P j).val) i

def indices (n : ℕ) := (0 : Fin (n+1)) :: (List.finRange n).map Fin.succ

def order : Fin (n+1) → ℕ := Fin.cases 0 (fun _ => 1)

def rows := Rows.build (fun i => right (operatorSheaf O) U (ops O U Z P i)) (indices n)

lemma good (h : U ≤ chartDomain e) (z : Scalars O.ring U)
    (hz : ∀ x : U, O.eval U z x = e.val x.val 0)
    (hZ : ∀ x : U, Z.val.val x = AddMonoid.End.mulLeft
        (germ O.ring.obj U x.val x.property z))
    (hP : ∀ j, ∃ a : Coefficients O (n+1) 1 U, Normal O e (P j).val.val a ∧
        ∀ α, a α = if α.val = Pi.single j.succ 1 then 1 else 0) :
    Rows.Good (rows O U Z P) := by
  obtain ⟨w,W,Q,hw,hW,_,hQ,_,_,H⟩ := Divisor.divisorResolution O e U h
  have wz : w = z := O.inj _ (funext fun x => (hw x).trans (hz x).symm)
  subst w
  have WZ : W = Z := Subtype.ext (Subtype.ext (funext fun x => (hW x).trans (hZ x).symm))
  subst W
  have QP : Q = P := by
    funext j
    obtain ⟨a,ha,ha'⟩ := (hQ j).1
    obtain ⟨b,hb,hb'⟩ := hP j
    have ab : a = b := funext fun α => (ha' α).trans (hb' α).symm
    subst b
    exact (Jets.realization O e U h 1 a).unique ha hb
  subst Q
  apply goodRows _ _ _ order
  intro x
  obtain ⟨B,_,_,res,_⟩ := H x
  refine ⟨B,?_⟩
  have eq : (indices n).map (germs (operatorSheaf O) U (ops O U Z P) order x) =
      Divisor.generators O U Z P x := by
    simp only [indices,List.map_cons,List.map_map,Divisor.generators]
    congr 1
  rw [eq]
  exact res

abbrev relMap :=
  Sigma.desc (fun i : ULift.{u} (Fin (n+1)) =>
    right (operatorSheaf O) U (ops O U Z P i.down))

lemma presentation_iff (N : Modules (ringOn (operatorSheaf O) U))
    (g : SheafOfModules.unit _ ⟶ N) :
    relMap O U Z P ≫ g = 0 ↔ ∀ i ∈ indices n, right (operatorSheaf O) U (ops O U Z P i) ≫ g = 0 := by
  constructor
  · intro h i _
    have eq := congrArg (fun f => Sigma.ι
      (fun _ : ULift.{u} (Fin (n+1)) => SheafOfModules.unit (ringOn (operatorSheaf O) U))
        ⟨i⟩ ≫ f) h
    simpa [relMap] using eq
  · intro h
    apply Sigma.hom_ext
    intro i
    have mem : i.down ∈ indices n := by
      cases i.down using Fin.cases with
      | zero => exact List.mem_cons_self
      | succ j => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)
    simpa [relMap] using h i.down mem

def sheafResolution (h : Rows.Good (rows O U Z P)) : Resolution (quotient O U Z P) :=
  Rows.resolve (fun i => right (operatorSheaf O) U (ops O U Z P i)) (indices n)
    (relMap O U Z P) (presentation_iff O U Z P) h

end
end JointExpansions.AN19.DivisorSol

noncomputable section
namespace JointExpansions.AN19.DivisorSol
open CategoryTheory CategoryTheory.Limits TopologicalSpace FourVolumes.AN05
open SolutionSpec SheafSpec Opposite TopCat.Presheaf
attribute [local instance] SolutionSpec.vecFiltered
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency false
universe v w
section
variable {Y : TopCat.{u}} {R : Rings Y} (s : CentralScalars R) (N : Modules R)
  (V : Opens Y)

abbrev line (R : Rings Y) := SheafOfModules.unit R

def value : ↥(space s (line R) N V) ≃+ Sections N V where
  toFun a := (Solution.unitSections V N a).val (op (Over.mk (𝟙 V)))
  invFun b := (Solution.unitSections V N).symm (Solution.sectionFamily b)
  left_inv a := by
    apply (Solution.unitSections V N).injective
    rw [Equiv.apply_symm_apply]
    apply PresheafOfModules.sections_ext
    intro W
    let i : op (Over.mk (𝟙 V)) ⟶ W := (Over.homMk W.unop.hom (Subsingleton.elim _ _)).op
    exact PresheafOfModules.sections_property (Solution.unitSections V N a) i
  right_inv b := by
    dsimp only
    erw [Equiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (N.val.presheaf.map_id (op V)) b
  map_add' _ _ := rfl

lemma value_res {W : Opens Y} (i : W ⟶ V) (a : space s (line R) N V) :
    value s N W ((homPresheaf s (line R) N).map i.op a) =
      N.val.map i.op (value s N V a) := by
  let Z := (Over.map i).op.obj (op (Over.mk (𝟙 W)))
  let j : op (Over.mk (𝟙 V)) ⟶ Z := (Over.homMk i (Subsingleton.elim _ _)).op
  exact (PresheafOfModules.sections_property (Solution.unitSections V N a) j).symm

end
open OperatorSpec
section
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  (U : Opens X) (T : Target O)
abbrev scal := scalarsOn T.scalars U
abbrev target := (restrictModules (operatorSheaf O) U).obj T.obj
abbrev unitHom := homPresheaf (scal O U T) (line _) (target O U T)

def evalIso : unitHom O U T ⋙ forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u} ≅ localRing O.ring U :=
  NatIso.ofComponents (fun V => AddEquiv.toAddCommGrpIso
    ((value (scal O U T) (target O U T) V.unop).trans (T.sections (im V.unop)))) (by
    intro V W i
    ext a
    change T.sections (im W.unop) (value (scal O U T) (target O U T) _ ((unitHom O U T).map i a)) =
      O.ring.obj.map (U.isOpenEmbedding.functor.map i.unop).op
        (T.sections (im V.unop) (value (scal O U T) (target O U T) _ a))
    erw [value_res]
    exact T.natural (U.isOpenEmbedding.functor.map i.unop) _)

end

abbrev ab := forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u}
variable {Y : TopCat.{u}}

def fromAb {A B : AddCommGrpCat.{u}} (i : A ≅ B) : A ≃+ B where
  toFun := i.hom
  invFun := i.inv
  left_inv a := by simp [← ConcreteCategory.comp_apply]
  right_inv a := by simp [← ConcreteCategory.comp_apply]
  map_add' := map_add i.hom.hom

def forgetStalk (P : Y.Presheaf (ModuleCat.{u} ℂ)) (y : Y) :
    ab.obj (P.stalk y) ≅ stalk (P ⋙ ab) y :=
  preservesColimitIso ab ((OpenNhds.inclusion y).op ⋙ P)

lemma forgetStalk_germ (P : Y.Presheaf (ModuleCat.{u} ℂ)) (y : Y)
    (V : Opens Y) (hy : y ∈ V) (a : P.obj (op V)) :
    (forgetStalk P y).hom (P.germ V y hy a) = germ (P ⋙ ab) V y hy a := by
  exact ConcreteCategory.congr_hom (ι_preservesColimitIso_hom ab
    ((OpenNhds.inclusion y).op ⋙ P) (op ⟨V,hy⟩)) a

def shIso (P : Y.Presheaf (ModuleCat.{u} ℂ)) (y : Y) :
    P.stalk y ≅ stalk ((sh Y).obj P).obj y :=
  let := stalkFunctor_map_unit_toSheafify_isIso y _ P
  asIso ((stalkFunctor _ y).map (toSheafify (Opens.grothendieckTopology Y) P))

abbrev vs (Y : TopCat.{u}) (x : Y) :=
  TopCat.Sheaf.forget (ModuleCat.{u} ℂ) Y ⋙ stalkFunctor _ x ⋙ ab

section
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  (U : Opens X) (T : Target O) (x : U)

def dualUnit : (vs (subspace U) x).obj (ihom (scal O U T) (line _) (target O U T)) ≃+
    OperatorSpec.Germ O x.val :=
  (fromAb ((ab.mapIso (shIso (unitHom O U T) x)).symm ≪≫
    forgetStalk (unitHom O U T) x ≪≫ (stalkFunctor (X := subspace U) AddCommGrpCat x).mapIso (evalIso O U T))).trans
    (unitEquiv O.ring x)

lemma dualUnit_germ (V : Opens (subspace U)) (hx : x ∈ V)
    (a : (unitHom O U T).obj (op V)) :
    dualUnit O U T x ((shIso (unitHom O U T) x).hom (germ (unitHom O U T) V x hx a)) =
      germ O.ring.obj (im V) x.val (memIm x hx)
        (T.sections (im V) (value (scal O U T) (target O U T) V a)) := by
  let P := unitHom O U T
  have E : (shIso P x).inv ((shIso P x).hom (germ P V x hx a)) = germ P V x hx a := by
    rw [← ConcreteCategory.comp_apply,Iso.hom_inv_id]; rfl
  change germMap O.ring x ((stalkFunctor (X := subspace U) AddCommGrpCat x).map (evalIso O U T).hom
    ((forgetStalk P x).hom ((shIso P x).inv ((shIso P x).hom (germ P V x hx a))))) = _
  rw [E,forgetStalk_germ]
  erw [stalkFunctor_map_germ_apply]
  exact germMap_apply O.ring x V hx _

lemma shIso_natural {P Q : Y.Presheaf (ModuleCat.{u} ℂ)} (f : P ⟶ Q) (y : Y)
    (a : P.stalk y) :
    (vs Y y).map ((sh Y).map f) ((shIso P y).hom a) =
      (shIso Q y).hom ((stalkFunctor _ y).map f a) := by
  have eq := congrArg (stalkFunctor _ y).map (toSheafify_naturality (Opens.grothendieckTopology Y) f)
  rw [Functor.map_comp,Functor.map_comp] at eq
  exact ConcreteCategory.congr_hom eq.symm a

lemma eval_pre (p : operators O U) (V : Opens (subspace U))
    (a : (unitHom O U T).obj (op V)) (j : im V ⟶ U) :
    value (scal O U T) (target O U T) V
        ((pre₀ (scal O U T) (right (operatorSheaf O) U p) (target O U T)).app (op V) a) =
    (restrictOp O j p) • (show Sections T.obj (im V) from value (scal O U T) (target O U T) V a) := by
  let b := (a : H (line _) (target O U T) V).app (op (Over.mk (𝟙 V)))
  let q := restrictOp O j p
  change b (1 * q) = q • b (1 : operators O (im V))
  rw [one_mul]
  exact (congrArg (fun t => b t) (mul_one q).symm).trans (map_smul b.hom q (1 : operators O (im V)))

lemma dualUnit_right (p : operators O U) (a) :
    dualUnit O U T x ((vs (subspace U) x).map
      (pre (scal O U T) (right (operatorSheaf O) U p) (target O U T)) a) =
      p.val x (dualUnit O U T x a) := by
  let P := unitHom O U T
  have surj : Function.Surjective (shIso P x).hom := by
    intro b
    refine ⟨(shIso P x).inv b,?_⟩
    rw [← ConcreteCategory.comp_apply,Iso.inv_hom_id]; rfl
  obtain ⟨b,rfl⟩ := surj a
  obtain ⟨V,hv,c,rfl⟩ := exists_germ_eq P b
  let j : im V ⟶ U := homOfLE (by rintro _ ⟨y,_,rfl⟩; exact y.property)
  unfold pre
  erw [shIso_natural,stalkFunctor_map_germ_apply,dualUnit_germ,dualUnit_germ,eval_pre O U T p V c j]
  exact T.action (im V) (restrictOp O j p) _ ⟨x.val,memIm x hv⟩

end

/-- Additive contravariant evaluation, used for the stalk of internal Hom. -/
structure Dual (B : Type v) [Category.{w} B] [Abelian B] where
  obj : B → AddCommGrpCat.{u}
  map : ∀ {M N : B}, (M ⟶ N) →+ (obj N →+ obj M)
  id : ∀ M x, map (𝟙 M) x = x
  comp : ∀ {M N K : B} (f : M ⟶ N) (g : N ⟶ K) x, map f (map g x) = map (f ≫ g) x

def atPoint {Y : TopCat.{u}} {R : Rings Y} (s : CentralScalars R) (N : Modules R)
    (x : Y) : Dual.{u} (Modules R) where
  obj M := (vs Y x).obj (ihom s M N)
  map {M L} := {
    toFun := fun f => ((vs Y x).map (pre s f N)).hom
    map_zero' := by rw [pre_zero,Functor.map_zero]; rfl
    map_add' := by
      intro f g
      have eq : pre s (f+g) N = pre s f N + pre s g N := map_add (Solution.preAdd s M L N) f g
      rw [eq,Functor.map_add]
      rfl }
  id := by
    intro M a
    change (vs Y x).map (pre s (𝟙 M) N) a = a
    erw [Solution.pre_id,CategoryTheory.Functor.map_id]
    rfl
  comp := by
    intro M L K f g a
    change (vs Y x).map (pre s f N) ((vs Y x).map (pre s g N) a) =
      (vs Y x).map (pre s (f ≫ g) N) a
    rw [← pre_comp,Functor.map_comp]
    rfl
end JointExpansions.AN19.DivisorSol
noncomputable section
namespace JointExpansions.AN19.DivisorSol
open CategoryTheory CategoryTheory.Limits ZeroObject FourVolumes.AN05
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Dual
variable {B : Type v} [Category.{w} B] [Abelian B] (F : Dual.{u} B)

def pair (M N : B) : F.obj (M ⊞ N) ≃+ F.obj M × F.obj N where
  toFun x := (F.map biprod.inl x,F.map biprod.inr x)
  invFun y := F.map biprod.fst y.1 + F.map biprod.snd y.2
  left_inv x := by
    dsimp only
    rw [comp,comp,← AddMonoidHom.add_apply,← map_add,biprod.total,id]
  right_inv y := by
    ext <;> simp [comp,id]
  map_add' := by intros; simp

lemma zero (x : F.obj 0) : x = 0 := by
  rw [← F.id 0 x,(isZero_zero _).eq_of_src (𝟙 (0 : B)) 0,map_zero]
  rfl

def drop (M : B) : F.obj (0 ⊞ M) ≃+ F.obj M where
  toFun := F.map biprod.inr
  invFun := F.map biprod.snd
  left_inv x := by
    rw [comp,← show 𝟙 ((0 : B) ⊞ M) = biprod.snd ≫ biprod.inr from
      (isoZeroBiprod (Y := M) (isZero_zero _)).inv_hom_id.symm,id]
  right_inv x := by rw [comp,biprod.inr_snd,id]
  map_add' := map_add _

lemma lift {M N L : B} (f : L ⟶ M) (g : L ⟶ N) (x : F.obj (M ⊞ N)) :
    F.map (biprod.lift f g) x =
    F.map f (F.map biprod.inl x) + F.map g (F.map biprod.inr x) := by
  rw [comp,comp,← AddMonoidHom.add_apply,← map_add]
  congr 2
  apply biprod.hom_ext <;> simp

variable {n : ℕ} {T : B} (r : Fin (n+1) → (T ⟶ T)) (C : Rows T (Fin (n+1)))

lemma step_first (j : Fin (n+1)) (x : F.obj T) :
    F.pair _ _ (F.map ((C.step r j).first) x) =
      (F.map C.first x,F.map (r j) x) := by
  apply Prod.ext <;> simp [pair,Rows.step,comp]; rfl

lemma step_d (j : Fin (n+1)) (k : ℕ) (x : F.obj (C.pos k ⊞ C.X k)) :
    F.pair (C.pos (k+1)) (C.pos k) (F.map ((C.step r j).higher k) x) =
      (F.map (C.higher k) (F.map biprod.inl x),
       F.map (C.act j k) (F.map biprod.inl x) - F.map (show C.pos k ⟶ C.X k from C.d k) (F.map biprod.inr x)) := by
  change F.pair _ _ (F.map (biprod.lift (biprod.desc (C.higher k) (C.act j k))
    (biprod.desc (0 : C.pos (k+1) ⟶ C.X k) (-C.d k))) x) = _
  rw [lift]
  apply Prod.ext <;> simp [pair,comp,sub_eq_add_neg]

lemma step_act (j i : Fin (n+1)) (k : ℕ) (x : F.obj (C.pos k ⊞ C.X k)) :
    F.pair (C.pos k) (C.X k) (F.map ((C.step r j).act i k) x) =
      (F.map (C.act i k) (F.map biprod.inl x),
       F.map (C.action r i k) (F.map biprod.inr x)) := by
  apply Prod.ext <;> simp [pair,Rows.step,comp]

abbrev δ (k : ℕ) : C.pos k ⟶ C.X k := C.d k

lemma d_fst (j : Fin (n+1)) (k : ℕ) (x : F.obj ((C.step r j).pos k)) :
    F.map (biprod.inl : C.pos (k+1) ⟶ C.pos (k+1) ⊞ C.pos k)
      (F.map ((C.step r j).higher k) x) = F.map (C.higher k) (F.map biprod.inl x) :=
  congrArg Prod.fst (F.step_d r C j k x)

lemma d_snd (j : Fin (n+1)) (k : ℕ) (x : F.obj (C.pos k ⊞ C.X k)) :
    F.map (biprod.inr : C.pos k ⟶ C.pos (k+1) ⊞ C.pos k)
      (F.map ((C.step r j).higher k) x) =
    F.map (C.act j k) (F.map biprod.inl x) - F.map (δ C k) (F.map biprod.inr x) :=
  congrArg Prod.snd (F.step_d r C j k x)

def Square : Prop := ∀ k, C.higher k ≫ δ C k = 0

lemma square_prev (j : Fin (n+1)) (h : Square (C.step r j)) : Square C := by
  intro k
  have E := congrArg (fun f => biprod.inl ≫ f) (h k)
  cases k with
  | zero => simpa [Rows.step,δ,Rows.d] using E
  | succ k =>
    have L := congrArg (fun f => f ≫ biprod.fst) E
    simpa [Rows.step,δ,Rows.d] using L

lemma commute_prev (j : Fin (n+1)) (h : Square (C.step r j)) (k : ℕ) :
    C.act j k ≫ δ C k = δ C k ≫ C.action r j k := by
  have E := congrArg (fun f => biprod.inr ≫ f) (h k)
  cases k with
  | zero =>
    simp [Rows.step,δ,Rows.d,biprod.lift_desc,Preadditive.neg_comp,← sub_eq_add_neg] at E
    exact sub_eq_zero.mp E
  | succ k =>
    have L := congrArg (fun f => f ≫ biprod.fst) E
    simp [Rows.step,δ,Rows.d,biprod.lift_desc,Preadditive.neg_comp,← sub_eq_add_neg] at L
    exact sub_eq_zero.mp L


variable (live : Prop) (ρ : F.obj (C.pos 0) →+ Rn n)
structure Result (s : List (Fin n)) : Prop where
  inject : ∀ a, F.map C.first a = 0 → a = 0
  kills : ∀ a, ρ (F.map C.first a) = 0
  kernel : ∀ x, F.map (C.higher 0) x = 0 → ρ x = 0 → ∃ a, F.map C.first a = x
  support : ∀ x, ¬live → ρ x = 0
  deriv : ∀ j x, ρ (F.map (C.act j.succ 0) x) = diff j (ρ x)
  image : ∀ x, F.map (C.higher 0) x = 0 → ∀ i ∈ s, diff i (ρ x) = 0
  lift : live → ∀ a, (∀ i ∈ s, diff i a = 0) → ∃ x, F.map (C.higher 0) x = 0 ∧ ρ x = a
  exact : ∀ k x, F.map (C.higher (k+1)) x = 0 → ∃ y, F.map (C.higher k) y = x

lemma closed_pair (j : Fin (n+1)) (k : ℕ) (x : F.obj (C.pos k ⊞ C.X k)) :
    F.map ((C.step r j).higher k) x = 0 ↔
      F.map (C.higher k) (F.map biprod.inl x) = 0 ∧
      F.map (C.act j k) (F.map biprod.inl x) = F.map (δ C k) (F.map biprod.inr x) := by
  rw [← (F.pair _ _).injective.eq_iff,map_zero]
  erw [step_d]
  simp [Prod.mk_eq_zero,sub_eq_zero]

lemma solve_pair (j : Fin (n+1)) (k : ℕ)
    (x : F.obj (C.pos (k+1) ⊞ C.pos k)) (u : F.obj (C.pos k))
    (hu : F.map (C.higher k) u = F.map biprod.inl x)
    (v : F.obj (C.X k)) (hv : F.map (δ C k) v = F.map (C.act j k) u - F.map biprod.inr x) :
    ∃ y, F.map ((C.step r j).higher k) y = x := by
  refine ⟨(F.pair _ _).symm (u,v), (F.pair _ _).injective ?_⟩
  erw [step_d]
  have eq := (F.pair (C.pos k) (C.X k)).apply_symm_apply (u,v)
  have h₁ : F.map biprod.inl ((F.pair _ _).symm (u,v)) = u := congrArg Prod.fst eq
  have h₂ : F.map biprod.inr ((F.pair _ _).symm (u,v)) = v := congrArg Prod.snd eq
  erw [h₁,h₂,hu,hv,sub_sub_cancel]
  rfl

lemma act_d (j : Fin (n+1)) (sq : Square (C.step r j)) (k : ℕ) (x : F.obj (C.X k)) :
    F.map (δ C k) (F.map (C.action r j k) x) = F.map (C.act j k) (F.map (δ C k) x) := by
  rw [comp,comp,commute_prev _ _ _ sq]

lemma raise (j : Fin n) {s : List (Fin n)} (fresh : j ∉ s)
    (sq : Square (C.step r j.succ)) (h : F.Result C live ρ s) :
    F.Result (C.step r j.succ) live (ρ.comp (F.map biprod.inl)) (s ++ [j]) := by
  have fst (x) : F.map biprod.inl (F.map ((C.step r j.succ).first) x) = F.map C.first x :=
    congrArg Prod.fst (F.step_first r C j.succ x)
  have comm₀ (x) : F.map C.first (F.map (r j.succ) x) =
      F.map (C.act j.succ 0) (F.map C.first x) := F.act_d r C _ sq 0 x
  have comm (k) (x) : F.map (C.higher k) (F.map (C.act j.succ k) x) =
      F.map (C.act j.succ (k+1)) (F.map (C.higher k) x) := F.act_d r C _ sq (k+1) x
  constructor
  · intro a ha
    apply h.inject
    rw [← fst,ha,map_zero]
  · intro a
    exact (congrArg ρ (fst a)).trans (h.kills a)
  · intro x dx hx
    obtain ⟨dx,dy⟩ := (F.closed_pair r C _ 0 x).mp dx
    obtain ⟨a,ha⟩ := h.kernel _ dx hx
    refine ⟨a,(F.pair _ _).injective ?_⟩
    erw [step_first]
    apply Prod.ext
    · exact ha
    · change F.map (r j.succ) a = F.map biprod.inr x
      apply sub_eq_zero.mp
      apply h.inject
      rw [map_sub,comm₀,ha]
      exact sub_eq_zero.mpr dy
  · intro x hl
    exact h.support _ hl
  · intro i x
    have eq := congrArg Prod.fst (F.step_act r C j.succ i.succ 0 x)
    exact (congrArg ρ eq).trans (h.deriv i _)
  · intro x dx i hi
    obtain ⟨dx,dy⟩ := (F.closed_pair r C _ 0 x).mp dx
    rcases List.mem_append.mp hi with hi|hi
    · exact h.image _ dx i hi
    · obtain rfl := List.mem_singleton.mp hi
      exact (h.deriv _ _).symm.trans ((congrArg ρ dy).trans (h.kills _))
  · intro hl a ha
    obtain ⟨x,dx,hx⟩ := h.lift hl a fun i hi => ha i (List.mem_append_left _ hi)
    obtain ⟨y,hy⟩ := h.kernel (F.map (C.act j.succ 0) x)
      (by rw [comm,dx,map_zero]) (by rw [h.deriv,hx]; exact ha j (by simp))
    let z := (F.pair (C.pos 0) T).symm (x,y)
    have hz : F.map biprod.inl z = x := congrArg Prod.fst ((F.pair _ _).apply_symm_apply (x,y))
    have hz' : F.map biprod.inr z = y := congrArg Prod.snd ((F.pair _ _).apply_symm_apply (x,y))
    refine ⟨z,(F.closed_pair r C _ 0 z).mpr ?_,(congrArg ρ hz).trans hx⟩
    erw [hz,hz']
    exact ⟨dx,hy.symm⟩
  · intro k x eq
    obtain ⟨dx,dy⟩ := (F.closed_pair r C _ (k+1) x).mp eq
    obtain ⟨u,hu⟩ := h.exact k _ dx
    let y : F.obj (C.pos k) := F.map biprod.inr x
    have closed : F.map (C.higher k) (F.map (C.act j.succ k) u - y) = 0 := by
      rw [map_sub,comm,hu]
      exact sub_eq_zero.mpr dy
    cases k with
    | succ k =>
      obtain ⟨v,hv⟩ := h.exact k _ closed
      exact F.solve_pair r C j.succ (k+1) x u hu v hv
    | zero =>
      by_cases hl : live
      · obtain ⟨a,ha,hi⟩ := primitive j (ρ (F.map (C.act j.succ 0) u - y))
        obtain ⟨w,dw,hw⟩ := h.lift hl a fun i mem =>
          hi i (by rintro rfl; contradiction) (h.image _ closed i mem)
        obtain ⟨v,hv⟩ := h.kernel (F.map (C.act j.succ 0) (u-w) - y)
          (by rw [map_sub,comm,map_sub,hu,dw,sub_zero]; exact sub_eq_zero.mpr dy)
          (by rw [map_sub (F.map (C.act _ _)),sub_right_comm,map_sub,h.deriv,hw]
              exact sub_eq_zero.mpr ha.symm)
        exact F.solve_pair r C j.succ 0 x (u-w) (by rw [map_sub,hu,dw,sub_zero]; rfl) v hv
      · obtain ⟨v,hv⟩ := h.kernel _ closed (h.support _ hl)
        exact F.solve_pair r C j.succ 0 x u hu v hv

/-- Remember the projection to the normal summand of the free term in degree one. -/
structure Mark (T : B) (n : ℕ) where
  row : Rows T (Fin (n+1))
  proj : row.pos 0 ⟶ T

def singleMark : Mark T n where
  row := (Rows.empty T (Fin (n+1))).step r 0
  proj := biprod.snd

def addMark (A : Mark T n) (j : Fin n) : Mark T n where
  row := A.row.step r j.succ
  proj := biprod.fst ≫ A.proj

def mark (s : List (Fin n)) := s.foldl (addMark r) (singleMark r)

lemma mark_eq (s : List (Fin n)) :
    (mark r s).row = Rows.build r (0 :: s.map Fin.succ) := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s i ih =>
    have E : mark r (s ++ [i]) = addMark r (mark r s) i := by simp [mark]
    rw [E]
    change Rows.step r (mark r s).row i.succ = _
    rw [ih]
    simp [Rows.build]

variable (q : F.obj T →+ Rn n)
structure NormalData : Prop where
  inj : ∀ a, F.map (r 0) a = 0 → a = 0
  ker : ∀ a, q a = 0 ↔ ∃ b, F.map (r 0) b = a
  onto : live → Function.Surjective q
  off : ∀ x, ¬live → q x = 0
  tang : ∀ i a, q (F.map (r i.succ) a) = diff i (q a)

def Mark.Computed (A : Mark T n) (s : List (Fin n)) : Prop :=
  ∃ p : F.obj (A.row.pos 0) →+ Rn n, F.Result A.row live p s ∧
    ∀ b, (∀ j : Fin n, F.map (r j.succ) b = 0) →
      F.map (A.row.higher 0) (F.map A.proj b) = 0 ∧ p (F.map A.proj b) = q b

lemma single_computed (h : F.NormalData r live q) :
    Mark.Computed F r live q (singleMark r) [] := by
  let A := singleMark r
  let E : F.obj (A.row.pos 0) ≃+ F.obj T := F.drop T
  have E₁ (a) : E (F.map A.row.first a) = F.map (r 0) a :=
    congrArg Prod.snd (F.step_first r (Rows.empty _ _) 0 a)
  have high (k) (a : F.obj (A.row.pos (k+1))) : a = 0 := by
    change F.obj (0 ⊞ (0 : B)) at a
    apply (F.pair _ _).injective
    rw [map_zero]
    exact Prod.ext (F.zero _) (F.zero _)
  refine ⟨q.comp E.toAddMonoidHom,?_,?_⟩
  · constructor
    · intro a ha
      apply h.inj
      rw [← E₁]
      exact (congrArg E ha).trans (map_zero E)
    · intro a
      exact (h.ker _).mpr ⟨a,(E₁ a).symm⟩
    · intro x _ hx
      obtain ⟨a,ha⟩ := (h.ker _).mp hx
      exact ⟨a,E.injective ((E₁ a).trans ha)⟩
    · intro x hl
      exact h.off _ hl
    · intro i x
      have e : E (F.map (A.row.act i.succ 0) x) = F.map (r i.succ) (E x) :=
        congrArg Prod.snd (F.step_act r (Rows.empty _ _) 0 i.succ 0 x)
      exact (congrArg q e).trans (h.tang i _)
    · simp
    · intro hl a _
      obtain ⟨b,hb⟩ := h.onto hl a
      exact ⟨E.symm b,high 0 _,(congrArg q (E.apply_symm_apply b)).trans hb⟩
    · intro k x _
      exact ⟨0,(high k _).trans (high k x).symm⟩
  · intro b _
    exact ⟨high 0 _,congrArg q (E.apply_symm_apply b)⟩

lemma computed (h : F.NormalData r live q) (s : List (Fin n)) (hs : s.Nodup)
    (sq : Square (mark r s).row) : Mark.Computed F r live q (mark r s) s := by
  induction s using List.reverseRecOn with
  | nil => exact F.single_computed r live q h
  | append_singleton s i ih =>
    have E : mark r (s ++ [i]) = addMark r (mark r s) i := by simp [mark]
    rw [E] at sq ⊢
    rw [List.nodup_append] at hs
    let A := mark r s
    obtain ⟨p,hp,hb⟩ := ih hs.1 (square_prev r A.row i.succ sq)
    refine ⟨_,F.raise r A.row live p i (fun hi => hs.2.2 i hi i (by simp) rfl) sq hp,?_⟩
    intro b h₀
    obtain ⟨cyc,val⟩ := hb b h₀
    let x := F.map (addMark r A i).proj b
    have fst : F.map biprod.inl x = F.map A.proj b := by
      unfold x
      erw [comp]
      simp [addMark]
    have snd : F.map biprod.inr x = 0 := by
      unfold x
      erw [comp]
      simp [addMark]
    refine ⟨(F.closed_pair r A.row _ 0 x).mpr ?_,(congrArg p fst).trans val⟩
    erw [fst,snd,map_zero]
    refine ⟨cyc,?_⟩
    have proj_comm (l : List (Fin n)) : (mark r l).row.act i.succ 0 ≫ (mark r l).proj =
        (mark r l).proj ≫ r i.succ := by
      induction l using List.reverseRecOn with
      | nil => simp [mark,singleMark,Rows.step,Rows.action]; exact biprod.map_snd _ _
      | append_singleton l j ih' =>
        rw [show mark r (l ++ [j]) = addMark r (mark r l) j by simp [mark]]
        simp [addMark,Rows.step,ih']
    rw [comp,proj_comm,← comp,h₀,map_zero]

end Dual

open TopologicalSpace AnalyticSpec OperatorSpec JetSpec SolutionSpec SheafSpec TopCat.Presheaf
attribute [local instance] SolutionSpec.vecFiltered
set_option synthInstance.maxHeartbeats 50000
section
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {n : ℕ} (e : coordinateChart A (n+1)) (U : Opens X) (h : U ≤ chartDomain e)
    (z : Scalars O.ring U) (Z : filtration O U 0) (P : Fin n → filtration O U 1)
    (hz : ∀ x : U, O.eval U z x = e.val x.val 0)
    (hZ : ∀ x : U, Z.val.val x = AddMonoid.End.mulLeft (germ O.ring.obj U x.val x.property z))
    (hP : ∀ j, ∃ a : Coefficients O (n+1) 1 U, Normal O e (P j).val.val a ∧
        ∀ α, a α = if α.val = Pi.single j.succ 1 then 1 else 0)
    (T : Target O) (x : U)

abbrev actionList (i : Fin (n+1)) := right (operatorSheaf O) U (ops O U Z P i)
abbrev test := atPoint (scal O U T) (target O U T) x
abbrev axis := line (ringOn (operatorSheaf O) U)
def residue : (test O U T x).obj (axis O U) →+ Rn n := by
  classical
  exact if e.val x.val 0 = 0 then
    (restrictGerm O e h x).toAddMonoidHom.comp (dualUnit O U T x).toAddMonoidHom else 0

include hz hZ hP in
lemma normalData : (test O U T x).NormalData (actionList O U Z P)
    (e.val x.val 0 = 0) (residue O e U h T x) := by
  let E := dualUnit O U T x
  let F := test O U T x
  let r := actionList O U Z P
  have normal (a) : E (F.map (r 0) a) = Z.val.val x (E a) :=
    dualUnit_right O U T x Z.val a
  have tangent (i : Fin n) (a) : E (F.map (r i.succ) a) = (P i).val.val x (E a) := by
    have eq : r i.succ = right (operatorSheaf O) U (P i).val := by
      simp [r,actionList,ops]
    rw [eq]
    exact dualUnit_right O U T x (P i).val a
  unfold residue
  split
  next hx =>
    obtain ⟨inj,sur,ker⟩ := normal_at O e h z Z hz hZ x hx
    constructor
    · intro a ha
      exact E.injective (inj ((normal a).symm.trans
        ((congrArg E ha).trans ((map_zero E).trans (by rw [map_zero E,map_zero])))))
    · intro a
      change restrictGerm O e h x (E a) = 0 ↔ _
      rw [ker]
      constructor
      · rintro ⟨b,hb⟩
        refine ⟨E.symm b,E.injective ?_⟩
        erw [normal,E.apply_symm_apply,hb]
      · rintro ⟨b,rfl⟩
        exact ⟨E b,(normal b).symm⟩
    · exact fun _ => sur.comp E.surjective
    · exact fun _ hn => (hn hx).elim
    · intro i a
      change restrictGerm O e h x (E (F.map (r i.succ) a)) = _
      rw [tangent]
      exact tangential_at O e h i (P i) (hP i) x (E a)
  next hx =>
    have bij := normal_away O e h z Z hz hZ x hx
    constructor
    · intro a ha
      apply E.injective
      apply bij.1
      rw [map_zero E,map_zero,← normal]
      exact (congrArg E ha).trans (map_zero _)
    · intro a
      obtain ⟨b,hb⟩ := bij.2 (E a)
      refine ⟨fun _ => ⟨E.symm b,E.injective ?_⟩,fun _ => rfl⟩
      erw [normal,E.apply_symm_apply,hb]
    · exact fun he => (hx he).elim
    · intros; rfl
    · intro j a
      exact (map_zero (diff j)).symm

include h in
lemma centered_const (c : ℂ) :
    (Jets.E O e x.val (h x.property) (germScalar O x.val c)).val =
    (fun _ : Cn (n+1) => c : Filter.Germ (nhds (0 : Cn (n+1))) ℂ) :=
  (chartGerms O e x.val (h x.property)).2.2.choose_spec ⊤ trivial (constant O c)
    (fun _ => c) (Filter.Eventually.of_forall fun y hy => congrFun (Solution.constant_eval O c) ⟨y,hy⟩)

include h hP in
lemma kill_constant (c : ℂ) (i : Fin n) : (P i).val.val x (germScalar O x.val c) = 0 := by
  apply (Jets.E O e x.val (h x.property)).injective
  rw [chart_partial O e h _ _ (hP i),map_zero]
  apply Subtype.ext
  refine ((derivative_exists i.succ _).choose_spec.2 _ (centered_const O e U h x c).symm).trans ?_
  have eq : coordinateDeriv i.succ (fun _ : Cn (n+1) => c) = 0 := by ext; simp [coordinateDeriv]
  rw [eq]
  rfl

lemma residue_const (b : (test O U T x).obj (axis O U)) (c : ℂ)
    (hb : dualUnit O U T x b = germScalar O x.val c) (hx : e.val x.val 0 = 0) :
    (residue O e U h T x b).val =
    (fun _ : Cn n => c : Filter.Germ (nhds (0 : Cn n)) ℂ) := by
  unfold residue
  rw [ite_eq_left hx]
  change (slice n (Jets.E O e x.val (h x.property) (dualUnit O U T x b))).val = _
  rw [hb]
  exact slice_val _ _ (centered_const O e U h x c).symm

end

namespace Dual
variable {B : Type v} [Category.{w} B] [Abelian B] {T : B} {n : ℕ}
    (F : Dual.{u} B) (C : Rows T (Fin (n+1))) (live : Prop)
    (a : ℂ → F.obj (C.pos 0))

structure Cohomology : Prop where
  inj : ∀ b, F.map C.first b = 0 → b = 0
  closed : ∀ c, F.map (C.higher 0) (a c) = 0
  ker : ∀ c, (∃ b, F.map C.first b = a c) ↔ c = 0 ∨ ¬live
  span : ∀ x, F.map (C.higher 0) x = 0 → ∃ c b, F.map C.first b = x - a c
  exact : ∀ k x, F.map (C.higher (k+1)) x = 0 → ∃ y, F.map (C.higher k) y = x

lemma cohomology (p : F.obj (C.pos 0) →+ Rn n)
    (h : F.Result C live p (List.finRange n))
    (cl : ∀ c, F.map (C.higher 0) (a c) = 0)
    (ev : ∀ c, live → (p (a c)).val =
      (fun _ : Cn n => c : Filter.Germ (nhds (0 : Cn n)) ℂ)) :
    F.Cohomology C live a := by
  refine ⟨h.inject,cl,?_,?_,h.exact⟩
  · intro c
    constructor
    · rintro ⟨b,hb⟩
      by_cases hl : live
      · left
        have eq := ev c hl
        rw [← hb,h.kills] at eq
        exact (congrArg Filter.Germ.value eq).symm
      · exact Or.inr hl
    · intro hc
      apply h.kernel _ (cl c)
      by_cases hl : live
      · obtain rfl := hc.resolve_right (not_not.mpr hl)
        exact Subtype.ext (ev 0 hl)
      · exact h.support _ hl
  · intro x dx
    let c := germValue 0 (p x)
    refine ⟨c,h.kernel _ (by rw [map_sub,dx,cl,sub_self]) ?_⟩
    by_cases hl : live
    · rw [map_sub,sub_eq_zero]
      exact Subtype.ext ((horizontal _ (fun j => h.image x dx j (List.mem_finRange j))).trans
        (ev c hl).symm)
    · exact h.support _ hl

lemma mark_projection (r : Fin (n+1) → (T ⟶ T))
    (sq : Square (Rows.build r (indices n))) :
    ∃ proj : (Rows.build r (indices n)).pos 0 ⟶ T,
      ∀ (F : Dual.{u} B) (live : Prop) (q : F.obj T →+ Rn n) (b : ℂ → F.obj T),
      F.NormalData r live q → (∀ c (i : Fin n), F.map (r i.succ) (b c) = 0) →
      (∀ c, live → (q (b c)).val =
        (fun _ : Cn n => c : Filter.Germ (nhds (0 : Cn n)) ℂ)) →
      F.Cohomology (Rows.build r (indices n)) live (fun c => F.map proj (b c)) := by
  unfold indices at *
  rw [← mark_eq] at sq ⊢
  refine ⟨(mark r (List.finRange n)).proj,?_⟩
  intro G l q b hd kill ev
  obtain ⟨p,h,hb⟩ := G.computed r l q hd _ (List.nodup_finRange n) sq
  apply G.cohomology _ l _ p h (fun c => (hb (b c) (kill c)).1)
  intro c hl
  rw [(hb (b c) (kill c)).2,ev c hl]
end Dual
end JointExpansions.AN19.DivisorSol

noncomputable section
namespace JointExpansions.AN19.DivisorSol
open CategoryTheory CategoryTheory.Limits TopologicalSpace FourVolumes.AN05
open SolutionSpec SheafSpec Opposite TopCat.Presheaf
attribute [local instance] SolutionSpec.vecFiltered
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false

abbrev cp (Y : TopCat.{u}) : Y.Presheaf (ModuleCat.{u} ℂ) :=
  (CategoryTheory.Functor.const _).obj (ModuleCat.of ℂ (ULift.{u} ℂ))

abbrev cs (Y : TopCat.{u}) : VectorSheaf Y := (sh Y).obj (cp Y)
variable {Y : TopCat.{u}}

def element (x : Y) (c : ℂ) : (vs Y x).obj (cs Y) :=
  (shIso (cp Y) x).hom (germ (cp Y) ⊤ x trivial (ULift.up c))

lemma element_bij (x : Y) : Function.Bijective (element x) := by
  constructor
  · intro a b eq
    have E := (ConcreteCategory.bijective_of_isIso (shIso (cp Y) x).hom).injective eq
    obtain ⟨W,hw,i,j,hij⟩ := germ_eq (cp Y) x (U := ⊤) (V := ⊤) trivial trivial
      (ULift.up a) (ULift.up b) E
    exact congrArg ULift.down hij
  · intro a
    obtain ⟨V,hv,b,hb⟩ := exists_germ_eq (cp Y) ((shIso (cp Y) x).inv a)
    refine ⟨ULift.down (show ULift ℂ from b),?_⟩
    have E := germ_res_apply (cp Y) (homOfLE (le_top : V ≤ ⊤)) x hv b
    change germ (cp Y) V x hv b = germ (cp Y) ⊤ x trivial b at E
    unfold element
    erw [← E,hb,← ConcreteCategory.comp_apply,Iso.inv_hom_id]
    rfl

lemma element_zero (x : Y) : element x 0 = 0 := by
  change (shIso (cp Y) x).hom (germ (cp Y) ⊤ x trivial 0) = 0
  rw [map_zero,map_zero]

def extendConst (G : VectorSheaf Y) (a : cp Y ⟶ G.obj) : cs Y ⟶ G :=
  ⟨sheafifyLift _ a G.property⟩

lemma extendConst_element (G : VectorSheaf Y) (a : cp Y ⟶ G.obj) (x : Y) (c : ℂ) :
    (vs Y x).map (extendConst G a) (element x c) =
      germ G.obj ⊤ x trivial (a.app (op ⊤) (ULift.up c)) := by
  let η := toSheafify (Opens.grothendieckTopology Y) (cp Y)
  let F := stalkFunctor (ModuleCat.{u} ℂ) x
  change F.map (sheafifyLift _ a G.property) (F.map η (germ (cp Y) ⊤ x trivial (ULift.up c))) = _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  unfold η
  rw [toSheafify_sheafifyLift,stalkFunctor_map_germ_apply]

variable (S : Y → Prop)
abbrev locusSpace := TopCat.of {y : Y // S y}
def inc : locusSpace S ⟶ Y := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
abbrev pushConst : VectorSheaf Y :=
  (TopCat.Sheaf.pushforward (ModuleCat.{u} ℂ) (inc S)).obj (cs (locusSpace S))

def restrictC : cp Y ⟶ (pushConst S).obj :=
  CategoryTheory.Functor.whiskerLeft (Opens.map (inc S)).op
    (toSheafify (Opens.grothendieckTopology (locusSpace S)) (cp _))

def restrictConstant : cs Y ⟶ pushConst S := extendConst _ (restrictC S)

lemma at_locus (x : locusSpace S) :
    Function.Bijective ((vs Y ((inc S) x)).map (restrictConstant S)) := by
  let H := (cs (locusSpace S)).obj
  let p := stalkPushforward (ModuleCat.{u} ℂ) (inc S) H x
  have hp : IsIso p := stalkPushforward.stalkPushforward_iso_of_isInducing
    (ModuleCat.{u} ℂ) (f := inc S) Topology.IsEmbedding.subtypeVal.isInducing H x
  have bij : Function.Bijective p := (ConcreteCategory.bijective_of_isIso p)
  have eq (c : ℂ) : p ((vs Y ((inc S) x)).map (restrictConstant S) (element _ c)) =
      element x c := by
    unfold restrictConstant
    rw [extendConst_element]
    refine (ConcreteCategory.congr_hom
      (stalkPushforward_germ (ModuleCat.{u} ℂ) (inc S) H ⊤ x trivial) _).trans ?_
    exact (stalkFunctor_map_germ_apply ⊤ x trivial
      (toSheafify (Opens.grothendieckTopology (locusSpace S)) (cp (locusSpace S))) (ULift.up c)).symm
  constructor
  · intro a b hab
    obtain ⟨a,rfl⟩ := (element_bij _).surjective a
    obtain ⟨b,rfl⟩ := (element_bij _).surjective b
    have he := (element_bij x).injective ((eq a).symm.trans ((congrArg p hab).trans (eq b)))
    rw [he]
  · intro b
    obtain ⟨a,ha⟩ := (element_bij x).surjective (p b)
    exact ⟨element _ a,bij.injective ((eq a).trans ha)⟩

lemma off_locus (hs : IsClosed {y | S y}) (y : Y) (hy : ¬ S y)
    (a : (vs Y y).obj (pushConst S)) : a = 0 := by
  obtain ⟨V,hv,b,rfl⟩ := exists_germ_eq (pushConst S).obj a
  let W : Opens Y := V ⊓ ⟨_,hs.isOpen_compl⟩
  let i : W ⟶ V := homOfLE inf_le_left
  have hw : y ∈ W := ⟨hv,hy⟩
  have eq : (pushConst S).obj.map i.op b = 0 := by
    apply section_ext (cs (locusSpace S)) ((Opens.map (inc S)).obj W)
    intro x hx
    exact (hx.2 x.property).elim
  rw [← germ_res_apply _ i y hw,eq,map_zero]

lemma vecExact (K : ShortComplex (VectorSheaf Y)) :
    K.Exact ↔ ∀ x : Y, ∀ a : (vs Y x).obj K.X₂, (vs Y x).map K.g a = 0 →
      ∃ b, (vs Y x).map K.f b = a := by
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  apply forall_congr'
  intro x
  rw [ShortComplex.moduleCat_exact_iff]
  rfl

variable {L M N : VectorSheaf Y}

lemma vecZero (f : L ⟶ M) (h : ∀ x : Y, ∀ a, (vs Y x).map f a = 0) : f = 0 := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  ext a
  apply section_ext M V.unop
  intro x hx
  have e := stalkFunctor_map_germ_apply V.unop x hx f.hom a
  exact e.symm.trans ((h x _).trans (map_zero _).symm)

lemma vecEpi (f : L ⟶ M) :
    Epi f ↔ ∀ x : Y, Function.Surjective ((vs Y x).map f) := by
  rw [← TopCat.Sheaf.isLocallySurjective_iff_epi,locally_surjective_iff_surjective_on_stalks]
  rfl

lemma vecMono (f : L ⟶ M) :
    Mono f ↔ ∀ x : Y, Function.Injective ((vs Y x).map f) := by
  let K := ShortComplex.mk (0 : L ⟶ L) f zero_comp
  rw [← K.exact_iff_mono rfl,vecExact]
  apply forall_congr'
  intro x
  change (∀ a, (vs Y x).map f a = 0 → ∃ b, (vs Y x).map (0 : L ⟶ L) b = a) ↔ _
  rw [Functor.map_zero]
  constructor
  · intro h a b hab
    obtain ⟨_,he⟩ := h (a-b) (by rw [map_sub,hab,sub_self])
    exact sub_eq_zero.mp he.symm
  · intro h a ha
    exact ⟨0,(h (ha.trans (map_zero _).symm)).symm⟩

lemma iso_of_same_kernel (f : L ⟶ M) (g : L ⟶ N)
    (hf : Epi f) (hg : Epi g) (h : ∀ x : Y, ∀ a, (vs Y x).map f a = 0 ↔ (vs Y x).map g a = 0) :
    Nonempty (M ≅ N) := by
  have vanish : kernel.ι f ≫ g = 0 := by
    apply vecZero
    intro x a
    rw [Functor.map_comp,ConcreteCategory.comp_apply,← h,← ConcreteCategory.comp_apply,
      ← Functor.map_comp,kernel.condition,Functor.map_zero]
    rfl
  let K := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have ex : K.Exact := ShortComplex.exact_of_f_is_kernel K (kernelIsKernel f)
  have : Epi K.g := hf
  let d := ex.desc g vanish
  have hd : f ≫ d = g := ex.g_desc g vanish
  have : Epi d := epi_of_epi_fac hd
  have : Mono d := by
    rw [vecMono]
    intro x a b hab
    obtain ⟨a,rfl⟩ := (vecEpi f).mp hf x a
    obtain ⟨b,rfl⟩ := (vecEpi f).mp hf x b
    rw [← sub_eq_zero,← map_sub,h,← hd,Functor.map_comp,ConcreteCategory.comp_apply,map_sub,
      map_sub,hab,sub_self]
  have : IsIso d := isIso_of_mono_of_epi d
  exact ⟨asIso d⟩

lemma supportedHomology (hs : IsClosed {y | S y}) (K : ShortComplex (VectorSheaf Y))
    (a : cs Y ⟶ K.X₂)
    (cl : ∀ x c, (vs Y x).map K.g ((vs Y x).map a (element x c)) = 0)
    (ker : ∀ x c, (∃ b, (vs Y x).map K.f b = (vs Y x).map a (element x c)) ↔ c = 0 ∨ ¬S x)
    (span : ∀ x z, (vs Y x).map K.g z = 0 →
      ∃ c b, (vs Y x).map K.f b = z - (vs Y x).map a (element x c)) :
    Nonempty (pushConst S ≅ K.homology) := by
  have ag : a ≫ K.g = 0 := by
    apply vecZero
    intro x y
    obtain ⟨c,rfl⟩ := (element_bij x).surjective y
    rw [Functor.map_comp]
    exact cl x c
  let l := K.liftCycles a ag
  have li : l ≫ K.iCycles = a := K.liftCycles_i a ag
  let d := l ≫ K.homologyπ
  have ex : (ShortComplex.mk K.toCycles K.homologyπ K.toCycles_comp_homologyπ).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ K.homologyIsCokernel
  have res : Epi (restrictConstant S) := by
    rw [vecEpi]
    intro x
    by_cases hx : S x
    · exact (at_locus S ⟨x,hx⟩).surjective
    · exact fun a => ⟨0,(map_zero _).trans (off_locus S hs x hx a).symm⟩
  have sur : Epi d := by
    rw [vecEpi]
    intro x y
    obtain ⟨z,rfl⟩ := (vecEpi K.homologyπ).mp inferInstance x y
    obtain ⟨c,b,hb⟩ := span x ((vs Y x).map K.iCycles z) (by
      rw [← ConcreteCategory.comp_apply,← Functor.map_comp,K.iCycles_g,Functor.map_zero]; rfl)
    have eq : (vs Y x).map K.toCycles b = z - (vs Y x).map l (element x c) := by
      apply (vecMono K.iCycles).mp inferInstance x
      rw [map_sub,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
        ← Functor.map_comp,← Functor.map_comp,K.toCycles_i,li,hb]
    refine ⟨element x c,?_⟩
    have E := congrArg (fun v => (vs Y x).map K.homologyπ v) eq
    dsimp only at E
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp,K.toCycles_comp_homologyπ,
      Functor.map_zero,map_sub] at E
    unfold d
    rw [Functor.map_comp]
    exact (sub_eq_zero.mp E.symm).symm
  apply iso_of_same_kernel _ _ res sur
  intro x t
  obtain ⟨c,rfl⟩ := (element_bij x).surjective t
  have eq : (vs Y x).map (restrictConstant S) (element x c) = 0 ↔ c = 0 ∨ ¬S x := by
    by_cases hx : S x
    · have inj : Function.Injective ((vs Y x).map (restrictConstant S)) :=
        (at_locus S ⟨x,hx⟩).injective
      rw [or_iff_left (not_not.mpr hx),← show (vs Y x).map (restrictConstant S) 0 = 0 from map_zero _,
        inj.eq_iff,← element_zero x,(element_bij x).injective.eq_iff]
    · exact iff_of_true (off_locus S hs x hx _) (.inr hx)
  rw [eq,← ker]
  constructor
  · rintro ⟨b,hb⟩
    have E : (vs Y x).map K.toCycles b = (vs Y x).map l (element x c) := by
      apply (vecMono K.iCycles).mp inferInstance x
      rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Functor.map_comp,
        ← Functor.map_comp,K.toCycles_i,li,hb]
    unfold d
    rw [Functor.map_comp,ConcreteCategory.comp_apply,← E,← ConcreteCategory.comp_apply,
      ← Functor.map_comp,K.toCycles_comp_homologyπ,Functor.map_zero]
    rfl
  · intro hd
    unfold d at hd
    rw [Functor.map_comp,ConcreteCategory.comp_apply] at hd
    obtain ⟨b,hb⟩ := (vecExact _).mp ex x _ hd
    change (vs Y x).map K.toCycles b = (vs Y x).map l (element x c) at hb
    refine ⟨b,?_⟩
    rw [← K.toCycles_i,← li,Functor.map_comp,Functor.map_comp,
      ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,hb]

end JointExpansions.AN19.DivisorSol

noncomputable section
namespace JointExpansions.AN19.DivisorSol
open CategoryTheory CategoryTheory.Limits TopologicalSpace FourVolumes.AN05
open SolutionSpec SheafSpec Opposite TopCat.Presheaf
attribute [local instance] SolutionSpec.vecFiltered
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false

section
open OperatorSpec
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  (U : Opens X) (T : Target O)

def preferred : (unitHom O U T).obj (op ⊤) :=
  (value (scal O U T) (target O U T) ⊤).symm ((T.sections _).symm 1)

def constantMap : cp (subspace U) ⟶ unitHom O U T where
  app V := ModuleCat.ofHom (X := (cp (subspace U)).obj V) (Y := (unitHom O U T).obj V) {
    toFun c := c.down • ((unitHom O U T).map (homOfLE (le_top : V.unop ≤ ⊤)).op (preferred O U T))
    map_add' c d := add_smul c.down d.down _
    map_smul' r c := mul_smul r c.down _ }
  naturality := by
    intro V W i
    ext c
    let P := unitHom O U T
    change c.down • P.map (homOfLE (le_top : W.unop ≤ ⊤)).op (preferred O U T) =
      P.map i (c.down • P.map (homOfLE (le_top : V.unop ≤ ⊤)).op (preferred O U T))
    rw [map_smul,← ConcreteCategory.comp_apply,← Functor.map_comp]
    congr 3

abbrev baseClass : cs (subspace U) ⟶ ihom (scal O U T) (axis O U) (target O U T) :=
  (sh (subspace U)).map (constantMap O U T)

lemma const_eval (x : U) (c : ℂ) :
    dualUnit O U T x ((vs (subspace U) x).map (baseClass O U T) (element (Y := subspace U) x c)) =
      germScalar O x.val c := by
  unfold element baseClass
  erw [shIso_natural,stalkFunctor_map_germ_apply,dualUnit_germ]
  let V : Opens (subspace U) := ⊤
  have eq : (constantMap O U T).app (op ⊤) (ULift.up c) = c • preferred O U T := by
    change c • (unitHom O U T).map (𝟙 _) (preferred O U T) = _
    rw [CategoryTheory.Functor.map_id]; rfl
  rw [eq]
  let b := value (scal O U T) (target O U T) V (preferred O U T)
  let y : im V := ⟨x.val,memIm x (V := V) trivial⟩
  have one : T.sections (im V) b = 1 := by
    unfold b preferred
    erw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  change germ O.ring.obj (im V) y.val y.property (T.sections _ (T.scalars.scalar (im V) c •
    (show Sections T.obj (im V) from b))) = _
  rw [T.action,T.constants,one,map_one]
  exact mul_one _

end
open HomologicalComplex
section
variable {Y : TopCat.{u}} (S : Y → Prop) {R : Rings Y}
  (s : CentralScalars R) (N : Modules R) {n : ℕ}
  (C : Rows (line R) (Fin (n+1))) (h : Rows.Good C)

abbrev evaluated := ordinary s (Rows.asComplex C h) N

lemma ev_d (k : ℕ) :
    (evaluated s N C h).d k (k+1) = pre s (C.d k) N := by
  change pre s ((Rows.asComplex C h).d (k+1) k) N = _
  rw [Rows.asComplex_d]

lemma evaluate_rows (hs : IsClosed {x | S x}) (a : cs Y ⟶ ihom s (C.pos 0) N)
    (H : ∀ x : Y, (atPoint s N x).Cohomology C (S x)
      (fun c => (vs Y x).map a (element x c))) :
    Nonempty (pushConst S ≅ (evaluated s N C h).homology 1) ∧
      ∀ i, i ≠ 1 → (evaluated s N C h).ExactAt i := by
  let K := evaluated s N C h
  constructor
  · let I := K.homologyIsoSc' 0 1 2 (by simp) (by simp)
    suffices hl : Nonempty (pushConst S ≅ (K.sc' 0 1 2).homology) from ⟨hl.some ≪≫ I.symm⟩
    have e1 : (K.sc' 0 1 2).f = pre s C.first N := ev_d s N C h 0
    have e2 : (K.sc' 0 1 2).g = pre s (C.higher 0) N := ev_d s N C h 1
    apply supportedHomology S hs _ a
    · intro x c; rw [e2]; exact (H x).closed c
    · intro x c; rw [e1]; exact (H x).ker c
    · intro x z; rw [e1,e2]; exact (H x).span z
  · rintro (_|_|k) hi
    · rw [exactAt_iff' _ 0 0 1 (by simp) (by simp),vecExact]
      intro x b hb
      have eq : (K.sc' 0 0 1).g = pre s C.first N := ev_d s N C h 0
      change (vs Y x).map (K.sc' 0 0 1).g b = 0 at hb
      rw [eq] at hb
      exact ⟨0,(map_zero _).trans ((H x).inj b hb).symm⟩
    · contradiction
    · rw [exactAt_iff' _ (k+1) (k+2) (k+3) (by simp) (by simp),vecExact]
      have eq : (K.sc' (k+1) (k+2) (k+3)).g = pre s (C.higher (k+1)) N := ev_d s N C h (k+2)
      have ef : (K.sc' (k+1) (k+2) (k+3)).f = pre s (C.higher k) N := ev_d s N C h (k+1)
      change ∀ x b, (vs Y x).map (K.sc' (k+1) (k+2) (k+3)).g b = 0 →
        ∃ y, (vs Y x).map (K.sc' (k+1) (k+2) (k+3)).f y = b
      rw [eq,ef]
      exact fun x => (H x).exact k
end
open OperatorSpec AnalyticSpec JetSpec
lemma locus_closed {X : TopCat.{u}} {A : ComplexAtlas X} {n : ℕ}
    (e : coordinateChart A (n+1)) (U : Opens X) (h : U ≤ chartDomain e) :
    IsClosed {x : subspace U | e.val x.val 0 = 0} := by
  have ce : Continuous (fun x : U => e.val x.val) :=
    e.val.continuousOn.comp_continuous continuous_subtype_val (fun x => h x.property)
  exact isClosed_eq ((continuous_apply (0 : Fin (n+1))).comp ce) continuous_const

set_option maxHeartbeats 2400000 in
theorem calculate : ordinaryCalculation.{u} := by
  intro X A O n e U h z Z P hz hZ hP T
  let C := rows O U Z P
  let r := actionList O U Z P
  have hg := good O e U Z P h z hz hZ hP
  have sq : Dual.Square C := fun k => (hg k).choose
  obtain ⟨proj, hp⟩ := Dual.mark_projection.{u} r sq
  refine ⟨sheafResolution O U Z P hg, ?_⟩
  let S := fun x : subspace U => e.val x.val 0 = 0
  let a := baseClass O U T ≫ pre (scal O U T) proj (target O U T)
  refine evaluate_rows S (scal O U T) (target O U T) C hg (locus_closed e U h) a ?_
  intro x
  let b := fun c => (vs (subspace U) x).map (baseClass O U T) (element (Y := subspace U) x c)
  have hb (c) : dualUnit O U T x (b c) = germScalar O x.val c := const_eval O U T x c
  have kill (c) (i : Fin n) : (test O U T x).map (r i.succ) (b c) = 0 := by
    apply (dualUnit O U T x).injective
    have eq : r i.succ = right (operatorSheaf O) U (P i).val := by simp [r,actionList,ops]
    rw [eq,map_zero]
    exact (dualUnit_right O U T x (P i).val (b c)).trans
      ((congrArg ((P i).val.val x) (hb c)).trans (kill_constant O e U h P hP x c i))
  have co := hp (test O U T x) (S x) (residue O e U h T x) b
    (normalData O e U h z Z P hz hZ hP T x) kill (fun c => residue_const O e U h T x _ c (hb c))
  unfold a
  rw [CategoryTheory.Functor.map_comp]
  exact co

theorem solution : expected.{u} := via_ordinary solutionComparison calculate
end JointExpansions.AN19.DivisorSol
