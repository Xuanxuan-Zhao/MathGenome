import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DKinkZeros
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace JointTopology.Kink
open DoubleData Filter Set
open scoped ContDiff Topology
variable {m : ℕ} [NeZero m] {θ : ℝ → ℝ} {w : X m}

private def mix (t : ℝ) (a b : X m) := (1-t) • a + t • b

private lemma via (j : Fin m) (hj : j ≠ 0) (a : X m) (ha : a ≠ 0) :
    ∃ b : X m, (∀ t, mix t (axis m 1) b ≠ 0) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → mix t b a ≠ 0 := by
  let c : ℝ := if a j < 0 then -1 else 1
  have hc : c ≠ 0 := by unfold c; split <;> norm_num
  refine ⟨Pi.single j c, ?_, ?_⟩
  · intro t h
    have e := congrFun h j
    simp [mix,axis,hj,hc] at e
    simpa [mix,axis,e] using congrFun h 0
  intro t ht ht' h
  rcases ht'.eq_or_lt with rfl|hlt
  · simp [mix,ha] at h
  have e := congrFun h j
  simp [mix,c] at e
  split at e
  · rename_i hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht hn.le]
  · rename_i hn
    nlinarith [mul_nonneg ht (le_of_not_gt hn)]

private def stepAt (r : ℝ) (x : X m) := Real.smoothTransition (radiusSq x - r)

omit [NeZero m] in
private lemma stepSmooth (r : ℝ) : ContDiff ℝ ∞ (stepAt r (m := m)) :=
  Real.smoothTransition.contDiff.comp (smoothRadius.sub contDiff_const)

omit [NeZero m] in
private lemma lo {r : ℝ} {x : X m} (h : radiusSq x ≤ r) : stepAt r x = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

omit [NeZero m] in
private lemma hi {r : ℝ} {x : X m} (h : r + 1 ≤ radiusSq x) : stepAt r x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

omit [NeZero m] in
private lemma shrink {x : X m} (hx : x ∈ disk m) (r : ℝ) :
    stepAt r x • x ∈ disk m := by
  have h₁ : 0 ≤ stepAt r x := Real.smoothTransition.nonneg _
  have h₂ : stepAt r x ≤ 1 := Real.smoothTransition.le_one _
  apply le_trans _ (show radiusSq x ≤ 3600 from hx)
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

private lemma interpolate (j : Fin m) (hj : j ≠ 0) (s : X m → X m)
    (hs : ∀ x ∈ disk m, ContDiffAt ℝ ∞ s x ∧ s x ≠ 0) :
    ∃ n : X m → X m, ∀ x ∈ disk m, ContDiffAt ℝ ∞ n x ∧
      (2500 < radiusSq x → n x = s x) ∧
      (radiusSq x < 40 → n x = axis m 1) ∧ n x ≠ 0 := by
  obtain ⟨b,hb,hba⟩ := via j hj (s 0) (hs 0 (by simp [disk,radiusSq])).2
  let p := fun x : X m => stepAt 80 x • x
  refine ⟨fun x => mix (stepAt 60 x) (mix (stepAt 40 x) (axis m 1) b) (s (p x)), ?_⟩
  intro x hx
  have h := hs (p x) (shrink hx 80)
  refine ⟨?_,?_,?_,?_⟩
  · have hp : ContDiffAt ℝ ∞ p x := (stepSmooth 80).contDiffAt.smul contDiffAt_id
    have hc : ContDiffAt ℝ ∞ (fun y => s (p y)) x := h.1.comp x hp
    have h₁ := (stepSmooth (m := m) 40).contDiffAt (x := x)
    have h₂ := (stepSmooth (m := m) 60).contDiffAt (x := x)
    unfold mix
    exact ((contDiffAt_const.sub h₂).smul (((contDiffAt_const.sub h₁).smul contDiffAt_const).add (h₁.smul contDiffAt_const))).add (h₂.smul hc)
  · intro e
    simp [mix,p,hi (r := 60) (by linarith : 60+1 ≤ radiusSq x),
      hi (r := 80) (by linarith : 80+1 ≤ radiusSq x)]
  · intro e
    simp [mix,lo e.le,lo (by linarith : radiusSq x ≤ 60)]
  by_cases e : radiusSq x ≤ 60
  · simpa [mix,lo e] using hb (stepAt 40 x)
  by_cases e' : 60+1 ≤ radiusSq x
  · simpa [mix,hi e'] using h.2
  have he : mix (stepAt 40 x) (axis m 1) b = b := by
    simp [mix,hi (by linarith : 40+1 ≤ radiusSq x)]
  dsimp only
  rw [he,show p x = 0 by simp [p,lo (by linarith : radiusSq x ≤ 80)]]
  exact hba _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

private lemma outside (hm : model θ 3 w) {x a : X m} (hx : 40 ≤ radiusSq x)
    (ha : a ≠ 0) : (tangentRange (F θ 3 w) x).mkQ (0,a) ≠ 0 := by
  let L := (ContinuousLinearMap.id ℝ (X m)).prod (0 : X m →L[ℝ] X m)
  have e : F θ 3 w =ᶠ[𝓝 x] L := by
    filter_upwards [smoothRadius.continuous.continuousAt.eventually
      (lt_mem_nhds (by linarith : 4*(3:ℝ)^2 < radiusSq x))] with y hy
    exact hm.2.1 y (le_of_lt hy)
  intro h
  obtain ⟨v,hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  change fderiv ℝ (F θ 3 w) x v = (0,a) at hv
  rw [e.fderiv_eq,L.fderiv] at hv
  exact ha (congrArg Prod.snd hv.symm)

private lemma extend (j : Fin m) (hj : j ≠ 0) (hm : model θ 3 w)
    (hn : normalModel θ 3 w) : extendsNormal θ w := by
  refine ⟨hn,?_⟩
  intro s hs
  obtain ⟨n,h⟩ := interpolate j hj s hs
  refine ⟨fun x => (0,n x),?_⟩
  intro x hx
  obtain ⟨hd,hb,he,hne⟩ := h x hx
  refine ⟨contDiffAt_const.prodMk hd,fun e => by simp [hb e],fun e => by simp [normalE,he e],?_⟩
  dsimp only
  have hr := Real.sq_sqrt root_bounds.1.le
  by_cases hi : radiusSq x < 40
  · rw [he hi]
    change sectionE (F θ 3 w) x = 0 ↔ _
    rw [hn.1 x]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans hr.symm)).imp
        (congrArg (axis m)) (congrArg (axis m))
    rintro (e|e)
    · exact ⟨_,hr,e⟩
    · exact ⟨_,(neg_sq _).trans hr,e⟩
  refine iff_of_false (outside hm (le_of_not_gt hi) hne) ?_
  rintro (rfl|rfl) <;> rw [radius_axis] at hi <;> nlinarith [root_bounds.2]

private lemma compactDisk (m : ℕ) : IsCompact (disk m) := by
  apply (isCompact_closedBall (0 : X m) 60).of_isClosed_subset
    (isClosed_le smoothRadius.continuous continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  have he : x i ^ 2 ≤ radiusSq x :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  change radiusSq x ≤ 3600 at hx
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

private lemma scale (hm : model θ 3 w) {V : Set (X m × X m)} (hV : V ∈ 𝓝 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ disk m, d • (x,(0 : X m)) ∈ V ∧ d • F θ 3 w x ∈ V := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hV
  let P := fun x : X m => (x,(0 : X m))
  have hc : Continuous P := continuous_id.prodMk continuous_const
  obtain ⟨B,hB,hb⟩ := (((compactDisk m).image hc).union
    ((compactDisk m).image hm.1.continuous)).isBounded.exists_pos_norm_le
  let d := r / (2*B)
  have hd : 0 < d := by unfold d; positivity
  have h (z) (hz : z ∈ P '' disk m ∪ F θ 3 w '' disk m) : d • z ∈ V := by
    apply hsub
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hd.le]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hb z hz) hd.le)
    unfold d
    field_simp
    linarith
  exact ⟨d,hd,fun x hx => ⟨h _ (.inl ⟨x,hx,rfl⟩), h _ (.inr ⟨x,hx,rfl⟩)⟩⟩

universe u v
private lemma insertModel {M : Type u} {N : Type v} (f : M → N) (u : X m → M)
    (v : X m × X m → N) (V : Set (X m × X m)) (hV : V ∈ 𝓝 0) (hv : InjOn v V)
    (sheet : ∀ z ∈ V, ∀ p, f p = v z ↔ z.2 = 0 ∧ p = u z.1)
    (hm : model θ 3 w) (hn : extendsNormal θ w) : insertion f u v V θ w := by
  classical
  obtain ⟨d,hd,H⟩ := scale hm hV
  let U := fun x : X m => u (d • x)
  let G := fun x : X m => v (d • F θ 3 w x)
  have old (x) (hx : x ∈ disk m) : f (U x) = v (d • (x, (0 : X m))) :=
    (sheet _ (H x hx).1 _).mpr ⟨smul_zero _,rfl⟩
  have unique (x) (hx : x ∈ disk m) (p) (e : f p = f (U x)) : p = U x :=
    ((sheet _ (H x hx).1 _).mp (e.trans (old x hx))).2
  have inj : InjOn U (disk m) := by
    intro x hx y hy he
    have he' := hv (H x hx).1 (H y hy).1
      ((old x hx).symm.trans ((congrArg f he).trans (old y hy)))
    exact congrArg Prod.fst (smul_right_injective _ hd.ne' he')
  have isolated (x) (hx : x ∈ disk m) (p) (e : f p = G x) : p = U x := by
    obtain ⟨hz,hp⟩ := (sheet _ (H x hx).2 _).mp e
    change d • (F θ 3 w x).2 = 0 at hz
    have hzero := smul_right_injective (X m) hd.ne' (hz.trans (smul_zero d).symm)
    have ha : a θ 3 x = 0 := by simpa [F] using congrFun hzero 0
    have he : (F θ 3 w x).1 = x := by
      ext i
      by_cases h : i = 0 <;> simp [F,h,ha]
    change p = u (d • (F θ 3 w x).1) at hp
    rw [he] at hp
    exact hp
  let g := fun p => if p ∈ U '' disk m then G (Function.invFunOn U (disk m) p) else f p
  have inside (x) (hx : x ∈ disk m) : g (U x) = G x := by
    simp only [g,ite_eq_left (mem_image_of_mem U hx),inj.leftInvOn_invFunOn hx]
  have out (p) (hp : p ∉ U '' disk m) : g p = f p := ite_eq_right hp
  have plus : axis m 1 ∈ disk m := by norm_num [disk,radius_axis]
  have minus : axis m (-1) ∈ disk m := by norm_num [disk,radius_axis]
  have ab : U (axis m 1) ≠ U (axis m (-1)) := by
    intro e
    have he := congrFun (inj plus minus e) 0
    norm_num [axis] at he
  have pair : DoublePair g (U (axis m 1)) (U (axis m (-1))) := by
    refine ⟨ab,?_⟩
    rw [inside _ plus,inside _ minus]
    have he := ((hm.2.2.2.1 (axis m 1) (axis m (-1))).mpr (.inl ⟨rfl,rfl⟩)).2
    unfold G
    rw [he]
  refine ⟨hm,hn,d,hd,g,?_,out,ab,fun e => ab (unique _ minus _ e),?_⟩
  · intro x hx
    refine ⟨(H x hx).1,(H x hx).2,inside x hx,?_⟩
    intro h
    change g (U x) = f (U x)
    rw [inside x hx,old x hx]
    unfold G
    rw [hm.2.1 x (by linarith)]
  intro p q
  change DoublePair g p q ↔ DoublePair f p q ∨
    (p = U (axis m 1) ∧ q = U (axis m (-1))) ∨ (p = U (axis m (-1)) ∧ q = U (axis m 1))
  constructor
  · rintro ⟨hne,e⟩
    by_cases hp : p ∈ U '' disk m
    · obtain ⟨x,hx,rfl⟩ := hp
      rw [inside x hx] at e
      by_cases hq : q ∈ U '' disk m
      · obtain ⟨y,hy,rfl⟩ := hq
        rw [inside y hy] at e
        have hxy : DoublePair (F θ 3 w) x y :=
          ⟨fun eq => hne (congrArg U eq),smul_right_injective _ hd.ne' (hv (H x hx).2 (H y hy).2 e)⟩
        right
        exact ((hm.2.2.2.1 x y).mp hxy).imp (And.imp (congrArg U) (congrArg U))
          (And.imp (congrArg U) (congrArg U))
      rw [out q hq] at e
      exact (hne (isolated x hx q e.symm).symm).elim
    rw [out p hp] at e
    by_cases hq : q ∈ U '' disk m
    · obtain ⟨y,hy,rfl⟩ := hq
      rw [inside y hy] at e
      exact (hne (isolated y hy p e)).elim
    exact .inl ⟨hne,e.trans (out q hq)⟩
  rintro (⟨hne,e⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · have hp : p ∉ U '' disk m := by
      rintro ⟨x,hx,rfl⟩
      exact hne (unique x hx q e.symm).symm
    have hq : q ∉ U '' disk m := by
      rintro ⟨y,hy,rfl⟩
      exact hne (unique y hy p e)
    exact ⟨hne,by rw [out p hp,out q hq,e]⟩
  · exact pair
  · exact ⟨ab.symm,pair.2.symm⟩

theorem localKink : localKinkType := by
  intro m _ hm M N f u v V hV hv sheet
  obtain ⟨θ,hθ⟩ := cutoff
  let j : Fin m := ⟨1,hm⟩
  have hj : j ≠ 0 := by simp [j,Fin.ext_iff]
  have hr : (2:ℝ) < 3 := by norm_num
  obtain ⟨h₁,h₂⟩ := kink hm hθ hr
  obtain ⟨hw,hc⟩ := h₂ j hj
  obtain ⟨_,n₁,n₂⟩ := normalZeros hm hθ hr
  obtain ⟨_,_,_,nw,hneg,_⟩ := n₂ j hj
  refine ⟨root_bounds.1,root_bounds.2,θ,reflect j,hθ,
    insertModel f u v V hV hv sheet h₁ (extend j hj h₁ n₁),
    insertModel f u v V hV hv sheet hw (extend j hj hw nw),?_,hc,?_⟩
  · exact Real.sign_apply_eq_of_ne_zero _ h₁.2.2.2.2.2
  intro he t ht
  have h : indexE θ 3 (1 : X m) (axis m t) = 1 := by
    simpa using (n₁.2 t ht).2.2.2.2 he
  exact ⟨h,by rw [hneg t ht,h]⟩

open Matrix
omit [NeZero m] in
private lemma appendDet (A B : Block m) (J : Matrix (Fin m) (Fin m) ℝ) :
    (joinFrames A (B * J)).det = (joinFrames A B).det * J.det := by
  let D := fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ)
    (0 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin m) (Fin m) ℝ) J
  have h : joinFrames A B * D = joinFrames A (B * J) := by
    ext i j
    cases j <;> simp [D,joinFrames,Matrix.mul_apply,Fintype.sum_sum_type,fromBlocks,Matrix.one_apply]
  rw [← h,Matrix.det_mul]
  simp [D,det_fromBlocks_zero₂₁]

omit [NeZero m] in
private lemma flatQ {H : X m → Y m} {x : X m}
    (h : H =ᶠ[𝓝 x] fun y => (y,0)) (v : Y m) :
    (tangentRange H x).mkQ v = (tangentRange H x).mkQ (0,v.2) := by
  let L := (ContinuousLinearMap.id ℝ (X m)).prod (0 : X m →L[ℝ] X m)
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨v.1,?_⟩
  change fderiv ℝ H x v.1 = _
  have e : H =ᶠ[𝓝 x] L := h
  rw [e.fderiv_eq,L.fderiv]
  apply Prod.ext <;> simp [L]

private lemma transportNormal {H G : X m → Y m} {s : ℝ}
    (old : ∀ x ∈ disk m, H =ᶠ[𝓝 x] fun y => (y,0))
    (new : ∀ x ∈ disk m, G =ᶠ[𝓝 x] F θ 3 w)
    (hm : model θ 3 w) (hn : extendsNormal θ w)
    (hs : Even m → ∀ t : ℝ, t^2 = rootSq → indexE θ 3 w (axis m t) = s) :
    normalChange H G s := by
  intro r hr
  obtain ⟨n,hn'⟩ := hn.2 (fun y => (r y).2) (by
    intro x hx
    refine ⟨(hr x hx).1,fun h => (hr x hx).2 ?_⟩
    rw [flatQ (old x hx),h]
    exact map_zero (tangentRange H x).mkQ)
  refine ⟨n,?_,?_⟩
  · intro x hx
    obtain ⟨hc,hb,_,hz⟩ := hn' x hx
    refine ⟨hc,?_,?_⟩
    · intro h
      have he : G =ᶠ[𝓝 x] fun y => (y,0) := by
        filter_upwards [new x hx,smoothRadius.continuous.continuousAt.eventually
          (lt_mem_nhds h)] with y hy hy'
        exact hy.trans (hm.2.1 y (by change 2500 < radiusSq y at hy'; linarith))
      exact ⟨(old x hx).trans he.symm,by rw [hb h,flatQ he (r x)]⟩
    unfold tangentRange
    rw [(new x hx).fderiv_eq]
    exact hz
  intro t ht
  have hi : radiusSq (axis m t) < 40 := by rw [radius_axis,ht]; linarith [root_bounds.2]
  have hd : axis m t ∈ disk m := show radiusSq _ ≤ 3600 by linarith
  obtain ⟨he,hc,_,hj,_⟩ := hn.1.2 t ht
  refine ⟨_,⟨coords w,hc,?_,?_,hj,?_⟩,fun h => hs h t ht⟩
  · ext i
    by_cases ei : i = 0 <;> simp only [coords,denom_axis,axis_zero] <;>
      simp [axis,ei,← sq,root_eq.mp ht]
  · filter_upwards [he,smoothRadius.continuous.continuousAt.eventually
      (gt_mem_nhds hi)] with y hy hy'
    change radiusSq y < 40 at hy'
    have hy'' : y ∈ disk m := show radiusSq _ ≤ 3600 by linarith
    unfold basisDet frame tangentRange
    rw [(new y hy'').fderiv_eq,(hn' y hy'').2.2.1 hy']
    exact hy
  change orderedSign _ (qFrame m * jac w (axis m t)) = indexE θ 3 w _
  unfold orderedSign
  rw [appendDet]
  unfold frame
  rw [(new _ hd).fderiv_eq]
  rfl

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {A : SmoothAtlas (X m) M} {B : SmoothAtlas (Y m) N} {f g : M → N}
  {e : OpenPartialHomeomorph (X m) M} {c : OpenPartialHomeomorph (Y m) N}

omit [NeZero m] in
private lemma transferImmersion (hf : immerses A B f) (p : M) (h : g =ᶠ[𝓝 p] f) :
    ∃ e ∈ A.charts, ∃ c ∈ B.charts, ∃ (d : ℝ) (x : X m),
    0 < d ∧ d • x ∈ e.source ∧ e (d • x) = p ∧
    (∀ᶠ y in 𝓝 x, g (e (d • y)) ∈ c.target) ∧
    ContDiffAt ℝ ∞ (written e c d g) x ∧ Function.Injective (fderiv ℝ (written e c d g) x) := by
  obtain ⟨a,ha,b,hb,d,x,hd,hx,rfl,ht,hc,hi⟩ := hf p
  have hu : ContinuousAt (fun y : X m => a (d • y)) x :=
    (a.continuousAt hx).comp (show ContinuousAt (fun y : X m => d • y) x by fun_prop)
  have he : ∀ᶠ y in 𝓝 x, g (a (d • y)) = f (a (d • y)) := hu.eventually h
  have he' : written a b d g =ᶠ[𝓝 x] written a b d f := by
    filter_upwards [he] with y hy
    simp only [written,hy]
  refine ⟨a,ha,b,hb,d,x,hd,hx,rfl,?_,hc.congr_of_eventuallyEq he',?_⟩
  · filter_upwards [he,ht] with y hy ht'
    rwa [hy]
  rwa [he'.fderiv_eq]

omit [NeZero m] [TopologicalSpace N] in
private lemma offCore [T2Space M] {d : ℝ} (hd : 0 < d)
    (hu : ∀ x ∈ disk m, d • x ∈ e.source)
    (hb : ∀ x ∈ disk m, 36 < radiusSq x → g (e (d • x)) = f (e (d • x)))
    (ho : ∀ p, p ∉ (fun x : X m => e (d • x)) '' disk m → g p = f p) :
    (∀ p, p ∉ (fun x : X m => e (d • x)) '' disk m → g =ᶠ[𝓝 p] f) ∧
    ∀ x ∈ disk m, 36 < radiusSq x → g =ᶠ[𝓝 (e (d • x))] f := by
  let U := fun x : X m => e (d • x)
  let K : Set (X m) := {x | radiusSq x ≤ 36}
  have sub : K ⊆ disk m := fun _ h => le_trans h (by norm_num : (36:ℝ) ≤ 3600)
  have hk : IsCompact K := (compactDisk m).of_isClosed_subset
    (isClosed_le smoothRadius.continuous continuous_const) sub
  have hc : ContinuousOn U K := by
    intro x hx
    exact ((e.continuousAt (hu x (sub hx))).comp
      (show ContinuousAt (fun y : X m => d • y) x by fun_prop)).continuousWithinAt
  have main (p) (hp : p ∉ U '' K) : g =ᶠ[𝓝 p] f := by
    filter_upwards [(hk.image_of_continuousOn hc).isClosed.isOpen_compl.mem_nhds hp] with q hq
    by_cases h : q ∈ U '' disk m
    · obtain ⟨x,hx,rfl⟩ := h
      exact hb x hx (lt_of_not_ge fun h => hq ⟨x,h,rfl⟩)
    exact ho q h
  refine ⟨fun p hp => main p (fun h => hp (image_mono sub h)),?_⟩
  intro x hx hx'
  apply main
  rintro ⟨y,hy,eq⟩
  have ey : y = x := smul_right_injective _ hd.ne' (e.injOn (hu _ (sub hy)) (hu _ hx) eq)
  exact hx'.not_ge (ey ▸ (show radiusSq y ≤ 36 from hy))

private lemma specializeInsertion [T2Space M] {V : Set (Y m)} {s : ℝ}
    (hf : immerses A B f) (he : e ∈ A.charts) (hc : c ∈ B.charts)
    (hv : IsOpen V) (hv' : V ⊆ c.source)
    (hu : ∀ x : X m, (x,0) ∈ V → x ∈ e.source)
    (sheet : ∀ z ∈ V, ∀ p, f p = c z ↔ z.2 = 0 ∧ p = e z.1)
    (h : insertion f e c V θ w)
    (hs : Even m → ∀ t : ℝ, t^2 = rootSq → indexE θ 3 w (axis m t) = s) :
    surgery A B f e c V (crossing θ 3 w) s := by
  obtain ⟨hm,hn,d,hd,g,hin,hout,_,hne,hpairs⟩ := h
  let U := fun x : X m => e (d • x)
  let H := written e c d f
  let G := written e c d g
  have hvx (x) (hx : x ∈ disk m) : (d • x,(0 : X m)) ∈ V := by
    simpa using (hin x hx).1
  have hux (x) (hx : x ∈ disk m) : d • x ∈ e.source := hu _ (hvx x hx)
  obtain ⟨outside,collar⟩ := offCore (g := g) (f := f) hd hux
    (fun x hx => (hin x hx).2.2.2) hout
  have old (x) (hx : x ∈ disk m) : H =ᶠ[𝓝 x] fun y => (y,0) := by
    have hp : ContinuousAt (fun y : X m => (d • y,(0 : X m))) x := by fun_prop
    filter_upwards [hp.eventually (hv.eventually_mem (hvx x hx))] with y hy
    have hfy : f (e (d • y)) = c (d • y,0) := (sheet _ hy _).mpr ⟨rfl,rfl⟩
    simp only [H,written,hfy,c.left_inv (hv' hy),Prod.smul_mk,inv_smul_smul₀ hd.ne',smul_zero]
  have actual (x) (hx : x ∈ disk m) :
      ∀ᶠ y in 𝓝 x, g (U y) = c (d • F θ 3 w y) ∧ d • F θ 3 w y ∈ V := by
    by_cases h : radiusSq x < 3600
    · filter_upwards [smoothRadius.continuous.continuousAt.eventually (gt_mem_nhds h)] with y hy
      have hy' : y ∈ disk m := (show radiusSq y < 3600 from hy).le
      exact ⟨(hin y hy').2.2.1,(hin y hy').2.1⟩
    have h' : 36 < radiusSq x := by linarith
    have hU : ContinuousAt U x := (e.continuousAt (hux x hx)).comp
      (show ContinuousAt (fun y : X m => d • y) x by fun_prop)
    have hp : ContinuousAt (fun y : X m => (d • y,(0 : X m))) x := by fun_prop
    filter_upwards [hU.eventually (collar x hx h'),hp.eventually (hv.eventually_mem (hvx x hx)),
      smoothRadius.continuous.continuousAt.eventually (lt_mem_nhds h')] with y hy hvy hry
    change g (U y) = f (U y) at hy
    change 36 < radiusSq y at hry
    rw [hy,hm.2.1 y (by linarith),Prod.smul_mk,smul_zero]
    exact ⟨(sheet _ hvy _).mpr ⟨rfl,rfl⟩,hvy⟩
  have new (x) (hx : x ∈ disk m) : G =ᶠ[𝓝 x] F θ 3 w := by
    filter_upwards [actual x hx] with y hy
    change d⁻¹ • c.symm (g (U y)) = _
    rw [hy.1,c.left_inv (hv' hy.2),inv_smul_smul₀ hd.ne']
  have hg : immerses A B g := by
    intro p
    by_cases hp : p ∈ U '' disk m
    · obtain ⟨x,hx,rfl⟩ := hp
      refine ⟨e,he,c,hc,d,x,hd,hux _ hx,rfl,?_,
        hm.1.contDiffAt.congr_of_eventuallyEq (new x hx),?_⟩
      · filter_upwards [actual x hx] with y hy
        change g (U y) ∈ _
        rw [hy.1]
        exact c.map_source (hv' hy.2)
      change Function.Injective (fderiv ℝ G x)
      rw [(new x hx).fderiv_eq]
      exact hm.2.2.1 x
    exact transferImmersion hf p (outside p hp)
  have frames (t : ℝ) (ht : t^2 = 1) : frame G (axis m t) = frame (F θ 3 w) (axis m t) := by
    unfold frame
    rw [(new _ (by simp [disk,radius_axis,ht])).fderiv_eq]
  refine ⟨d,hd,g,hg,?_,outside,hne,(hpairs _ _).mpr (.inr (.inl ⟨rfl,rfl⟩)),hpairs,?_,?_,
    transportNormal old new hm hn hs⟩
  · intro x hx
    exact ⟨hux x hx,⟨_,(hin x hx).2.1,(hin x hx).2.2.1.symm⟩,hvx x hx,old x hx,collar x hx⟩
  · change (joinFrames (frame G _) (frame G _)).det ≠ 0
    rw [frames 1 (by norm_num),frames (-1) (by norm_num)]
    exact hm.2.2.2.2.2
  · change orderedSign (frame G _) (frame G _) = _
    rw [frames 1 (by norm_num),frames (-1) (by norm_num)]
    rfl

theorem smoothKink : smoothKinkType := by
  intro m _ hm M N _ _ _ A B f hf e he c hc V hv h0 hv' hu sheet
  obtain ⟨_,_,θ,w,_,h₁,h₂,hb,hw,hs⟩ := localKink hm f e c V (hv.mem_nhds h0)
    (c.injOn.mono hv') sheet
  refine ⟨_,hb,specializeInsertion hf he hc hv hv' hu sheet h₁ (fun h t ht => (hs h t ht).1),?_⟩
  rw [← hw]
  exact specializeInsertion hf he hc hv hv' hu sheet h₂ (fun h t ht => (hs h t ht).2)

end JointTopology.Kink
