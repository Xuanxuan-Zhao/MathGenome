import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_04
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Topology TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19.Weyl
open Bookkeeping CompactSymbolTransform AmplitudeReduction KernelLimit
open private cat from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
variable {n : ℕ} {U : Opens (E n)} {a : Sym n} {m : ℝ}

private def mid (n : ℕ) : Triple n →L[ℝ] Base n :=
  ContinuousLinearMap.prod ((2:ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ _ _ +
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private lemma scaleDirs (ha : IsSymbol U m a) (ds t : List (Base n))
    {z : Base n} (hz : z.1 ∈ U) :
    partials (ds.map (fun v => (2:ℝ)⁻¹ • v) ++ t) a z =
      (2:ℂ)⁻¹ ^ ds.length * partials (ds ++ t) a z := by
  induction ds generalizing z with
  | nil => simp
  | cons v ds ih =>
    have ho := U.isOpen.prod (isOpen_univ (X := E n))
    have h := ho.mem_nhds (show z ∈ _ from ⟨hz,trivial⟩)
    have e : partials (ds.map (fun v => (2:ℝ)⁻¹ • v) ++ t) a =ᶠ[𝓝 z]
        fun w => (2:ℂ)⁻¹ ^ ds.length * partials (ds ++ t) a w :=
      (eventually_mem_set.mpr h).mono fun w hw => ih hw.1
    have d := ((smooth_partials ho ha.2.1 (ds ++ t)).contDiffAt h).differentiableAt (by simp)
    change fderiv ℝ (partials (ds.map (fun v => (2:ℝ)⁻¹ • v) ++ t) a) z ((2:ℝ)⁻¹ • v) = _ * fderiv ℝ (partials (ds ++ t) a) z v
    rw [e.fderiv_eq, fderiv_const_mul d, map_smul, smul_apply,
      Complex.real_smul, smul_eq_mul, List.length_cons, pow_succ]
    push_cast
    ring

private lemma midMem (h : Convex ℝ (U : Set (E n))) {x y : E n}
    (hx : x ∈ U) (hy : y ∈ U) : (2:ℝ)⁻¹ • (x+y) ∈ U := by
  rw [smul_add]
  exact h hx hy (by norm_num) (by norm_num) (by norm_num)

private def xd (l : List (E n)) := l.map fun v => (v,(0:E n))
private def fd (l : List (E n)) := l.map fun v => ((0:E n),v)

private lemma mx (v : E n) : mid n (v,0,0) = (2:ℝ)⁻¹ • (v,(0:E n)) := by
  simp [mid]
private lemma my (v : E n) : mid n (0,v,0) = (2:ℝ)⁻¹ • (v,(0:E n)) := by
  simp [mid]
private lemma mf (v : E n) : mid n (0,0,v) = ((0:E n),v) := by
  simp [mid]

theorem amplitude_order (hu : Convex ℝ (U : Set (E n))) (ha : IsSymbol U m a) :
    IsAmplitude U m (amplitude a) := by
  refine ⟨ha.1,ha.2.1.comp (mid n).contDiff.contDiffOn
    (fun w hw => ⟨midMem hu hw.1 hw.2.1,trivial⟩),?_⟩
  intro K hk ck L hl cl α γ β
  let g := fun z : Base n => (2:ℝ)⁻¹ • (z.1+z.2)
  obtain ⟨C,hC,h⟩ := ha.2.2 (g '' (K ×ˢ L))
    (by rintro _ ⟨z,hz,rfl⟩; exact midMem hu (hk hz.1) (hl hz.2))
    ((ck.prod cl).image (by unfold g; fun_prop)) (α+γ) β
  let ds := xd (coords α ++ coords γ)
  let t := fd (coords β)
  refine ⟨‖(2:ℂ)⁻¹ ^ ds.length‖ * C,by positivity,?_⟩
  intro x hx y hy ξ
  have hz : mid n (x,y,ξ) ∈ (U : Set (E n)) ×ˢ Set.univ :=
    ⟨midMem hu (hk hx) (hl hy),trivial⟩
  rw [show amplitude a = a ∘ mid n from rfl,
    pull_partials (ha.1.prod isOpen_univ) ha.2.1 _ _ _ hz]
  simp only [List.map_append,List.map_map,Function.comp_def,mx,my,mf]
  have eq := scaleDirs ha ds t (z := mid n (x,y,ξ)) hz.1
  simp only [ds,xd,List.map_append,List.map_map,Function.comp_def] at eq
  erw [eq,norm_mul,mul_assoc]
  simp only [ds,xd,List.map_append]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have perm := ((cat α γ).symm.map (fun v => (v,(0:E n)))).append_right t
  simp only [List.map_append] at perm
  erw [partials_perm (ha.1.prod isOpen_univ) ha.2.1 perm hz]
  exact h _ ⟨(x,y),⟨hx,hy⟩,rfl⟩ ξ


private lemma diagonal (ha : IsSymbol U m a) {x : E n} (hx : x ∈ U) (ξ : E n)
    (α : MI n) : term α (amplitude a) (x,ξ) = correction a α (x,ξ) := by
  have e : mid n (x,x,ξ) = (x,ξ) := by
    change ((2:ℝ)⁻¹ • (x+x), ξ) = _
    rw [← two_smul ℝ x, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have hz : (x,ξ) ∈ (U : Set (E n)) ×ˢ Set.univ := ⟨hx,trivial⟩
  have ho := ha.1.prod (isOpen_univ (X := E n))
  unfold term correction
  rw [show amplitude a = a ∘ mid n from rfl, pull_partials ho ha.2.1 _ _ _
    (show mid n (x,x,ξ) ∈ _ by rw [e]; exact hz),e]
  simp only [List.map_append,List.map_map,Function.comp_def,my,mf]
  let s := xd (coords α)
  let t := fd (coords α)
  have eq := partials_perm ho ha.2.1
    (List.perm_append_comm (l₁ := t) (l₂ := s.map (fun v => (2:ℝ)⁻¹ • v))) hz
  rw [scaleDirs ha s t hx,partials_perm ho ha.2.1 (List.perm_append_comm
    (l₁ := s) (l₂ := t)) hz] at eq
  simp only [s,t,xd,fd,List.map_map,Function.comp_def,List.length_map,coords_len] at eq
  rw [eq]
  ring

private lemma restrictEq {V : Set (E n)} {a b : Sym n} (hv : IsOpen V)
    (ha : IsSymbol Set.univ m a) (e : ∀ x ∈ V, ∀ ξ, b (x,ξ) = a (x,ξ)) :
    IsSymbol V m b := by
  refine ⟨hv, (ha.2.1.mono (Set.prod_mono (Set.subset_univ _) (Set.Subset.refl _))).congr
    (fun z hz => e _ hz.1 _),?_⟩
  intro K hk ck α β
  obtain ⟨C,hC,h⟩ := ha.2.2 K (Set.subset_univ _) ck α β
  refine ⟨C,hC,?_⟩
  intro x hx ξ
  have eq : b =ᶠ[𝓝 (x,ξ)] a := by
    filter_upwards [continuousAt_fst.eventually (hv.mem_nhds (hk hx))] with z hz
    exact e _ hz _
  have he (ds : List (Base n)) : partials ds b =ᶠ[𝓝 (x,ξ)] partials ds a := by
    induction ds with
    | nil => exact eq
    | cons v ds ih => exact (ih.fderiv (𝕜 := ℝ)).mono fun w hw => DFunLike.congr_fun hw v
  unfold mixed
  rw [(he _).eq_of_nhds]
  exact h _ hx _


theorem localExpansion : Expected.localExpansion := by
  intro n U m a hu ha
  have hp := amplitude_order hu ha
  obtain ⟨K,hK,_⟩ := distributionLimit (U := U) hp
  refine ⟨hp,K,hK,?_⟩
  intro V hv hc hs
  obtain ⟨X,q,cX,_,hq,he,_⟩ := localization hp _ hs hc
  have eq (x : E n) (hx : x ∈ V) (y : E n) (hy : y ∈ V) :=
    subset_of_mem_nhdsSet he (show (x,y) ∈ closure V ×ˢ closure V from
      ⟨subset_closure hx,subset_closure hy⟩)
  have expn (N : ℕ) (hn : 0 < N) : IsSymbol V (m - N)
      (symbol q - ∑ α ∈ indices n N, correction a α) := by
    refine restrictEq hv (expansion cX cX hq N hn) ?_
    intro x hx ξ
    have e : q =ᶠ[𝓝 (x,x,ξ)] amplitude a := by
      filter_upwards [(hv.prod (hv.prod isOpen_univ)).mem_nhds
        (show (x,x,ξ) ∈ V ×ˢ V ×ˢ Set.univ from ⟨hx,hx,trivial⟩)] with z hz
      exact eq _ hz.1 _ hz.2.1 _
    simp only [remainder,Pi.sub_apply,Finset.sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro α _
    rw [← diagonal ha (hs (subset_closure hx))]
    unfold term
    rw [partials_congr e]
  refine ⟨symbol q,restrictEq hv (reduction cX cX hq).2.2.1 (by intros; rfl),
    fun u v hU hV => localized_action hK cX cX hq u v
      (fun x hx y hy => eq x (hV hx) y (hU hy)),expn,?_⟩
  have one : indices n 1 = {0} := by
    ext α
    rw [AmplitudeTaylor.mem_idx,Finset.mem_singleton]
    simp [degree,Finset.sum_eq_zero_iff,funext_iff]
  have zero : correction a 0 = a := by
    funext z
    have e : coords (0 : MI n) = [] := List.flatMap_eq_nil_iff.mpr (by simp)
    simp [correction,degree,e,partials]
  simpa only [one,Finset.sum_singleton,zero,Nat.cast_one] using expn 1 one_pos


private lemma wordFourier (u : TestSpace U) (l : List (Fin n)) :
    ContDiff ℝ ∞ (l.foldr D ⇑u) ∧ HasCompactSupport (l.foldr D ⇑u) ∧
    ∀ ξ, fourier (l.foldr D ⇑u) ξ = (l.map fun i => (ξ i : ℂ)).prod * fourier u ξ := by
  induction l with
  | nil => exact ⟨u.contDiff,u.hasCompactSupport,fun ξ => by simp⟩
  | cons i l ih =>
    obtain ⟨hs,hc,h⟩ := ih
    refine ⟨contDiff_const.mul ((hs.fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const), (hc.fderiv_apply ℝ _).mul_left,?_⟩
    intro ξ
    have e := (FourierScale.schwartz (n := n) (hc.toSchwartzMap hs)).2.2.2.2.1 i ξ
    rw [List.foldr_cons,List.map_cons,List.prod_cons,mul_assoc,← h]
    exact e

private lemma diffFourier (u : TestSpace U) (α : MI n) :
    ContDiff ℝ ∞ (differential α u) ∧ HasCompactSupport (differential α u) ∧
    ∀ ξ, fourier (differential α u) ξ = (∏ i, (ξ i : ℂ) ^ α i) * fourier u ξ := by
  let b := fun l : List (Fin n) => l.flatMap fun i => List.replicate (α i) i
  obtain ⟨hs,hc,h⟩ := wordFourier u (b (List.finRange n))
  refine ⟨hs,hc,?_⟩
  intro ξ
  have eq (l : List (Fin n)) : ((b l).map fun i => (ξ i : ℂ)).prod =
      (l.map fun i => (ξ i : ℂ) ^ α i).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      unfold b at *
      rw [List.flatMap_cons,List.map_append,List.prod_append,ih]
      simp
  specialize h ξ
  rw [eq,← List.prod_toFinset _ (List.nodup_finRange n),
    show (List.finRange n).toFinset = Finset.univ by ext; simp] at h
  exact h

private lemma invert (f : E n → ℂ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x : E n) : inverseFourier (fourier f) x = f x ∧
    Integrable (fun ξ => wave x ξ * fourier f ξ) := by
  refine ⟨congrFun (FourierScale.schwartz (n := n)
    (hc.toSchwartzMap hs)).2.2.1 x,?_⟩
  have hi : Integrable (fourier f) :=
    test_fourier_int (n := n) ⟨f,hs,hc,Set.subset_univ _⟩
  refine hi.norm.mono' ((show Continuous (wave x) by unfold wave dot; fun_prop).aestronglyMeasurable.mul
    hi.aestronglyMeasurable) ?_
  simp [norm_wave]

theorem differentialAction : Expected.differentialAction := by
  intro n U M c u x
  have hh (α : MI n) := invert _ (diffFourier u α).1 (diffFourier u α).2.1 x
  change coeff n * (∫ ξ, wave x ξ * (polynomial M c (x,ξ) * fourier u ξ)) = _
  have eq (ξ : E n) : wave x ξ * (polynomial M c (x,ξ) * fourier u ξ) =
      ∑ α ∈ indices n (M+1), c α x * (wave x ξ * fourier (differential α u) ξ) := by
    unfold polynomial
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [(diffFourier u α).2.2]
    ring
  simp_rw [eq]
  rw [integral_finsetSum _ (fun α _ => (hh α).2.const_mul (c α x)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [integral_const_mul,mul_left_comm]
  exact congrArg (c α x * ·) (hh α).1


private def coord : E 1 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj 0)
private def momentum : Sym 1 := fun z => coord z.2

private lemma positionOrder : IsSymbol Set.univ 0 (fun z : Base 1 => coord z.1) := by
  let L := ContinuousLinearMap.fst ℝ (E 1) (E 1)
  refine ⟨isOpen_univ,(coord.contDiff.comp L.contDiff).contDiffOn,?_⟩
  intro K _ ck α β
  obtain ⟨C,hC⟩ := ck.exists_bound_of_continuousOn
    ((smooth_partials isOpen_univ coord.contDiff.contDiffOn (coords α)).continuousOn.mono (Set.subset_univ K))
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx ξ
  unfold mixed
  rw [show (fun z : Base 1 => coord z.1) = coord ∘ L from rfl,
    pull_partials isOpen_univ coord.contDiff.contDiffOn L _ _ (Set.mem_univ _),
    List.map_append,List.map_map,List.map_map]
  have he := coords_len β
  cases h : coords β with
  | nil =>
    rw [h,List.length_nil] at he
    rw [List.map_nil,List.append_nil,← show degree β = ∑ i, β i from rfl,← he]
    simp only [Nat.cast_zero,sub_zero,Real.rpow_zero,mul_one]
    simpa [L,Function.comp_def] using (hC x hx).trans (le_max_left C 0)
  | cons v vs =>
    erw [List.map_cons,partials_zero_dir _ _ (List.mem_append_right _ (List.mem_cons.mpr (.inl rfl))),
      Pi.zero_apply,norm_zero]
    exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

private lemma momentumOrder (U : Opens (E 1)) : IsSymbol U 1 momentum := by
  let L := ContinuousLinearMap.snd ℝ (E 1) (E 1)
  refine ⟨U.isOpen,(coord.contDiff.comp L.contDiff).contDiffOn,?_⟩
  intro K _ _ α β
  have he := coords_len β
  have hh (x ξ : E 1) : mixed α β momentum (x,ξ) =
      partials (((coords α).map fun _ => (0:E 1)) ++ coords β) coord ξ := by
    unfold mixed
    rw [show momentum = coord ∘ L from rfl,
      pull_partials isOpen_univ coord.contDiff.contDiffOn L _ _ (Set.mem_univ _)]
    simp [L,Function.comp_def]
  cases h : coords α with
  | cons v vs =>
    refine ⟨0,le_rfl,fun x hx ξ => ?_⟩
    rw [hh,h,List.map_cons,List.cons_append,
      partials_zero_dir _ _ (List.mem_cons_self),Pi.zero_apply,norm_zero,zero_mul]
  | nil =>
    simp only [h,List.map_nil,List.nil_append] at hh
    cases b : coords β with
    | nil =>
      rw [b,List.length_nil] at he
      refine ⟨1,zero_le_one,fun x hx ξ => ?_⟩
      rw [hh,b,← show degree β = ∑ i, β i from rfl,← he,Nat.cast_zero,sub_zero,Real.rpow_one,one_mul]
      change ‖(ξ 0 : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      exact (PiLp.norm_apply_le ξ 0).trans (Real.le_sqrt_of_sq_le (by simp))
    | cons v vs =>
      cases vs with
      | nil =>
        rw [b,List.length_singleton] at he
        refine ⟨‖coord v‖,norm_nonneg _,fun x hx ξ => ?_⟩
        rw [hh,b,← show degree β = ∑ i, β i from rfl,← he,Nat.cast_one,sub_self,Real.rpow_zero,mul_one]
        change ‖fderiv ℝ coord ξ v‖ ≤ _
        rw [coord.hasFDerivAt.fderiv]
      | cons w ws =>
        have ez (ws : List (E 1)) : partials (v::w::ws) coord = 0 := by
          clear b
          induction ws generalizing v w with
          | nil =>
            funext z
            change fderiv ℝ (fun t => fderiv ℝ coord t w) z v = 0
            simp [coord.hasFDerivAt.fderiv]
          | cons i is ih =>
            funext z
            change fderiv ℝ (partials (w::i::is) coord) z v = 0
            rw [ih]
            simp
        refine ⟨0,le_rfl,fun x hx ξ => ?_⟩
        rw [hh,b,ez,Pi.zero_apply,norm_zero,zero_mul]


private lemma xXiOrder (U : Opens (E 1)) : IsAmplitude U 1 (amplitude xXi) := by
  have h : IsSymbol (⊤ : Opens (E 1)) 1 xXi := by
    have h := (C01_02.symbol_rules positionOrder).2.1 (momentumOrder ⊤)
    rw [zero_add] at h
    exact h
  have g := amplitude_order (U := ⊤) convex_univ h
  exact ⟨U.isOpen,g.2.1.mono (Set.prod_mono (Set.subset_univ _)
      (Set.prod_mono (Set.subset_univ _) (Set.Subset.refl _))),
    fun K _ ck L _ cl => g.2.2 K (Set.subset_univ _) ck L (Set.subset_univ _) cl⟩

variable {Ω : Opens (E 1)}
private def posTest (u : TestSpace Ω) : TestSpace Ω :=
  ⟨position u, coord.contDiff.mul u.contDiff, u.hasCompactSupport.mul_left,
    (tsupport_mul_subset_right (f := ⇑coord) (g := ⇑u)).trans u.tsupport_subset⟩

private lemma momentumOp (u : TestSpace Ω) : Op momentum u = D 0 u := by
  obtain ⟨hs,hc,h⟩ := wordFourier u [0]
  funext x
  refine Eq.trans ?_ (invert _ hs hc x).1
  unfold Op
  congr 1
  funext ξ
  rw [h]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rfl

private lemma commutator (u : TestSpace Ω) (x : E 1) :
    D 0 (position u) x = position (D 0 u) x - Complex.I * u x := by
  change -Complex.I * fderiv ℝ (fun y => coord y * u y) x
      (EuclideanSpace.single 0 (1:ℝ)) =
    coord x * (-Complex.I * fderiv ℝ (⇑u) x (EuclideanSpace.single 0 (1:ℝ))) - _
  rw [fderiv_fun_mul coord.differentiableAt (u.contDiff.differentiable (by simp) x),
    coord.hasFDerivAt.fderiv]
  simp [coord]
  ring

open private cutTest cutTest_int cutTest_pairing from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_04

private lemma splitAction {K L : Kernel Ω} (hK : IsAmplitudeKernel (amplitude xXi) K)
    (hL : IsAmplitudeKernel (left momentum) L) (u v : TestSpace Ω) :
    kernelAction K u v = (kernelAction L u (posTest v) + kernelAction L (posTest u) v) / 2 := by
  obtain ⟨χ,hχ⟩ := exists_cutoff 1
  apply tendsto_nhds_unique (hK χ hχ (kernelTensor v u))
  apply (((hL χ hχ (kernelTensor (posTest v) u)).add
    (hL χ hχ (kernelTensor v (posTest u)))).div_const 2).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp := leftAmplitude (U := Ω) (momentumOrder Ω)
  have h₁ := cutTest_int hp (kernelTensor (posTest v) u) hχ (ne_of_gt hε)
  have h₂ := cutTest_int hp (kernelTensor v (posTest u)) hχ (ne_of_gt hε)
  have h₃ := cutTest_int (xXiOrder Ω) (kernelTensor v u) hχ (ne_of_gt hε)
  simp only [cutTest_pairing _ h₁,cutTest_pairing _ h₂,
    cutTest_pairing _ h₃]
  rw [← mul_add,mul_div_assoc,← integral_add h₁ h₂,← integral_div]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  let x := w.1.1
  let y := w.1.2
  let ξ := w.2
  let r := wave (x-y) ξ
  let s := χ (ε • ξ)
  change (r * ((ξ 0 : ℂ) * ((x 0 * v x) * u y)) * s +
    r * ((ξ 0 : ℂ) * (v x * (y 0 * u y))) * s) / 2 =
    r * ((((2:ℝ)⁻¹ • (x+y)) 0 : ℂ) * ξ 0 * (v x * u y)) * s
  simp only [PiLp.smul_apply, PiLp.add_apply,smul_eq_mul]
  push_cast
  ring


private lemma pairedD (u v : TestSpace Ω) :
    Integrable (fun x => D 0 u x * v x) := by
  have hd : ContDiff ℝ ∞ (D 0 u) := (wordFourier u [0]).1
  exact (hd.continuous.mul v.contDiff.continuous).integrable_of_hasCompactSupport
    v.hasCompactSupport.mul_left

theorem symmetricAction : Expected.symmetricAction := by
  intro Ω
  obtain ⟨K,hK,_⟩ := distributionLimit (U := Ω) (xXiOrder Ω)
  have hp := momentumOrder Ω
  obtain ⟨L,hL,_⟩ := distributionLimit (U := Ω) (leftAmplitude hp)
  refine ⟨K,hK,?_⟩
  intro u v
  have e : kernelAction K u v = testPairing
      (fun x => (position (D 0 u) x + D 0 (position u) x) / 2) v := by
    rw [splitAction hK hL,agreement hp hL,agreement hp hL,momentumOp,momentumOp]
    unfold testPairing euclideanVolume
    rw [← integral_add (pairedD u (posTest v)) (pairedD (posTest u) v),← integral_div]
    apply integral_congr_ae
    filter_upwards with x
    change (D 0 u x * position v x + D 0 (position u) x * v x) / 2 = _
    simp only [position]
    ring
  refine ⟨e,e.trans ?_⟩
  have hi : (2 * Complex.I)⁻¹ = -Complex.I / 2 := by
    rw [mul_inv,Complex.inv_I]
    ring
  congr 1
  funext x
  rw [commutator,hi]
  ring

end JointExpansions.AN19.Weyl

