import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_UNBOUNDED
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts

noncomputable section
open Filter Topology TopologicalSpace
namespace FourVolumes.AN05.Axes
variable {n d : ℕ}

def line (i : Fin n) (t : ℂ) : Cn n := fun j => if j = i then t else 0

lemma line_diff (i : Fin n) : Differentiable ℂ (line i) := by
  apply differentiable_pi.mpr
  intro j
  by_cases h : j = i
  · simp [line,h]
  · simp [line,h]

lemma line_mem (i : Fin n) (t : ℂ) : line i t ∈ locus n := by
  intro j k hjk
  by_cases h : j = i
  · subst j
    simp [line, Ne.symm hjk]
  · simp [line,h]

lemma on_line {x : Cn n} (hx : x ∈ locus n) {i : Fin n} (hi : x i ≠ 0) :
    line i (x i) = x := by
  funext j
  by_cases h : j = i
  · simp [line,h]
  · simp [line,h,(mul_eq_zero.mp (hx j i h)).resolve_right hi]

lemma regular {x : Cn n} (hx : x ∈ locus n) (i : Fin n) (hi : x i ≠ 0 ∨ n = 1) :
    ReducedRegularAt (locus n) x 1 := by
  let U : Set (Cn n) := {z | z i ≠ 0 ∨ n = 1}
  have o : IsOpen U := (isOpen_ne.preimage (continuous_apply i)).union
    (isOpen_const)
  let g : Cn 1 → Cn n := fun z => line i (z 0)
  have hg : Differentiable ℂ g := (line_diff i).comp (differentiable_apply 0)
  refine ⟨hx,U,g ⁻¹' U,fun z _ => z i,g,hi,(holomorphicMapIff o).2
    (differentiable_pi.mpr fun _ => differentiable_apply i).differentiableOn,
    (holomorphicMapIff (o.preimage hg.continuous)).2 hg.differentiableOn,?_⟩
  have E : ∀ z ∈ U ∩ locus n, g (fun _ => z i) = z := by
    rintro z ⟨h,hz⟩
    rcases (show z i ≠ 0 ∨ n = 1 from h) with h|rfl
    · exact on_line hz h
    · funext j
      simp [g,line,Subsingleton.elim j i]
  refine ⟨fun z hz => show g (fun _ => z i) ∈ U by rw [E z hz]; exact hz.1,
    fun z hz => ⟨hz,line_mem _ _⟩,E,fun z _ => ?_⟩
  funext j
  simp [g,line,Subsingleton.elim j (0 : Fin 1)]

lemma nearby (i : Fin n) {U : Set (Cn n)} (h : U ∈ 𝓝 0) :
    ∃ z ∈ U, z ∈ locus n ∧ z i ≠ 0 := by
  have H : ∀ᶠ t in 𝓝[≠] (0 : ℂ), line i t ∈ U := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (line_diff i).continuous.continuousAt.preimage_mem_nhds
      (by rw [show line i 0 = 0 by ext; simp [line]]; exact h)
  obtain ⟨t,ht,hn⟩ := (H.and self_mem_nhdsWithin).exists
  exact ⟨_,ht,line_mem _ _,by simpa [line] using (show t ≠ 0 from hn)⟩

lemma rank_bound {F : Cn d → ℂ} {G : ℂ → Cn d} {a : Cn d}
    (h : DifferentiableAt ℂ F a) (k : DifferentiableAt ℂ G (F a))
    (e : G ∘ F =ᶠ[𝓝 a] id) : d ≤ 1 := by
  have E := (k.hasFDerivAt.comp a h.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℂ) a).congr_of_eventuallyEq e)
  have L : Function.LeftInverse (fderiv ℂ G (F a)) (fderiv ℂ F a) :=
    fun v => DFunLike.congr_fun E v
  simpa [Cn] using LinearMap.finrank_le_finrank_of_injective
    (f := (fderiv ℂ F a).toLinearMap) L.injective

lemma punctured [NeZero n] {x : Cn n} (hx : x ∈ locus n)
    {U : Set (Cn n)} (hu : U ∈ 𝓝 x) :
    ∃ z ∈ U, z ∈ locus n ∧ ∃ i, z i ≠ 0 := by
  by_cases h : x = 0
  · subst x
    obtain ⟨z,hz,k,e⟩ := nearby (0 : Fin n) hu
    exact ⟨z,hz,k,0,e⟩
  refine ⟨x,mem_of_mem_nhds hu,hx,?_⟩
  by_contra! E
  exact h (funext E)

lemma regular_bound [NeZero n] {x : Cn n} {Z : Set (Cn n)}
    (E : ∀ᶠ z in 𝓝 x, z ∈ Z ↔ z ∈ locus n)
    (H : ReducedRegularAt Z x d) : d ≤ 1 := by
  obtain ⟨hx,U,V,f,g,hU,hf,hg,F,G,A,R⟩ := H
  obtain ⟨W,w,o,p⟩ := mem_nhds_iff.mp E
  obtain ⟨z,⟨zu,zw⟩,hz,i,hi⟩ := punctured (E.self_of_nhds.mp hx)
    (inter_mem (hf.1.mem_nhds hU) (o.mem_nhds p))
  have zv := F (show z ∈ U ∩ Z from ⟨zu,(w zw).mpr hz⟩)
  have L : g (f z) = z := A ⟨zu,(w zw).mpr hz⟩
  have D := ((holomorphicMapIff hg.1).mp hg).differentiableAt (hg.1.mem_nhds zv)
  have B := ((holomorphicMapIff hf.1).mp hf).differentiableAt (hf.1.mem_nhds zu)
  apply rank_bound (F := fun y => g y i) (G := f ∘ line i) (a := f z)
    ((show Differentiable ℂ (fun u : Cn n => u i) from differentiable_apply i).differentiableAt.comp _ D)
  · apply DifferentiableAt.comp _ _ ((line_diff i).differentiableAt)
    rwa [L,on_line hz hi]
  · have C : Tendsto g (𝓝 (f z)) (𝓝 z) := by simpa only [L] using (show Tendsto g (𝓝 (f z)) (𝓝 (g (f z))) from D.continuousAt)
    filter_upwards [hg.1.eventually_mem zv,C.eventually (o.eventually_mem zw),
      ((continuous_apply i).tendsto z |>.comp C).eventually (isOpen_ne.eventually_mem hi)]
      with y yv yw yi
    change f (line i (g y i)) = y
    rw [on_line ((w yw).mp (G yv).2) yi,R yv]

theorem dimension : dimensionType := by
  intro n inst x hx S h
  constructor
  · refine ⟨locus n,h,frequently_iff.mpr fun {U} hu => ?_⟩
    obtain ⟨z,hz,l,i,k⟩ := punctured hx hu
    exact ⟨z,hz,regular l i (.inl k)⟩
  · rintro d ⟨Z,hZ,H⟩
    have E : ∀ᶠ z in 𝓝 x, z ∈ Z ↔ z ∈ locus n :=
      (Germ.coe_eq.mp (hZ.trans h.symm)).mono fun _ e => Iff.of_eq e
    obtain ⟨z,r,e⟩ := (H.and_eventually (eventually_eventually_nhds.mpr E)).exists
    exact regular_bound e r

theorem singular : singularType := by
  intro n hn d H
  obtain ⟨_,U,V,f,g,hU,hf,hg,F,G,A,_⟩ := H
  have hV := F (show (0 : Cn n) ∈ U ∩ locus n from ⟨hU,fun _ _ _ => by simp⟩)
  let b (i : Fin n) := ambientGerm (fun y => g y i) hg.1 (hg.2 i) (f 0) hV
  have nz (i : Fin n) : b i ≠ 0 := by
    intro he
    have E : ∀ᶠ y in 𝓝 (f 0), g y i = 0 :=
      Germ.coe_eq.mp (congrArg Subtype.val he)
    have C := ((holomorphicMapIff hf.1).mp hf).continuousOn.continuousAt (hf.1.mem_nhds hU)
    obtain ⟨z,⟨hz,k⟩,hl,hi⟩ := nearby i (inter_mem (hf.1.mem_nhds hU) (C.eventually E))
    change g (f z) i = 0 at k
    rw [A ⟨hz,hl⟩] at k
    exact hi k
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have p : b i * b j = 0 := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (show (fun y => g y i * g y j) =ᶠ[𝓝 (f 0)] (fun _ => 0) from
      (hg.1.eventually_mem hV).mono fun y hy => (G hy).2 i j (by simp [i,j]))
  let T := translateGerm (f 0) 0
  have inj : Function.Injective T :=
    Function.LeftInverse.injective (g := translateGerm 0 (f 0))
      (SpaceCharts.translate_cancel (f 0) 0)
  have ne (r : Fin n) : T (b r) ≠ 0 := fun e => nz r (inj (e.trans (map_zero T).symm))
  exact mul_ne_zero (ne i) (ne j) (by rw [← map_mul,p,map_zero])

open GermSeries

lemma peel (S : Finset (Fin n)) (u : Rn n) (I : Ideal (Rn n))
    (P : MultiIndex n → Prop)
    (support : ∀ α, coeff n u α ≠ 0 → P α ∧ ∃ i ∈ S, 0 < α i)
    (accept : ∀ i ∈ S, ∀ v : Rn n, (∀ α, coeff n v α ≠ 0 → P (α + step i)) →
      v * coordinateGerm i ∈ I) : u ∈ I := by
  induction S using Finset.induction_on generalizing u with
  | empty =>
    have E : u = 0 := by
      apply coeff_injective
      rw [map_zero]
      funext α
      by_contra h
      simpa using (support α h).2
    simp [E]
  | @insert i S _ ih =>
    obtain ⟨v,e⟩ := divide u i
    have m := accept i (by simp) v fun α h => (support _ (by rwa [← e])).1
    have k : u - v * coordinateGerm i ∈ I := by
      refine ih _ ?_ (fun j h => accept j (Finset.mem_insert_of_mem h))
      intro α h
      rw [map_sub,Pi.sub_apply,coeff_mul] at h
      split at h
      · rename_i l
        rw [e,show α - step i + step i = α by ext j; exact Nat.sub_add_cancel (l j),sub_self] at h
        contradiction
      · rename_i l
        rw [sub_zero] at h
        obtain ⟨p,j,hj,hj'⟩ := support α h
        exact ⟨p,j,(Finset.mem_insert.mp hj).resolve_left (by
          rintro rfl; exact l (step_le.mpr hj')),hj'⟩
    simpa using I.add_mem k m

lemma misses_axis (u : Rn n) (i : Fin n) (f : Cn n → ℂ)
    (hf : (f : Germ (𝓝 (0 : Cn n)) ℂ) = u.val)
    (H : ∀ᶠ z in 𝓝 (0 : Cn n), f (line i (z i)) = 0)
    (α : MultiIndex n) (ha : coeff n u α ≠ 0) :
    ∃ j, j ≠ i ∧ 0 < α j := by
  classical
  let P := fun β : MultiIndex n => ∀ j, j ≠ i → β j = 0
  let c := fun β => if P β then coeff n u β else 0
  obtain ⟨g,e,G⟩ := rep u
  have T : Tendsto (fun z : Cn n => line i (z i)) (𝓝 0) (𝓝 0) := by
    have C := ((line_diff i).continuous.comp (continuous_apply i)).tendsto (0 : Cn n)
    simpa only [Function.comp_def,show line i ((0 : Cn n) i) = 0 by ext; simp [line]] using C
  have R : Represents (0 : Rn n) c := by
    refine ⟨fun _ => 0,rfl,?_⟩
    filter_upwards [T.eventually G,T.eventually (Germ.coe_eq.mp (e.trans hf.symm)),H]
      with z hz he h
    rw [he,h] at hz
    apply hz.congr_fun
    intro β
    by_cases b : P β
    · rw [show c β = coeff n u β by simp [c,b]]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      by_cases k : j = i
      · simp [line,k]
      · simp [b j k]
    · obtain ⟨j,k,l⟩ := not_forall.mp b |>.imp fun j h => not_imp.mp h
      have zero : multiPow (line i (z i)) β = 0 := Finset.prod_eq_zero (Finset.mem_univ j)
        (show line i (z i) j ^ β j = 0 by simp [line,k,l])
      rw [zero]
      simp [c,b]
  by_contra! h
  have p : P α := fun j k => Nat.eq_zero_of_le_zero (h j k)
  exact ha (by simpa [c,p] using congrFun (R.unique repZero) α)

lemma span_others (I : Ideal (Rn n)) (i : Fin n) (u : Rn n)
    (h : ∀ α, coeff n u α ≠ 0 → ∃ j, j ≠ i ∧ 0 < α j)
    (k : ∀ j, j ≠ i → coordinateGerm j ∈ I) : u ∈ I := by
  apply peel (Finset.univ.erase i) u I (fun _ => True)
  · intro α ha
    obtain ⟨j,e,p⟩ := h α ha
    exact ⟨trivial,j,by simp [e],p⟩
  · exact fun j hj v _ => I.mul_mem_left _ (k j (Finset.mem_erase.mp hj).1)

lemma origin_span [NeZero n] (u : Rn n)
    (h : ∀ i : Fin n, ∀ α, coeff n u α ≠ 0 → ∃ j, j ≠ i ∧ 0 < α j) :
    u ∈ mixed 0 := by
  let P := fun α : MultiIndex n => ∀ i : Fin n, ∃ j, j ≠ i ∧ 0 < α j
  apply peel Finset.univ u _ P
  · intro α ha
    obtain ⟨j,_,p⟩ := h 0 α ha
    exact ⟨fun i => h i α ha,j,Finset.mem_univ _,p⟩
  intro i _ v hv
  let I := mixed (0 : Cn n)
  let J : Ideal (Rn n) := Submodule.comap (LinearMap.mulRight (Rn n) (coordinateGerm i)) I
  change v ∈ J
  apply span_others J i
  · intro α ha
    obtain ⟨j,e,p⟩ := hv α ha i
    exact ⟨j,e,by simpa [step,e] using p⟩
  · intro j e
    exact Ideal.subset_span (show coordinateGerm j * coordinateGerm i ∈
      {u : Rn n | ∃ a b : Fin n, a ≠ b ∧
        u.val = ((fun z : Cn n => z a * z b) : Germ (𝓝 (0 : Cn n)) ℂ)}
      from ⟨j,i,e,rfl⟩)

def coordAt (x : Cn n) (i : Fin n) : germRing x :=
  ambientGerm (fun z => z i) isOpen_univ
    ((holomorphicIff isOpen_univ).mpr (differentiable_apply i).differentiableOn) x (Set.mem_univ _)

lemma off_origin {x : Cn n} (hx : x ∈ locus n) {i : Fin n} (hi : x i ≠ 0)
    (j : Fin n) (hj : j ≠ i) : translateGerm 0 x (coordinateGerm j) ∈ mixed x := by
  have h : IsUnit (coordAt x i) := by
    have u : IsUnit (translateGerm x 0 (coordAt x i)) :=
      (germUnit _).mpr (by rw [SpaceCharts.value_translate]; exact hi)
    simpa only [SpaceCharts.translate_cancel] using u.map (translateGerm 0 x)
  have e : translateGerm 0 x (coordinateGerm j) = coordAt x j := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (show (fun z : Cn n => (z-x+0) j) =ᶠ[𝓝 x] (fun z => z j) from
      Eventually.of_forall fun z => by simp [(mul_eq_zero.mp (hx j i hj)).resolve_right hi])
  rw [e]
  obtain ⟨r,hr⟩ := h.exists_left_inv
  have p : coordAt x i * coordAt x j ∈ mixed x :=
    Ideal.subset_span (Set.mem_ofPred.mpr ⟨i,j,hj.symm,rfl⟩)
  simpa only [← mul_assoc,hr,one_mul] using (mixed x).mul_mem_left r p

lemma line_tendsto (i : Fin n) :
    Tendsto (fun z : Cn n => line i (z i)) (𝓝 0) (𝓝 0) := by
  have C := ((line_diff i).continuous.comp (continuous_apply i)).tendsto (0 : Cn n)
  simpa only [Function.comp_def,show line i ((0 : Cn n) i) = 0 by ext; simp [line]] using C

theorem vanishing : idealType := by
  intro n inst x hx S h
  apply le_antisymm
  · rintro ⟨_,f,hf,rfl⟩ hu
    let u : germRing x := ⟨_,f,hf,rfl⟩
    have H : ∀ᶠ z in 𝓝 x, z ∈ locus n → f z = 0 := by
      change Germ.LiftRel (fun p c => p → c = 0) S.val (f : Germ (𝓝 x) ℂ) at hu
      rw [← show ((fun z => z ∈ locus n) : Germ (𝓝 x) Prop) = S.val from h] at hu
      exact hu
    by_cases E : x = 0
    · subst x
      apply origin_span
      intro i
      exact misses_axis u i f rfl ((line_tendsto i |>.eventually H).mono
        fun z hz => hz (line_mem _ _))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp E
    change x i ≠ 0 at hi
    have T : Tendsto (fun z : Cn n => z - 0 + x) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun z : Cn n => z - 0 + x) by fun_prop).tendsto 0
    have K : translateGerm x 0 u ∈ Ideal.comap (translateGerm 0 x) (mixed x) := by
      apply span_others _ i _ _ (off_origin hx hi)
      apply misses_axis _ _ (fun z => f (z-0+x)) rfl
      filter_upwards [(line_tendsto i).eventually (T.eventually H)] with z hz
      apply hz
      rw [sub_zero,show line i (z i) + x = line i (z i + x i) by
        conv => lhs; rhs; rw [← on_line hx hi]
        ext j
        by_cases hji : j = i <;> simp [line,hji]]
      exact line_mem _ _
    change translateGerm 0 x (translateGerm x 0 u) ∈ mixed x at K
    rw [SpaceCharts.translate_cancel] at K
    exact K
  · apply Ideal.span_le.mpr
    rintro u ⟨i,j,e,p⟩
    change Germ.LiftRel (fun p c => p → c = 0) S.val u.val
    rw [p,← show ((fun z => z ∈ locus n) : Germ (𝓝 x) Prop) = S.val from h]
    exact Eventually.of_forall fun z hz => hz i j e

variable {X : TopCat.{0}} {A : ComplexSpace X}

lemma chart_properties [NeZero n] (e : AnalyticChart A.toLocalComplexSheaf n)
    (y : e.domain) (im : Set.range e.coord = locus n)
    (ker : RingHom.ker (e.proj y) = mixed (e.coord y)) :
    LocalDimension A y.val 1 ∧ IsReduced (analyticStalk A.ring y.val) := by
  have hx : e.coord y ∈ locus n := im ▸ Set.mem_range_self y
  have hr : RepresentsGerm (ChartSetGerm e y) (locus n) := by
    unfold RepresentsGerm
    rw [← im]
    rfl
  refine ⟨⟨n,e,y.property,dimension hx _ hr⟩,⟨?_⟩⟩
  rw [← vanishing hx _ hr] at ker
  intro a ha
  obtain ⟨⟨_,f,hf,rfl⟩,rfl⟩ := e.onto y a
  obtain ⟨m,hm⟩ := ha
  rw [← map_pow,← RingHom.mem_ker,ker] at hm
  rw [← RingHom.mem_ker,ker]
  have H : ∀ᶠ z in 𝓝 (e.coord y), z ∈ Set.range e.coord → f z ^ m = 0 := by
    change Germ.LiftRel (fun p c => p → c = 0) (ChartSetGerm e y).val
      ((germRing (e.coord y)).subtype ((⟨_,f,hf,rfl⟩ : germRing (e.coord y)) ^ m)) at hm
    rw [map_pow] at hm
    exact hm
  exact H.mono fun z hz h => eq_zero_of_pow_eq_zero (hz h)

open SpaceCharts

def eqns (n : ℕ) (a : Fin (n*n)) (z : Cn n) : ℂ :=
  let ij := finProdFinEquiv.symm a
  if ij.1 = ij.2 then 0 else z ij.1 * z ij.2

def model (n : ℕ) : Model.Data n (n*n) where
  V := ⊤
  f := eqns n
  H a := by
    apply (holomorphicIff isOpen_univ).mpr
    unfold eqns
    dsimp
    split
    · exact differentiableOn_const _
    · exact ((differentiable_apply _).mul (differentiable_apply _)).differentiableOn

lemma model_locus (n : ℕ) :
    {z | z ∈ (model n).V ∧ ∀ i, (model n).f i z = 0} = locus n := by
  ext z
  constructor
  · intro h i j e
    simpa [model,eqns,e] using h.2 (finProdFinEquiv (i,j))
  · intro h
    refine ⟨trivial,fun a => ?_⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
    by_cases e : i = j
    · simp [model,eqns,e]
    · simp [model,eqns,e,h i j e]

lemma model_kernel (y : (Model.chart (model n)).domain) :
    RingHom.ker ((Model.chart (model n)).proj y) = mixed y.val.val := by
  let e := Model.chart (model n)
  let b (a : Fin (n*n)) := ambientGerm (e.eqn a) e.ambient.isOpen (e.holo a)
    (e.coord y) (e.inside y)
  have K : RingHom.ker (e.proj y) = Ideal.span (Set.range b) := Ideal.ext (e.kernel y)
  rw [K]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
    by_cases h : i = j
    · have E : b (finProdFinEquiv (i,j)) = 0 := by
        apply Subtype.ext
        apply Germ.coe_eq.mpr
        exact Eventually.of_forall fun z => show eqns n _ z = 0 by simp [eqns,h]
      rw [E]
      exact Ideal.zero_mem _
    · apply Ideal.subset_span
      exact ⟨i,j,h,Germ.coe_eq.mpr (Eventually.of_forall fun z =>
        show eqns n _ z = z i * z j by simp [eqns,h])⟩
  · apply Ideal.span_le.mpr
    rintro u ⟨i,j,h,E⟩
    apply Ideal.subset_span
    refine ⟨finProdFinEquiv (i,j),Subtype.ext ?_⟩
    rw [E]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun z =>
      show eqns n _ z = z i * z j by simp [eqns,h])

lemma model_global (n : ℕ) :
    GlobalChartCoordinates (Model.space (model n)) (Model.chart (model n)) := by
  let D := model n
  let a (i : Fin n) : Model.Rep n := ⟨⊤,fun z => z i,
    (holomorphicIff isOpen_univ).mpr (differentiable_apply i).differentiableOn⟩
  refine ⟨fun i => Model.inducedSection D (a i),fun y i =>
    ⟨coordAt y.val.val i,rfl,?_⟩⟩
  apply (Model.E D y.val).symm_apply_eq.mpr
  exact ((Model.present D y.val).choose_spec ⊤ y.property (Model.inducedSection D (a i))).symm

lemma component_chart (k : ℕ) :
    ∃ (B : ComplexSpace (TopCat.of (component k)))
      (e : AnalyticChart B.toLocalComplexSheaf (k+1)), e.domain = ⊤ ∧
      (∀ y, e.coord y = y.val.val) ∧ axesChart B e := by
  let D := model (k+1)
  have H : ∀ Z : Set (Cn (k+1)), Z = locus (k+1) →
      ∃ (B : ComplexSpace (TopCat.of Z))
        (e : AnalyticChart B.toLocalComplexSheaf (k+1)), e.domain = ⊤ ∧
        (∀ y, e.coord y = y.val.val) ∧ axesChart B e := by
    intro Z hZ
    rw [← model_locus] at hZ
    subst Z
    exact ⟨Model.space D,Model.chart D,rfl,fun _ => rfl,rfl,
      (Model.chart D).image.trans (model_locus _),model_kernel,model_global _⟩
  exact H _ rfl

open CategoryTheory TopCat.Presheaf

lemma residue (e : AnalyticChart A.toLocalComplexSheaf n) (y : e.domain) :
    ∃ v : analyticStalk A.ring y.val →+* ℂ,
      (∀ g, v (e.proj y g) = germValue (e.coord y) g) ∧
      (∀ c, v (globalGerm A (A.scalar ⊤ c) y.val) = c) ∧
      ∀ t, v t = 0 ↔ ¬IsUnit t := by
  obtain ⟨v,_,p,q,h,_⟩ := (chartAlgebra e y).2
  refine ⟨v,p,fun c => ?_,h⟩
  unfold globalGerm
  let i : e.domain ⟶ (⊤ : Opens X) := homOfLE le_top
  rw [← germ_res_apply A.ring.obj i y.val y.property (A.scalar ⊤ c),A.natural]
  exact q c

lemma value_eq (e : AnalyticChart A.toLocalComplexSheaf n) (y : e.domain)
    (s : GlobalHolomorphic A) (g : germRing (e.coord y))
    (h : e.proj y g = globalGerm A s y.val) :
    globalValue A s y.val = germValue (e.coord y) g := by
  let d := (A.cover y.val).choose_spec.choose
  let z : d.domain := ⟨y.val,(A.cover y.val).choose_spec.choose_spec⟩
  obtain ⟨v,p,q,r⟩ := residue (A := A) e y
  obtain ⟨w,P,Q,R⟩ := residue (A := A) d z
  have E : w (globalGerm A s y.val) = v (globalGerm A s y.val) := by
    let a := globalGerm A s y.val
    let b := globalGerm A (A.scalar ⊤ (v a)) y.val
    have k : w (a-b) = 0 := (R _).mpr ((r _).mp (by rw [map_sub,q,sub_self]))
    rw [map_sub,sub_eq_zero] at k
    exact k.trans (Q _)
  have K := P (d.onto z (globalGerm A s y.val)).choose
  rw [(d.onto z (globalGerm A s y.val)).choose_spec,E] at K
  exact K.symm.trans ((congrArg v h.symm).trans (p _))

lemma continuous_local {Y : Type} [TopologicalSpace Y] (u : Y → ℂ) (x : Y)
    (W : Opens Y) (hw : x ∈ W) (t : W → Cn n) (C : Continuous t)
    (V : Opens (Cn n)) (f : Cn n → ℂ) (hf : HolomorphicOn f V)
    (H : ∀ y : W, t y ∈ V ∧ u y.val = f (t y)) : ContinuousAt u x := by
  have D : Continuous (fun y : W => u y.val) := by
    have E : (fun y : W => u y.val) = f ∘ t := funext fun y => (H y).2
    rw [E]
    exact (powerDifferentiable hf).continuousOn.comp_continuous C fun y => (H y).1
  exact (continuousWithinAt_iff_continuousAt_domRestrict u hw).mpr
    (show ContinuousAt (fun y : W => u y.val) (⟨x,hw⟩ : W) from D.continuousAt) |>.continuousAt (W.isOpen.mem_nhds hw)

lemma value_continuous (s : GlobalHolomorphic A) : Continuous (globalValue A s) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨n,e,hx⟩ := A.cover x
  obtain ⟨V,f,hf,W,h,i,hw,H⟩ := sectionExtension e ⟨x,hx⟩ ⊤ trivial s
  let t : W → Cn n := fun y => e.coord ⟨y.val,h y.property⟩
  have C : Continuous t := e.embedding.continuous.comp
    (continuous_subtype_val.subtype_mk _)
  refine continuous_local _ x W hw t C V f hf fun y => ?_
  obtain ⟨hy,k⟩ := H y
  exact ⟨hy,(value_eq (A := A) e ⟨y.val,h y.property⟩ s _ k.symm).trans (by rfl)⟩

lemma closed_hull (K : Set X) : IsClosed (A.holomorphicHull K) := by
  unfold ComplexSpace.holomorphicHull
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact isClosed_const.inter (isClosed_iInter fun s =>
    isClosed_le (value_continuous s).norm continuous_const)

lemma closed_locus (n : ℕ) : IsClosed (locus n) := by
  simp only [locus,Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply i).mul (continuous_apply j)) continuous_const

lemma values (e : AnalyticChart A.toLocalComplexSheaf n) (h : GlobalChartCoordinates A e) :
    ∃ F : Fin n → GlobalHolomorphic A, ∀ y : e.domain, ∀ j,
      globalValue A (F j) y.val = e.coord y j := by
  obtain ⟨F,H⟩ := h
  refine ⟨F,fun y j => ?_⟩
  obtain ⟨g,p,q⟩ := H y j
  exact (value_eq e y _ g q).trans (congrArg Germ.value p)

lemma bounded_part (K : Set X) (hK : IsCompact K)
    (e : AnalyticChart A.toLocalComplexSheaf n) (h : axesChart A e) :
    ∃ L : Set X, IsCompact L ∧ ∀ x ∈ A.holomorphicHull K, x ∈ e.domain → x ∈ L := by
  obtain ⟨F,H⟩ := values e h.2.2.2
  let G := fun x : X => fun i => globalValue A (F i) x
  have C : Continuous G := continuous_pi fun i => value_continuous _
  obtain ⟨r,hr⟩ := hK.bddAbove_image C.norm.continuousOn
  have B := isCompact_closedBall (0 : Cn n) (max r 0)
  have cl : IsClosedEmbedding e.coord := ⟨e.embedding,by rw [h.2.1]; exact closed_locus _⟩
  refine ⟨_,(cl.isCompact_preimage B).image continuous_subtype_val,fun x hx he =>
    ⟨⟨x,he⟩,?_,rfl⟩⟩
  change e.coord ⟨x,he⟩ ∈ Metric.closedBall (0 : Cn n) _
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro i
  rw [← H]
  apply (hx.2 (F i)).trans
  apply csSup_le (hx.1.image _)
  rintro _ ⟨y,hy,rfl⟩
  exact (norm_le_pi_norm (G y) i).trans ((hr (Set.mem_image_of_mem _ hy)).trans (le_max_left _ _))

lemma separates (e : AnalyticChart A.toLocalComplexSheaf n) (h : GlobalChartCoordinates A e)
    (x y : X) (hx : x ∈ e.domain) (hy : y ∈ e.domain) (hne : x ≠ y) :
    ∃ s : GlobalHolomorphic A, globalValue A s x ≠ globalValue A s y := by
  obtain ⟨F,H⟩ := values e h
  by_contra! he
  apply hne
  suffices E : (⟨x,hx⟩ : e.domain) = ⟨y,hy⟩ from congrArg Subtype.val E
  apply e.embedding.injective
  funext j
  rw [← H,← H]
  exact he _

lemma single_chart [SecondCountableTopology X] [NeZero n]
    (e : AnalyticChart A.toLocalComplexSheaf n) (ht : e.domain = ⊤) (h : axesChart A e) :
    properties A := by
  have m (x : X) : x ∈ e.domain := by rw [ht]; trivial
  have P (x : X) := chart_properties (A := A) e ⟨x,m x⟩ h.2.1 (h.2.2.1 _)
  refine ⟨fun x => (P x).2,⟨inferInstance,A.hausdorff,?_,fun x y =>
    separates e h.2.2.2 x y (m x) (m y),fun x => ⟨n,e,m x,h.2.2.2⟩⟩,fun x => (P x).1⟩
  intro K hK
  obtain ⟨L,c,H⟩ := bounded_part K hK e h
  exact c.of_isClosed_subset (closed_hull _) fun x hx => H x hx (m x)

def constant (n : ℕ) (c : ℂ) : Rn n :=
  ambientGerm (fun _ => c) isOpen_univ ((holomorphicIff isOpen_univ).mpr
    (differentiableOn_const _)) 0 (Set.mem_univ _)

def linearPart (t : Cn n) := ∑ i, constant n (t i) * coordinateGerm i

lemma linear_coeff (t : Cn n) (i : Fin n) :
    coeff n (linearPart t) (step i) = t i := by
  rw [linearPart,map_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · rw [coeff_mul,ite_eq_left le_rfl,show step i - step i = 0 by ext; simp,coeff_zero]
    rfl
  · intro j _ h
    simp [coeff_mul,step_le,step,h]
  · simp

lemma linear_iff (a : Rn n) (ha : germValue 0 a = 0) (t : Cn n) :
    a - linearPart t ∈ coordIdeal n ^ 2 ↔ t = fun i => coeff n a (step i) := by
  constructor
  · intro h
    funext i
    have e := vanish_pow 2 _ h (step i) (by simp [step])
    rw [map_sub,Pi.sub_apply,linear_coeff,sub_eq_zero] at e
    exact e.symm
  · rintro rfl
    apply mem_pow
    intro α hα
    by_cases h : α = 0
    · rw [h,coeff_zero,map_sub,ha]
      simp [linearPart,map_sum,show ∀ i : Fin n, germValue 0 (coordinateGerm i) = 0 from fun _ => rfl]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have le : step i ≤ α := step_le.mpr (Nat.pos_of_ne_zero hi)
    have E := deg_step (α - step i) i
    have K : α - step i + step i = α := by ext j; exact Nat.sub_add_cancel (le j)
    rw [K] at E
    have Z : α - step i = 0 := funext fun j => Finset.sum_eq_zero_iff.mp
      (show ∑ j, (α-step i) j = 0 by omega) j (Finset.mem_univ _)
    rw [Z,zero_add] at K
    rw [← K,map_sub,Pi.sub_apply,linear_coeff,sub_self]

lemma square_preimage {R : Type} [Ring R] (p : Rn n →+* R) (hp : Function.Surjective p)
    (v : R →+* ℂ) (hv : ∀ a, v (p a) = germValue 0 a)
    (hk : RingHom.ker p ≤ coordIdeal n ^ 2) (a : Rn n) :
    p a ∈ RingHom.ker v ^ 2 ↔ a ∈ coordIdeal n ^ 2 := by
  let : CommRing R := { (inferInstance : Ring R) with
    mul_comm := by
      intro x y
      obtain ⟨b,rfl⟩ := hp x
      obtain ⟨c,rfl⟩ := hp y
      rw [← map_mul,← map_mul,mul_comm] }
  have E : Ideal.comap p (RingHom.ker v) = coordIdeal n := by
    rw [← show RingHom.ker (germValue (0 : Cn n)) = coordIdeal n from germCoordinates n]
    exact Ideal.ext fun a => by simp [hv]
  have K := Ideal.map_comap_of_surjective p hp (RingHom.ker v)
  rw [E] at K
  rw [← K,← Ideal.map_pow,Ideal.mem_map_iff_of_surjective p hp]
  constructor
  · rintro ⟨b,hb,e⟩
    have H := hk (show a-b ∈ RingHom.ker p by rw [RingHom.mem_ker,map_sub,e,sub_self])
    simpa using (coordIdeal n ^ 2).add_mem H hb
  · exact fun h => ⟨a,h,rfl⟩

lemma mixed_square (n : ℕ) : mixed (0 : Cn n) ≤ coordIdeal n ^ 2 := by
  apply Ideal.span_le.mpr
  rintro u ⟨i,j,_,h⟩
  rw [show u = coordinateGerm i * coordinateGerm j from Subtype.ext h,pow_two]
  exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self i))
    (Ideal.subset_span (Set.mem_range_self j))

lemma chart_cotangent (e : AnalyticChart A.toLocalComplexSheaf n)
    (y : e.domain) (h : e.coord y = 0)
    (hk : RingHom.ker (e.proj y) = mixed (e.coord y)) :
    cotangentDimension A y.val n := by
  obtain ⟨v,V,q,r⟩ := residue (A := A) e y
  let p := (e.proj y).comp (translateGerm 0 (e.coord y))
  have hp : Function.Surjective p := (e.onto y).comp (translate_onto _ _)
  have vp (a : Rn n) : v (p a) = germValue 0 a := (V _).trans (value_translate _ _ _)
  have pk : RingHom.ker p ≤ coordIdeal n ^ 2 := by
    intro a ha
    have ha' : translateGerm 0 (e.coord y) a ∈ RingHom.ker (e.proj y) := ha
    rw [hk,h] at ha'
    have H : translateGerm 0 0 a = a := by
      rcases a with ⟨_,f,_,rfl⟩
      exact Subtype.ext (Germ.coe_eq.mpr (show (fun z => f (z-0+0)) =ᶠ[𝓝 0] f from
        Eventually.of_forall fun z => by simp))
    rw [H] at ha'
    exact mixed_square n ha'
  have pc (c : ℂ) : p (constant n c) = globalGerm A (A.scalar ⊤ c) y.val := by
    unfold globalGerm
    let i : e.domain ⟶ (⊤ : Opens X) := homOfLE le_top
    rw [← germ_res_apply A.ring.obj i y.val y.property (A.scalar ⊤ c),A.natural]
    exact e.constants y c _ rfl
  refine ⟨v,q,r,fun i => p (coordinateGerm i),fun i => vp _,?_⟩
  intro a ha
  obtain ⟨b,rfl⟩ := hp a
  have hb : germValue 0 b = 0 := (vp b).symm.trans ha
  have E (t : Cn n) := (square_preimage p hp v vp pk (b-linearPart t)).trans (linear_iff b hb t)
  simp only [linearPart,map_sub,map_sum,map_mul,pc] at E
  exact ⟨_,(E _).mpr rfl,fun t ht => (E t).mp ht⟩

theorem componentSpace : componentType := by
  intro k
  obtain ⟨B,e,T,H,U⟩ := component_chart k
  have h : origin k ∈ e.domain := by rw [T]; trivial
  exact ⟨B,e,T,H,U,single_chart e T U,
    chart_cotangent (A := B) e ⟨origin k,h⟩ (H _) (U.2.2.1 _)⟩

lemma product_linear (a b : Rn n) (hb : germValue 0 b = 0) (i : Fin n) :
    coeff n (a*b) (step i) = germValue 0 a * coeff n b (step i) := by
  let t : Cn n := fun j => coeff n b (step j)
  have H := (coordIdeal n ^ 2).mul_mem_left a ((linear_iff b hb t).mpr rfl)
  have E := vanish_pow 2 _ H (step i) (by simp [step])
  rw [mul_sub,map_sub,Pi.sub_apply,sub_eq_zero] at E
  rw [E,linearPart,Finset.mul_sum,map_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · rw [← mul_assoc,coeff_mul,ite_eq_left le_rfl,show step i - step i = 0 by ext; simp,
      coeff_zero,map_mul]
    rfl
  · intro j _ e
    rw [← mul_assoc]
    simp [coeff_mul,step_le,step,e]
  · simp

lemma min_generators {R : Type} [Ring R] (p : Rn n →+* R) (hp : Function.Surjective p)
    (hk : RingHom.ker p ≤ coordIdeal n ^ 2)
    (v : R →+* ℂ) (hv : ∀ a, v (p a) = germValue 0 a)
    (q : Rn d →+* R) (hq : Function.Surjective q)
    (h0 : ∀ a, v (q a) = 0 ↔ germValue 0 a = 0) : n ≤ d := by
  choose b B using fun i : Fin d => hp (q (coordinateGerm i))
  have hb (i : Fin d) : germValue 0 (b i) = 0 := by
    rw [← hv,B,h0]
    rfl
  let L : Cn d →ₗ[ℂ] Cn n := {
    toFun := fun u i => ∑ j, u j * coeff n (b j) (step i)
    map_add' := by intros; ext1; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; ext1; simp [Finset.mul_sum,mul_assoc] }
  have sur : Function.Surjective L := by
    intro t
    obtain ⟨a,ha⟩ := hq (p (linearPart t))
    have am : a ∈ coordIdeal d := by
      rw [← show RingHom.ker (germValue (0 : Cn d)) = coordIdeal d from germCoordinates d,
        RingHom.mem_ker,← h0,ha,hv]
      simp [linearPart,map_sum,show ∀ i : Fin n, germValue 0 (coordinateGerm i) = 0 from fun _ => rfl]
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp am
    choose u hu using fun i => hp (q (c i))
    have k : linearPart t - ∑ j, u j * b j ∈ RingHom.ker p := by
      rw [RingHom.mem_ker,map_sub,sub_eq_zero,← ha,← hc]
      simp [map_sum,hu,B]
    refine ⟨fun j => germValue 0 (u j),?_⟩
    funext i
    have E := vanish_pow 2 _ (hk k) (step i) (by simp [step])
    rw [map_sub,Pi.sub_apply,linear_coeff,sub_eq_zero,map_sum,Finset.sum_apply] at E
    rw [E]
    change (∑ j, germValue 0 (u j) * coeff n (b j) (step i)) = _
    exact Finset.sum_congr rfl fun j _ => (product_linear (u j) _ (hb j) i).symm
  simpa [Cn] using LinearMap.finrank_le_finrank_of_surjective sur

lemma embedding_bound (e : AnalyticChart A.toLocalComplexSheaf n)
    (y : e.domain) (h : e.coord y = 0)
    (hk : RingHom.ker (e.proj y) = mixed (e.coord y))
    {B : ComplexSpace (TopCat.of (Cn d))} (hb : affine B)
    (f : HolomorphicMorphism A B) (hf : ClosedImmersion f) : n ≤ d := by
  obtain ⟨D,T,_,_,_⟩ := hb
  obtain ⟨closed,J,i,_,_,sur,_⟩ := hf
  let z : D.domain := ⟨f.map y.val,by rw [T]; trivial⟩
  let M := analyticPullback A B f.map f.pull y.val
  have S : Function.Surjective M := by
    have I := stalkPushforward.stalkPushforward_iso_of_isInducing
      RingCat (f := f.map) closed.isEmbedding.isInducing A.ring.obj y.val
    exact (ConcreteCategory.bijective_of_isIso
      (stalkPushforward RingCat f.map A.ring.obj y.val)).2.comp
      ((locally_surjective_iff_surjective_on_stalks f.pull.hom).mp sur _)
  obtain ⟨v,V,_,r⟩ := residue (A := A) e y
  obtain ⟨w,W,_,s⟩ := residue (A := B) D z
  let p := (e.proj y).comp (translateGerm 0 (e.coord y))
  let q := M.hom.comp ((D.proj z).comp (translateGerm 0 (D.coord z)))
  apply min_generators p ((e.onto y).comp (translate_onto _ _)) _ v
    (fun a => (V _).trans (value_translate _ _ _)) q
    (S.comp ((D.onto z).comp (translate_onto _ _)))
  · intro a
    have E : w (D.proj z (translateGerm 0 (D.coord z) a)) = germValue 0 a :=
      (W _).trans (value_translate _ _ _)
    rw [r,← E,s]
    exact not_congr ⟨f.localMap y.val _,fun h => h.map M.hom⟩
  · intro a ha
    have ha' : translateGerm 0 (e.coord y) a ∈ RingHom.ker (e.proj y) := ha
    rw [hk,h] at ha'
    have H : translateGerm 0 0 a = a := by
      rcases a with ⟨_,g,_,rfl⟩
      exact Subtype.ext (Germ.coe_eq.mpr (show (fun z => g (z-0+0)) =ᶠ[𝓝 0] g from
        Eventually.of_forall fun z => by simp))
    rw [H] at ha'
    exact mixed_square n ha'

namespace Union
open Opposite
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
abbrev Y := TopCat.of total
abbrev Z (k : ℕ) := TopCat.of (component k)
variable (B : ∀ k, ComplexSpace (Z k))

def inc (k : ℕ) : Z k ⟶ Y := TopCat.ofHom ⟨Sigma.mk k,continuous_sigmaMk⟩
abbrev cut (k : ℕ) := Opens.map (inc k)
abbrev Sec (U : Opens Y) := ∀ k, Scalars (B k).ring ((cut k).obj U)

def pre : Y.Presheaf RingCat where
  obj U := RingCat.of (Sec B U.unop)
  map {U V} i := RingCat.ofHom ({
    toFun := fun s k => (B k).ring.obj.map ((cut k).map i.unop).op (s k)
    map_zero' := funext fun k => map_zero _ 
    map_one' := funext fun k => map_one _
    map_add' _ _ := funext fun k => map_add _ _ _
    map_mul' _ _ := funext fun k => map_mul _ _ _ } : Sec B U.unop →+* Sec B V.unop)
  map_id U := by
    ext s k
    exact ConcreteCategory.congr_hom ((B k).ring.obj.map_id _) (s k)
  map_comp i j := by
    ext s k
    exact ConcreteCategory.congr_hom ((B k).ring.obj.map_comp ((cut k).map i.unop).op ((cut k).map j.unop).op) (s k)

def sheaf : Rings Y := ⟨pre B,by
  apply (isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U sf h
  let a (i : ι) : Sec B (U i) := sf i
  have H (k : ℕ) := TopCat.Sheaf.existsUnique_gluing' (X := Z k) (C := RingCat)
    (B k).ring (fun i => (cut k).obj (U i)) ((cut k).obj (iSup U))
    (fun i => (cut k).map (Opens.leSupr U i))
    (by intro z hz
        obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show inc k z ∈ iSup U from hz)
        exact Opens.mem_iSup.mpr ⟨i,hi⟩)
    (fun i => a i k) (fun i j => congrFun (h i j) k)
  refine ⟨(fun k => (H k).choose : Sec B (iSup U)),fun i => funext fun k =>
    (H k).choose_spec.1 i,fun t ht => funext fun k => ?_⟩
  exact (H k).choose_spec.2 _ fun i => congrFun (ht i) k⟩

variable {k : ℕ}
def push (W : Opens (Z k)) : Opens Y := ⟨inc k '' W,isOpenMap_sigmaMk _ W.isOpen⟩
lemma back (W : Opens (Z k)) : (cut k).obj (push W) ≤ W := by
  rintro z ⟨u,h,e⟩
  exact sigma_mk_injective e ▸ h

lemma only (W : Opens (Z k)) (a b : Sec B (push W)) (h : a k = b k) : a = b := by
  funext j
  by_cases e : j = k
  · subst j; exact h
  apply TopCat.Sheaf.eq_of_locally_eq' (X := Z j) (C := RingCat) (B j).ring
    (fun _ : Empty => ⊥) _ (fun i => i.elim)
  · rintro z ⟨u,_,p⟩
    exact (e (congrArg Sigma.fst p.symm)).elim
  · exact fun i => i.elim

def pick (U : Opens Y) (k : ℕ) (s : Scalars (B k).ring ((cut k).obj U)) : Sec B U :=
  Function.update (0 : Sec B U) k s

def extend (W : Opens (Z k)) (s : Scalars (B k).ring W) : Sec B (push W) :=
  pick B _ k ((B k).ring.obj.map (homOfLE (back W)).op s)

def atStalk (x : Z k) (U : Opens Y) (h : inc k x ∈ U) :
    Scalars (sheaf B) U →+* analyticStalk (B k).ring x where
  toFun := fun (s : Sec B U) => germ (B k).ring.obj ((cut k).obj U) x h (s k)
  map_zero' := map_zero _
  map_one' := map_one _
  map_add' _ _ := map_add _ _ _
  map_mul' _ _ := map_mul _ _ _

lemma present (x : Z k) :
    ∃ E : analyticStalk (sheaf B) (inc k x) ≃+* analyticStalk (B k).ring x,
      ∀ U h s, E (germ (sheaf B).obj U (inc k x) h s) = atStalk B x U h s := by
  apply stalkPresentation _ _ (atStalk B x)
  · intro U V i h s
    exact germ_res_apply (B k).ring.obj ((cut k).map i) x h _
  · intro U h s t he
    let a : Sec B U := s
    let b : Sec B U := t
    obtain ⟨W,m,i,j,e⟩ := germ_eq (B k).ring.obj x
      (show x ∈ (cut k).obj U from h) h (a k) (b k) he
    let l : push W ⟶ U := homOfLE (by
      rintro _ ⟨z,hz,rfl⟩
      exact i.le hz)
    apply germ_ext (sheaf B).obj (push W) (show inc k x ∈ push W from ⟨x,m,rfl⟩) l l
    apply only B W
    have E := congrArg (fun u => (B k).ring.obj.map (homOfLE (back W)).op u) e
    dsimp only at E
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← Functor.map_comp,← Functor.map_comp] at E
    exact E
  · intro r
    obtain ⟨W,m,s,rfl⟩ := exists_germ_eq (B k).ring.obj r
    refine ⟨push W,⟨x,m,rfl⟩,extend B W s,?_⟩
    change germ (B k).ring.obj _ x _ (extend B W s k) = _
    rw [extend,pick,Function.update_self,germ_res_apply]

def iso (x : Z k) := (present B x).choose
def scalars (U : Opens Y) : ℂ →+* Sec B U where
  toFun c k := (B k).scalar _ c
  map_zero' := funext fun _k => map_zero _
  map_one' := funext fun _k => map_one _
  map_add' _ _ := funext fun _k => map_add _ _ _
  map_mul' _ _ := funext fun _k => map_mul _ _ _

def localSheaf : LocalComplexSheaf Y where
  ring := sheaf B
  comm U a b := funext fun k => (B k).comm _ _ _
  scalar := scalars B
  natural i c := funext fun k => (B k).natural ((cut k).map i) c
  localRing := by
    rintro ⟨k,x⟩
    change IsLocalRing (analyticStalk (sheaf B) (inc k x))
    let := (B k).localRing x
    let := (iso B x).toRingHom.domain_nontrivial
    exact IsLocalRing.of_surjective' (iso B x).symm.toRingHom (iso B x).symm.surjective

variable {W : Opens (Z k)}

def base (x : push W) : W := ⟨x.property.choose,x.property.choose_spec.1⟩
lemma base_eq (x : push W) : inc k (base x).val = x.val := x.property.choose_spec.2
def lift (z : W) : push W := ⟨inc k z.val,⟨z.val,z.property,rfl⟩⟩
lemma base_lift (z : W) : base (lift z) = z :=
  Subtype.ext ((show Function.Injective (inc k) from sigma_mk_injective) (base_eq (lift z)))
lemma base_embedding (W : Opens (Z k)) : IsEmbedding (base (W := W)) := by
  have E : inc k ∘ Subtype.val ∘ (base (W := W)) = Subtype.val := funext base_eq
  apply (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal (p := fun x => x ∈ W))).mp
  apply (IsEmbedding.of_comp_iff (show IsEmbedding (inc k) from .sigmaMk)).mp
  rw [E]
  exact .subtypeVal

lemma transfer (x : Y) (z : Z k) (e : inc k z = x) :
    ∃ E : analyticStalk (sheaf B) x ≃+* analyticStalk (B k).ring z,
      ∀ (U : Opens Y) (h : x ∈ U) (s : Sec B U) (m : z ∈ (cut k).obj U),
        E (germ (sheaf B).obj U x h s) = germ (B k).ring.obj _ z m (s k) := by
  subst x
  exact ⟨iso B z,fun U h s _ => (present B z).choose_spec U h s⟩

def equiv (x : push W) := (transfer B _ _ (base_eq x)).choose

lemma equiv_apply (x : push W) (U : Opens Y) (h : x.val ∈ U) (s : Sec B U)
    (m : (base x).val ∈ (cut k).obj U) :
    equiv B x (germ (sheaf B).obj U x.val h s) =
      germ (B k).ring.obj _ (base x).val m (s k) :=
  (transfer B _ _ (base_eq x)).choose_spec U h s m

lemma push_mono {V : Opens (Z k)} (i : V ≤ W) : push V ≤ push W :=
  Set.image_mono i

def chart (e : AnalyticChart (B k).toLocalComplexSheaf n) :
    AnalyticChart (localSheaf B) n where
  domain := push e.domain
  coord := e.coord ∘ base
  embedding := e.embedding.comp (base_embedding _)
  ambient := e.ambient
  count := e.count
  eqn := e.eqn
  holo := e.holo
  image := by
    rw [Set.range_comp,Function.Surjective.range_eq (show Function.Surjective
      (base (W := e.domain)) from fun z => ⟨lift z,base_lift z⟩),Set.image_univ,e.image]
  inside x := e.inside (base x)
  proj x := (equiv B x).symm.toRingHom.comp (e.proj (base x))
  onto x := (equiv B x).symm.surjective.comp (e.onto (base x))
  kernel x g := by
    change (equiv B x).symm (e.proj (base x) g) = 0 ↔ _
    rw [map_eq_zero_iff _ (equiv B x).symm.injective]
    exact e.kernel _ _
  constants x c g hg := by
    apply (equiv B x).symm_apply_eq.mpr
    have m : (base x).val ∈ (cut k).obj (push e.domain) :=
      ⟨_,(base x).property,rfl⟩
    refine (e.constants (base x) c g hg).trans ?_
    symm
    refine (equiv_apply B x _ x.property (scalars B _ c) m).trans ?_
    rw [← germ_res_apply (B k).ring.obj (homOfLE (back e.domain)) _ m
      ((B k).scalar e.domain c),(B k).natural]
    rfl
  sections V f hf x hx := by
    obtain ⟨U,i,s,m,H⟩ := e.sections V f hf (base x) hx
    refine ⟨push U,push_mono i,extend B U s,⟨_,m,base_eq x⟩,fun y => ?_⟩
    let z : push e.domain := ⟨y.val,push_mono i y.property⟩
    have l : (base z).val ∈ (cut k).obj (push U) := by
      change inc k (base z).val ∈ push U
      rw [base_eq]; exact y.property
    obtain ⟨hy,p⟩ := H ⟨(base z).val,back U l⟩
    refine ⟨hy,?_⟩
    apply (equiv B z).eq_symm_apply.mpr
    refine (equiv_apply B z _ y.property (extend B U s) l).trans ?_
    rw [extend,pick,Function.update_self,germ_res_apply]
    exact p

def space : ComplexSpace Y where
  toLocalComplexSheaf := localSheaf B
  hausdorff := by change T2Space total; infer_instance
  cover := by
    rintro ⟨k,x⟩
    obtain ⟨n,e,h⟩ := (B k).cover x
    exact ⟨n,chart B e,⟨x,h,rfl⟩⟩

lemma global (e : AnalyticChart (B k).toLocalComplexSheaf n)
    (h : GlobalChartCoordinates (B k) e) :
    GlobalChartCoordinates (space B) (chart B e) := by
  obtain ⟨F,H⟩ := h
  refine ⟨fun i => pick B ⊤ k (F i),fun y i => ?_⟩
  obtain ⟨g,p,q⟩ := H (base y) i
  refine ⟨g,p,?_⟩
  apply (equiv B y).symm_apply_eq.mpr
  refine q.trans ?_
  symm
  exact (equiv_apply B y ⊤ trivial (pick B ⊤ k (F i)) trivial).trans
    (congrArg (germ (B k).ring.obj ⊤ (base y).val trivial) (Function.update_self _ _ _))

lemma axes (e : AnalyticChart (B k).toLocalComplexSheaf n) (h : axesChart (B k) e) :
    axesChart (space B) (chart B e) := by
  refine ⟨h.1,?_,fun y => ?_,global B e h.2.2.2⟩
  · change Set.range (e.coord ∘ base) = locus n
    rw [Set.range_comp,Function.Surjective.range_eq (show Function.Surjective
      (base (W := e.domain)) from fun z => ⟨lift z,base_lift z⟩),Set.image_univ,h.2.1]
  · apply Ideal.ext
    intro g
    change (equiv B y).symm (e.proj (base y) g) = 0 ↔ g ∈ mixed (e.coord (base y))
    rw [map_eq_zero_iff _ (equiv B y).symm.injective,← RingHom.mem_ker,h.2.2.1]
    exact Iff.rfl

def indexed (c : ℕ → ℂ) : GlobalHolomorphic (space B) :=
  (fun k => (B k).scalar ⊤ (c k) : Sec B ⊤)

lemma indexed_value (c : ℕ → ℂ) (x : Z k) :
    globalValue (space B) (indexed B c) (inc k x) = c k := by
  obtain ⟨n,e,h⟩ := (space B).cover (inc k x)
  let y : e.domain := ⟨inc k x,h⟩
  obtain ⟨g,hg⟩ := e.onto y (globalGerm (space B) (indexed B c) _)
  rw [value_eq e y _ g hg]
  obtain ⟨v,V,q,_⟩ := residue (A := space B) e y
  rw [← V,hg,← q (c k)]
  apply congrArg v
  apply (iso B x).injective
  exact ((present B x).choose_spec ⊤ trivial (indexed B c)).trans
    ((present B x).choose_spec ⊤ trivial ((space B).scalar ⊤ (c k))).symm

lemma hull_indices (K : Set Y) (k : ℕ) (x : Z k)
    (hx : inc k x ∈ (space B).holomorphicHull K) : k ∈ Sigma.fst '' K := by
  classical
  let c := fun j => if j ∈ Sigma.fst '' K then (0 : ℂ) else 1
  have h := hx.2 (indexed B c)
  rw [indexed_value] at h
  by_contra e
  have L : ‖c k‖ ≤ 0 := by
    refine h.trans (csSup_le (hx.1.image _) ?_)
    rintro _ ⟨⟨j,y⟩,hy,rfl⟩
    change ‖globalValue (space B) (indexed B c) (inc j y)‖ ≤ 0
    rw [indexed_value]
    have m : j ∈ Sigma.fst '' K := ⟨⟨j,y⟩,hy,rfl⟩
    rw [show c j = 0 from ite_eq_left m,norm_zero]
  rw [show c k = 1 from ite_eq_right e,norm_one] at L
  exact one_pos.not_ge L

variable (D : ∀ k, AnalyticChart (B k).toLocalComplexSheaf (k+1))
  (T : ∀ k, (D k).domain = ⊤) (H : ∀ k, axesChart (B k) (D k))
include T H in
lemma properties_space : properties (space B) := by
  have m (j : ℕ) (x : Z j) : inc j x ∈ (chart B (D j)).domain :=
    ⟨x,by rw [T]; trivial,rfl⟩
  have P (j : ℕ) (x : Z j) := chart_properties (A := space B) (chart B (D j))
    ⟨inc j x,m j x⟩ (axes B _ (H j)).2.1 ((axes B _ (H j)).2.2.1 _)
  refine ⟨?_,⟨?_,(space B).hausdorff,?_,?_,?_⟩,?_⟩
  · rintro ⟨j,x⟩; exact (P j x).2
  · change SecondCountableTopology total
    infer_instance
  · intro K hK
    have C : Continuous (Sigma.fst : total → ℕ) :=
      continuous_def.mpr fun s _ => isOpen_sigma_fst_preimage s
    have F : (Sigma.fst '' K).Finite := (hK.image C).finite_of_discrete
    choose L c l using fun j => bounded_part (A := space B) K hK (chart B (D j)) (axes B _ (H j))
    apply (F.isCompact_biUnion (fun j _ => c j)).of_isClosed_subset (closed_hull _)
    rintro ⟨j,x⟩ h
    exact Set.mem_iUnion₂.mpr ⟨j,hull_indices B K j x h,l j _ h (m j x)⟩
  · rintro ⟨j,x⟩ ⟨a,y⟩ h
    by_cases e : j = a
    · subst a
      exact separates (A := space B) (chart B (D j)) (axes B _ (H j)).2.2.2
        _ _ (m j x) (m j y) h
    let c := fun i => if i = j then (1 : ℂ) else 0
    refine ⟨indexed B c,?_⟩
    change globalValue _ _ (inc j x) ≠ globalValue _ _ (inc a y)
    rw [indexed_value,indexed_value]
    simp [c,Ne.symm e]
  · rintro ⟨j,x⟩
    exact ⟨_,chart B (D j),m j x,(axes B _ (H j)).2.2.2⟩
  · rintro ⟨j,x⟩; exact (P j x).1

end Union

open FourVolumes.AN05.Axes.Union

theorem unbounded : exampleType := by
  choose B D T C H using component_chart
  have m (k : ℕ) : origin k ∈ (D k).domain := by rw [T]; trivial
  let y (k : ℕ) := Union.lift (W := (D k).domain) ⟨origin k,m k⟩
  have zero (k : ℕ) : (chart B (D k)).coord (y k) = 0 := by
    change (D k).coord (base (Union.lift _)) = _
    rw [base_lift,C]
    rfl
  refine ⟨space B,properties_space B D T H,?_,?_,?_⟩
  · intro k
    refine ⟨chart B (D k),?_,fun z => ⟨(base z).val,(base_eq z).symm,C k _⟩,axes B _ (H k)⟩
    change (inc k '' ((D k).domain : Set (Z k))) = _
    rw [T,Opens.coe_top,Set.image_univ]
    rfl
  · intro k
    exact chart_cotangent (A := space B) (chart B (D k)) (y k) (zero k)
      ((axes B _ (H k)).2.2.1 _)
  · intro N F hf f h
    exact Nat.not_succ_le_self N (embedding_bound (A := space B) (chart B (D N))
      (y N) (zero N) ((axes B _ (H N)).2.2.1 _) hf f h)

end FourVolumes.AN05.Axes
