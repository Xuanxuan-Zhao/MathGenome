import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelPairing
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.IncidencePhase
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_02

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_06
noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN19.Incidence
open Bolker
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {l n : ℕ} {Y : Opens (E l)} {X : Opens (E n)}

private def bar (u : TestSpace X) : TestSpace X :=
  let h : tsupport (fun x => star (u x)) ⊆ tsupport u :=
    closure_mono fun _ ha hb => ha (by simp [hb])
  ⟨_, Complex.conjCLE.contDiff.comp u.contDiff,
    u.hasCompactSupport.of_isClosed_subset isClosed_closure h, h.trans u.tsupport_subset⟩

private lemma restrict_zero {K : Kernel X} {U V : Opens (E n)} (hu : U ≤ X) (hv : V ≤ X)
    (h : ∀ v u : TestSpace X, tsupport v ⊆ U → tsupport u ⊆ V → kernelAction K u v = 0)
    (φ : RectangleTest X X) (hs : tsupport φ ⊆ rectangle U V) : K φ = 0 := by
  let L : RectangleTest U V →L[ℂ] ℂ := K.comp (TestFunction.monoCLM ℂ)
  have eq (ψ : RectangleTest U V) (χ : KernelTest X) (he : ⇑ψ = ⇑χ) : L ψ = K χ := by
    apply congrArg K
    apply TestFunction.ext
    have sub : rectangle U V ≤ kernelDomain X := Set.prod_mono hu hv
    intro x
    change (TestFunction.monoCLM ℂ ψ : KernelTest X) x = χ x
    rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,sub⟩,he]
  have e : L = 0 := by
    apply KernelPairing.rectangle_ext
    intro v u
    let a : TestSpace X := ⟨v,v.contDiff,v.hasCompactSupport,v.tsupport_subset.trans hu⟩
    let b : TestSpace X := ⟨u,u.contDiff,u.hasCompactSupport,u.tsupport_subset.trans hv⟩
    exact (eq _ (kernelTensor a b) rfl).trans (h a b v.tsupport_subset u.tsupport_subset)
  rw [← eq ⟨φ,φ.contDiff,φ.hasCompactSupport,hs⟩ φ rfl,e]
  rfl

private lemma compact_normal {P : FioLimits.Patch Y X 1} {K : Kernel X}
    (hn : Normal (single P) K) (S : Set (E n)) (hc : IsCompact S)
    (hz : ∀ u : TestSpace X, (∀ x ∈ S, u x = 0) →
      ∀ f : TestSpace Y, phaseAction P.K u f = 0) :
    kernelSupport K ⊆ S ×ˢ S := by
  obtain ⟨T,hT⟩ := hn
  let U : Opens (E n) := ⟨(X : Set _) ∩ Sᶜ, X.isOpen.inter hc.isClosed.isOpen_compl⟩
  have hu : U ≤ X := Set.inter_subset_left
  have zero (u : TestSpace X) (hs : tsupport u ⊆ U) (f : TestSpace Y) :
      FioLimits.pair f (T u) = 0 := by
    rw [(hT u).1]
    exact Finset.sum_eq_zero fun _ _ => hz u
      (fun x h => image_eq_zero_of_notMem_tsupport (fun e => (hs e).2 h)) f
  intro z h
  have act (v u : TestSpace X) :
      kernelAction K u v = ∫ y, star (T (bar v) y) * T u y :=
    (hT u).2 (bar v) v (fun x => (star_star (v x)).symm)
  constructor
  · by_contra e
    apply h.2
    refine Set.mem_sUnion.mpr ⟨rectangle U X, ⟨(rectangle U X).isOpen,
      Set.prod_mono hu le_rfl, restrict_zero hu le_rfl ?_⟩, ⟨h.1.1,e⟩,h.1.2⟩
    intro v u hv _
    have sub : tsupport (bar v) ⊆ tsupport v :=
      closure_mono fun _ ha hb => ha (show star (v _) = 0 by rw [hb,star_zero])
    have he := congrArg (fun a : ℂ => conj a) (zero (bar v) (sub.trans hv) (bar (T u)))
    unfold FioLimits.pair at he
    simp only [← integral_conj,map_zero] at he
    rw [act, ← he]
    congr 1
    funext y
    change _ = star (star (T u y) * _)
    rw [star_mul,star_star]
  · by_contra e
    apply h.2
    refine Set.mem_sUnion.mpr ⟨rectangle X U, ⟨(rectangle X U).isOpen,
      Set.prod_mono le_rfl hu, restrict_zero le_rfl hu ?_⟩, h.1.1,h.1.2,e⟩
    intro v u _ hs
    rw [act]
    exact zero u hs (bar (T (bar v)))

private def chartX (e : Nonempty X) : OpenPartialHomeomorph X (E n) where
  toFun := Subtype.val
  invFun := (X.openPartialHomeomorphSubtypeCoe e).symm
  source := Set.univ
  target := X
  map_source' := fun x _ => x.property
  map_target' := fun _ _ => trivial
  left_inv' := fun _ h => (X.openPartialHomeomorphSubtypeCoe e).left_inv h
  right_inv' := by
    intro x hx
    exact (X.openPartialHomeomorphSubtypeCoe e).right_inv (by simpa using hx)
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := by simpa using (X.openPartialHomeomorphSubtypeCoe e).continuousOn_symm
  open_source := isOpen_univ
  open_target := X.isOpen

private def atlasX (e : Nonempty X) : SmoothAtlas n where
  Base := X
  Index := Unit
  chart _ := chartX e
  cover _ := ⟨(),trivial⟩
  smooth _ _ := contDiffOn_id.congr fun _ h => (chartX e).right_inv h.1

private def lineX (e : Nonempty X) : FrameBundle (atlasX e) 1 where
  S _ _ _ := 1
  smooth _ _ _ _ := contDiffOn_const
  unit _ _ _ := rfl
  cocycle _ _ _ _ _ _ := one_mul _

private lemma id_deriv (e : Nonempty X) (i j : (atlasX e).Index) {x : E n} (h : x ∈ X) :
    fderiv ℝ (JointExpansions.AN19.transition (atlasX e) i j) x =
      ContinuousLinearMap.id ℝ (E n) := by
  have he : JointExpansions.AN19.transition (atlasX e) i j =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem (X.isOpen.mem_nhds h) fun _ hy => (chartX e).right_inv hy
  rw [he.fderiv_eq, fderiv_id]

private def scalarX (e : Nonempty X) (K : Kernel X) : BundleKernel (lineX e) (lineX e) where
  val _ _ _ _ := K
  glue i j k a b c φ hs := by
    refine ⟨fun _ _ => φ, ?_, by simp; rfl⟩
    intro d f
    funext z
    by_cases hz : z ∈ overlap (atlasX e) i k ×ˢ overlap (atlasX e) j a
    · rw [Set.indicator_of_mem hz]
      have hd : absJacobian (JointExpansions.AN19.transition (atlasX e) i k) z.1 = 1 := by
        rw [absJacobian,id_deriv e i k hz.1.1]
        change |LinearMap.det (LinearMap.id : E n →ₗ[ℝ] E n)| = 1
        simp
      have h1 : JointExpansions.AN19.transition (atlasX e) i k z.1 = z.1 :=
        (chartX e).right_inv hz.1.1
      have h2 : JointExpansions.AN19.transition (atlasX e) j a z.2 = z.2 :=
        (chartX e).right_inv hz.2.1
      simp [hd,h1,h2,lineX,Subsingleton.elim b d,Subsingleton.elim c f]
      rfl
    · rw [Set.indicator_of_notMem hz]
      exact image_eq_zero_of_notMem_tsupport fun h => hz (hs h)

private lemma properX (e : Nonempty X) (K : Kernel X) (S : Set (E n))
    (hc : IsCompact S) (hx : S ⊆ X) (hk : kernelSupport K ⊆ S ×ˢ S) :
    BundleProperlySupported (scalarX e K) := by
  let R : Set (X × X) := bundleKernelSupport (scalarX e K)
  have closed : IsClosed R := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨i,j,W,_,_,ho,hm,hw,hz⟩ := not_not.mp hp
    have cont : Continuous (fun p : X × X => (p.1.val,p.2.val)) := by fun_prop
    exact Filter.mem_of_superset ((ho.preimage cont).mem_nhds (x := p) hm)
      fun q h neg => neg ⟨i,j,W,trivial,trivial,ho,h,hw,hz⟩
  have sub : R ⊆ (Subtype.val ⁻¹' S : Set X) ×ˢ (Subtype.val ⁻¹' S : Set X) := by
    intro p hp
    apply hk (a := (p.1.val,p.2.val))
    refine ⟨⟨p.1.property,p.2.property⟩,?_⟩
    rintro ⟨W,⟨ho,hw,hz⟩,hm⟩
    exact hp ⟨(),(),W,trivial,trivial,ho,hm,hw,fun _ _ => hz⟩
  have compact : IsCompact (Subtype.val ⁻¹' S : Set X) := by
    rw [IsInducing.subtypeVal.isCompact_iff]
    have eq : (Subtype.val : X → E n) '' (Subtype.val ⁻¹' S : Set X) = S := by
      ext x
      exact ⟨by rintro ⟨x,h,rfl⟩; exact h, fun h => ⟨⟨x,hx h⟩,h,rfl⟩⟩
    exact (congrArg IsCompact eq).mpr hc
  have hR := (compact.prod compact).of_isClosed_subset closed sub
  exact ⟨fun C h => hR.inter_right (h.isClosed.preimage continuous_fst),
    fun C h => hR.inter_right (h.isClosed.preimage continuous_snd)⟩


private lemma inverseX (inv : MicrolocalInverse.Expected.twoSided) {K : Kernel X}
    {z : E n × E n} (hz : z.1 ∈ X) (hn : z.2 ≠ 0)
    (S : Set (E n)) (hc : IsCompact S) (hx : S ⊆ X) (hk : kernelSupport K ⊆ S ×ˢ S)
    (hp : IsPsi (1 - n : ℝ) K) (he : KernelEllipticAt (1 - n : ℝ) K z) :
    Parametrix K z := by
  let e : Nonempty X := ⟨⟨z.1,hz⟩⟩
  let x : (atlasX e).Base := (⟨z.1,hz⟩ : X)
  let ξ : AtlasCovector (atlasX e) x :=
    { coord := fun _ _ => z.2
      glue := by
        intro i j _ _
        have h : JointExpansions.AN19.transition (atlasX e) i j ((atlasX e).chart j x) = z.1 :=
          (chartX e).right_inv hz
        rw [cotangentTransition,h,id_deriv e j i hz,ContinuousLinearMap.adjoint_id]
        rfl }
  let p : PuncturedCotangent (atlasX e) := ⟨⟨x,ξ⟩,fun _ _ => hn⟩
  have hproper : BundleCalculus.Proper (1 - n : ℝ) (scalarX e K) := by
    refine ⟨properX e K S hc hx hk, ?_, fun _ _ _ => hp⟩
    intro i j a b
    obtain ⟨k,hk',hpair⟩ := hp.1
    have eq : {w : E n × E n | w ∈ rectangle (patch (atlasX e) i) (patch (atlasX e) j) ∧
        ((atlasX e).chart i).symm w.1 ≠ ((atlasX e).chart j).symm w.2} =
        {w : E n × E n | w ∈ kernelDomain X ∧ w.1 ≠ w.2} := by
      ext w
      refine ⟨fun h => ⟨h.1, fun h' => h.2 (congrArg (chartX e).symm h')⟩,
        fun h => ⟨h.1, fun h' => h.2 ?_⟩⟩
      exact ((chartX e).right_inv h.1.1).symm.trans
        ((congrArg (chartX e) h').trans ((chartX e).right_inv h.1.2))
    dsimp only
    rw [eq]
    exact ⟨k,hk',hpair⟩
  have hell : BundleEllipticAt (1 - n : ℝ) (scalarX e K) p := by
    obtain ⟨V,a,ha,hs,G,hG,c,R,hc',hr,hb⟩ := he
    refine ⟨(),trivial,V,fun w _ _ => a w,ha.choose_spec.1.choose,fun _ _ => ha,
      fun _ _ => hs,G,hG,c,R,hc',hr,?_⟩
    intro w hw hR v hv
    have eq : (fun _ _ => a w : Matrix (Fin 1) (Fin 1) ℂ) = a w • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      simp [Subsingleton.elim i j]
    have ev : Matrix.toEuclideanLin (a w • (1 : Matrix (Fin 1) (Fin 1) ℂ)) v = a w • v := by
      ext i
      simp [Matrix.toEuclideanLin]
    refine (hb w hw hR).trans_eq ?_
    exact (congrArg norm ((congrArg (fun A : Matrix (Fin 1) (Fin 1) ℂ =>
      Matrix.toEuclideanLin A v) eq).trans ev) |>.trans (by rw [norm_smul,hv,mul_one])).symm
  obtain ⟨G,hG,hpG,B,hB,_,L,R,hL,hR,hr,_⟩ := inv hproper hell
  rw [neg_sub] at hB
  exact ⟨atlasX e,(),fun _ => rfl,rfl,lineX e,scalarX e K,B,fun _ _ _ _ => rfl,
    HEq.rfl,hB,G,hG,⟨p,hpG,trivial,rfl⟩,L,R,hL,hR,hr⟩

private lemma essential {g : Z l n → ℂ} {q : Z l n × E 1}
    (ht : q.2 ≠ 0) (h : amp g q ≠ 0) : q ∈ phaseEssentialSupport (amp g) := by
  refine ⟨ht,?_⟩
  rintro ⟨V,hV,hq,hb⟩
  obtain ⟨C,hC,he⟩ := hb (-1) [] []
  have hp := norm_pos_iff.mpr h
  have ht' := norm_pos_iff.mpr ht
  let R := (C / ‖amp g q‖ + 1) / ‖q.2‖
  have hr : 0 < R := by unfold R; positivity
  have eq : ‖R • q.2‖ = C / ‖amp g q‖ + 1 := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,div_mul_cancel₀ _ ht'.ne']
  have h1 : 1 ≤ ‖R • q.2‖ := by rw [eq]; exact le_add_of_nonneg_left (by positivity)
  have low : C / ‖amp g q‖ < rho (R • q.2) :=
    lt_of_lt_of_le (by rw [eq]; linarith : C / ‖amp g q‖ < ‖R • q.2‖)
      (Real.le_sqrt_of_sq_le (by linarith))
  have hh := he (q.1,R • q.2) ⟨(hV.2 q hq).2 R hr,h1⟩
  change ‖amp g q‖ ≤ C * rho (R • q.2) ^ ((-1 : ℝ) - ((0 : ℕ) : ℝ)) at hh
  rw [Nat.cast_zero,sub_zero,Real.rpow_neg_one,← div_eq_mul_inv] at hh
  have pos : 0 < rho (R • q.2) := lt_of_le_of_lt (by positivity) low
  exact (not_lt.mpr ((le_div_iff₀ pos).mp hh)) (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp low)

private lemma lift_formula {P : FioLimits.Patch Y X 1} {F : Z l n → ℝ}
    (hf : P.φ = phase F) (q : Z l n × E 1) :
    Bolker.lift P q = ((q.1.1,q.2 0 • dy F q.1),(q.1.2,-(q.2 0 • dx F q.1))) := by
  unfold Bolker.lift
  rw [hf]
  have aux {d : ℕ} (f : E d → ℝ) (x : E d) :
      fderiv ℝ (fun a => q.2 0 * f a) x = q.2 0 • fderiv ℝ f x :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) (q.2 0)) x
  exact Prod.ext (Prod.ext rfl (aux (fun y => F (y,q.1.2)) _))
    (Prod.ext rfl (congrArg Neg.neg (aux (fun x => F (q.1.1,x)) _)))

private lemma unique_lift {P : FioLimits.Patch Y X 1} {F : Z l n → ℝ}
    (hf : P.φ = phase F) {q p : Z l n × E 1}
    (hq : q ∈ active (single P) 0) (he : Bolker.lift P p = Bolker.lift P q) : p = q := by
  obtain ⟨x,t⟩ := p
  obtain ⟨y,u⟩ := q
  have eq : x = y := congrArg (fun c : Rel l n => (c.1.1,c.2.1)) he
  subst x
  have nz : (Bolker.lift P (y,u)).1.2 ≠ 0 := (P.legs _ hq).1
  rw [lift_formula hf] at nz
  rw [lift_formula hf,lift_formula hf] at he
  have hdy : dy F y ≠ 0 := by
    intro h
    exact nz (show u 0 • dy F y = 0 by rw [h,smul_zero])
  have ht : t 0 = u 0 := smul_left_injective ℝ hdy
    (congrArg (fun c : Rel l n => c.1.2) he)
  exact Prod.ext rfl (by ext i; exact Subsingleton.elim i 0 ▸ ht)

private lemma nonzero_total {P : FioLimits.Patch Y X 1} {F : Z l n → ℝ}
    {g : Z l n → ℂ} (hf : P.φ = phase F) (ha : P.a = amp g) (ho : P.order = order l n)
    {q : Z l n × E 1} (hq : q ∈ active (single P) 0) (hne : amp g q ≠ 0)
    {A : SplitBase l n} {s : ℂ} (ht : Total (single P) A (Bolker.lift P q) s) : s ≠ 0 := by
  classical
  obtain ⟨b,rfl,hb⟩ := ht
  rw [Fin.sum_univ_one]
  obtain ⟨S,a,hs,hlim,hb'⟩ := hb 0
  let q₀ : Conversion.Space l n ((single P).N 0) := q
  have eq : S = {q₀} := by
    ext p
    rw [Finset.mem_singleton,← Finset.mem_coe,hs]
    exact ⟨fun h => unique_lift hf hq h.2, by rintro rfl; exact ⟨hq,rfl⟩⟩
  subst S
  obtain ⟨hd,h⟩ := hlim q (Finset.mem_singleton_self _)
  have h0 : phaseOrder (l+n) 1 P.order = 0 := by
    rw [ho,phaseOrder,order]
    push_cast
    ring
  change Tendsto (fun R : ℝ => (R ^ (-phaseOrder (l+n) 1 P.order) : ℝ) •
    P.a (q.1,R • q.2)) atTop (𝓝 (a q)) at h
  simp only [h0,neg_zero,Real.rpow_zero,one_smul,ha] at h
  have eq' : a q = amp g q := tendsto_nhds_unique h tendsto_const_nhds
  rw [hb',Finset.sum_singleton]
  unfold Conversion.transition Conversion.density
  exact mul_ne_zero (mul_ne_zero (eq'.trans_ne hne : a q ≠ 0) (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (inv_pos.mpr (abs_pos.mpr hd))).ne')

private lemma visible_of_weight {P : FioLimits.Patch Y X 1} {F : Z l n → ℝ}
    {g w : Z l n → ℂ} {V : Opens (Z l n)}
    (hf : P.φ = phase F) (ha : P.a = amp g) (ho : P.order = order l n)
    (hs : tsupport w ⊆ V) (hr : twistedRelation P.Ω P.φ = relation V F)
    (hne : ∀ q ∈ criticalSet P.Ω P.φ, w q.1 ≠ 0 → amp g q ≠ 0)
    {z : E n × E n} {v : ℝ} (hi : FiberIntegral (single P) (relation V F) z v)
    (hw : WeightedPoint F w z) : Visible (single P) z := by
  classical
  obtain ⟨y,hF,hw,t,ht,he⟩ := hw
  let c : Rel l n := ((y,t • dy F (y,z.1)),object z)
  have hc : c ∈ twistedRelation P.Ω P.φ := by
    rw [hr]
    exact ⟨(y,z.1),hs (subset_tsupport w hw),hF,t,ht,Prod.ext rfl (Prod.ext rfl he)⟩
  obtain ⟨q,hq,hl⟩ := hc
  change Bolker.lift P q = c at hl
  have base : q.1 = (y,z.1) := congrArg (fun d : Rel l n => (d.1.1,d.2.1)) hl
  have h := hne q hq (by rwa [base])
  have act : q ∈ active (single P) 0 := by
    refine ⟨hq,?_⟩
    change q ∈ phaseEssentialSupport P.a
    rw [ha]
    exact essential ((P.rep.2.1.1.1.2 q hq.1).1) h
  have rel : c ∈ relevant (single P) := Set.mem_iUnion.mpr ⟨0,q,act,hl⟩
  obtain ⟨d,B,hB,hpart,_⟩ := hi
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((hpart c rel rfl).trans_ne one_ne_zero)
  unfold Piece.share at hj
  split at hj
  next hmem =>
    have htot := (hB j).total _ hmem.1
    rw [hmem.2,← hl] at htot
    exact ⟨c,rel,rfl,_,_,by rw [← hl]; exact htot,nonzero_total hf ha ho act h htot⟩
  next => exact (hj rfl).elim

theorem hypersurface_conditional (normal : Bolker.Expected.normal) : Expected.hypersurface := by
  intro l n Y X F w b c hF hw hc hs hreg hb hb' hd hd' g
  obtain ⟨V,hV,hsub,hr,D,T,hD,hT,rep,rel,top,_⟩ :=
    incidence Y X F w b c hF hw hc hs hreg hb hb' hd hd'
  let S := Prod.snd '' tsupport w
  have hS : IsCompact S := IsCompact.image hc continuous_snd
  have hX : S ⊆ X := by rintro _ ⟨z,hz,rfl⟩; exact (hs hz).2
  have supp : tsupport (amp g) ⊆ (tsupport w) ×ˢ Set.univ := by
    apply closure_minimal _ ((isClosed_tsupport _).prod isClosed_univ)
    intro q hq
    refine ⟨subset_tsupport w ?_,trivial⟩
    intro h
    apply hq
    simp [amp,g,halfWeight,h]
  let P : FioLimits.Patch Y X 1 :=
    { Ω := cone V
      φ := phase F
      a := amp g
      order := order l n
      K := T
      rep := rep
      properSupport := by
        refine ⟨Prod.fst '' tsupport w,S,IsCompact.image hc continuous_fst,?_,hS,hX,?_⟩
        · rintro _ ⟨z,hz,rfl⟩
          exact (hs hz).1
        · intro q hq
          exact ⟨⟨Set.mem_image_of_mem _ (supp hq).1,Set.mem_image_of_mem _ (supp hq).1⟩,trivial⟩
      legs := by
        intro q hq
        have mem : ((q.1.1,fderiv ℝ (fun y => phase F ((y,q.1.2),q.2)) q.1.1),
            (q.1.2,-fderiv ℝ (fun x => phase F ((q.1.1,x),q.2)) q.1.2)) ∈ relation V F :=
          rel ▸ (show _ ∈ twistedRelation (cone V) (phase F) from ⟨q,hq.1,rfl⟩)
        obtain ⟨z,hz,hf,t,ht,he⟩ := mem
        have hy := congrArg (fun p : Rel l n => p.1.2) he
        have hx := congrArg (fun p : Rel l n => p.2.2) he
        obtain ⟨hy',hx'⟩ := hr z hz hf
        exact ⟨hy.symm.trans_ne (smul_ne_zero ht hy'),
          (neg_injective hx).symm.trans_ne (smul_ne_zero ht hx')⟩ }
  refine ⟨V,hV,hsub,hr,D,P,hD,hT,rfl,rfl,rfl,rfl,rel,?_⟩
  intro bol
  obtain ⟨K,hN,hpsi,hpoint⟩ := normal _ _ _ bol
  have ord : 2 * order l n + ((l : ℝ) - n)/2 = 1 - n := by unfold order; ring
  rw [ord] at hpsi hpoint
  refine ⟨K,hN,hpsi,?_⟩
  have support : kernelSupport K ⊆ S ×ˢ S := by
    apply compact_normal hN S hS
    intro u hu f
    obtain ⟨a,ha,eq⟩ := hT (productTest f u)
    have az : a = 0 := by
      apply TestFunction.ext
      intro z
      rw [ha]
      change halfWeight w b c z * (f z.1 * u z.2) = 0
      by_cases h : w z = 0
      · simp [halfWeight,h]
      · rw [hu z.2 (Set.mem_image_of_mem _ (subset_tsupport w h)),mul_zero,mul_zero]
    exact eq.trans (by rw [az,map_zero])
  intro z hz hn hwz
  obtain ⟨v,hi,hpr,hvis⟩ := hpoint z hz hn
  have hv := visible_of_weight (P := P) (g := g) rfl rfl rfl hV rel
    (fun q hq h => (top q hq h).1) hi hwz
  obtain ⟨pos,ell⟩ := hvis hv
  exact ⟨⟨v,pos,hpr⟩,ell,inverseX MicrolocalInverse.twoSided hz hn S hS hX support hpsi.1 ell⟩

end JointExpansions.AN19.Incidence

theorem _root_.«JointExpansions».«AN19».«Incidence».«hypersurface» : _root_.«JointExpansions».«AN19».«Incidence».«Expected».«hypersurface» :=
  @_root_.«JointExpansions».«AN19».«Incidence».«hypersurface_conditional» (@_root_.«JointExpansions».«AN19».«Bolker».«normal»)
