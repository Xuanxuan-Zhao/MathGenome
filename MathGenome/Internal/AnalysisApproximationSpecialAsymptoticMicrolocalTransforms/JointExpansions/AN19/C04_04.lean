import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InverseRecursion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DetectorConstruction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_01
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C04_03
noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.OperatorAction
open _root_.JointExpansions.AN19.Composition DetectorConstruction LocalMapping ProperCalculus CompactComposition Bookkeeping
open private patchCut localize from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InverseRecursion
open private peq pc coord_len from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SummationTail
open private decay decayLp from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevEmbedding
open private transposed transferTest extension from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping
open P102.U4 (testToSchwartz)
open P102.Specs.U3.TemperedFourier (Induces)
variable {n : ℕ} {U V W : Opens (E n)} {m l s : ℝ} {a b : Sym n}
  {K L M : Kernel U} {q : E n × E n} {G : Set (E n × E n)}
  {A B : DistributionSpace U →L[ℂ] DistributionSpace U}

private lemma dual_prod (h : ProductKernel K L M) (ha : DualAction K A)
    (hb : DualAction L B) : DualAction M (A.comp B) := by
  obtain ⟨_,T,ht,e⟩ := h
  obtain ⟨S,hs,ea⟩ := ha
  obtain ⟨R,hr,eb⟩ := hb
  refine ⟨R.comp S,fun u v => ?_,fun u v => (ea _ _).trans (eb _ _)⟩
  rw [e,hs,ContinuousLinearMap.comp_apply,← hr,ht.1]
  unfold testPairing
  simp only [mul_comm]

private lemma dual_sub (ha : DualAction K A) (hb : DualAction L B) :
    DualAction (K-L) (A-B) := by
  obtain ⟨S,hs,ea⟩ := ha
  obtain ⟨R,hr,eb⟩ := hb
  refine ⟨S-R,fun u v => ?_,fun u v => ?_⟩
  · change kernelAction K u v - kernelAction L u v = _
    rw [hs,hr]
    unfold testPairing
    rw [← integral_sub]
    · apply integral_congr_ae
      filter_upwards with x
      exact (sub_mul _ _ _).symm
    all_goals
      unfold euclideanVolume
      apply Continuous.integrable_of_hasCompactSupport
      · fun_prop
      · exact u.hasCompactSupport.mul_left
  · change A u v - B u v = u (S v - R v)
    rw [ea,eb,map_sub]

private lemma proper_sub (hk : ProperlySupported K) (hl : ProperlySupported L) :
    ProperlySupported (K-L) := by
  rw [sub_eq_add_neg]
  apply proper_add hk
  have he : kernelSupport (-L) = kernelSupport L := by
    simp [kernelSupport]
  unfold ProperlySupported
  rw [he]
  exact hl

private lemma weak (u : DistributionSpace U) (θ : TestSpace U) :
    ∃ s : ℝ, MemLp (sobolevWeight s (localizedFourier u θ)) 2 (euclideanVolume n) := by
  obtain ⟨_,_,_,_,_,_,hc,N,h⟩ := CompactTransform.localized u θ
  obtain ⟨C,hC,e⟩ := h []
  let r : ℝ := -(n : ℝ) - 1
  refine ⟨r - N, ((decayLp (n := n) (t := r) (by unfold r; linarith)).const_mul C).mono' ?_ ?_⟩
  · have hg : Continuous (fun ξ : E n => rho ξ ^ (r - N)) :=
      Continuous.rpow_const (by unfold rho; fun_prop) (fun ξ => Or.inl (by unfold rho; positivity))
    exact (hg.smul hc.continuous).aestronglyMeasurable
  filter_upwards with ξ
  rw [norm_weight]
  have hp : 0 < rho ξ := by unfold rho; positivity
  apply (mul_le_mul_of_nonneg_left (show ‖localizedFourier u θ ξ‖ ≤ C * rho ξ ^ N from e ξ)
    (Real.rpow_nonneg hp.le (r-N))).trans
  change _ ≤ C * rho ξ ^ r
  rw [Real.rpow_sub hp,Real.rpow_natCast]
  exact le_of_eq (by field_simp)

private lemma rep_mem {t : Tempered n} {f : E n → ℂ}
    (h : memSobolev s t) (hf : Induces (fourierDual t) f) :
    MemLp (sobolevWeight s f) 2 (euclideanVolume n) := by
  obtain ⟨g,hg,he⟩ := h
  have loc {j : E n → ℂ} (hj : Induces (fourierDual t) j) : LocallyIntegrable j volume := by
    apply locallyIntegrable_iff.mpr
    intro D hD
    obtain ⟨b,hb⟩ := ProperAction.compact_cutoff (U := ⊤) hD (Set.subset_univ _)
    apply (hj (testToSchwartz n ℂ b)).1.integrableOn.congr_fun _ hD.measurableSet
    intro x hx
    change j x * b x = j x
    rw [(hb x hx).self_of_nhds,mul_one]
  have eq : g =ᵐ[volume] f := by
    apply ae_eq_of_integral_contDiff_smul_eq (loc he) (loc hf)
    intro k hk hK
    let φ := (hK.comp_left (show Complex.ofReal 0 = 0 by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hk)
    have e := (he φ).2.symm.trans (hf φ).2
    change (∫ x, g x * (k x : ℂ)) = ∫ x, f x * (k x : ℂ) at e
    simpa only [Complex.real_smul,mul_comm] using e
  apply MemLp.ae_eq _ hg
  filter_upwards [eq] with x hx
  simp [sobolevWeight,hx]

private lemma regularize (hk : IsPsiMinusInfinity K) (hp : ProperlySupported K)
    (ha : DualAction K A) (u : DistributionSpace U) (r : ℝ) : memLocalSobolev r (A u) := by
  intro χ
  obtain ⟨ψ,hψ,_⟩ := (ProperAction.localization ⟨hk 0,hp⟩).1 χ
  obtain ⟨θ,hθ⟩ := ProperAction.compact_cutoff ψ.hasCompactSupport ψ.tsupport_subset
  obtain ⟨t,ht⟩ := weak u θ
  let d := t-r
  obtain ⟨p,L,hp',hL,e⟩ := ProperAction.local_rectangle (hk d) χ ψ
  obtain ⟨a,h,hs,act⟩ := ProperAction.localized_amplitude hp' hL χ ψ
  have hex : Exact K χ ψ d a := ⟨h,hs,fun v w => (e v w).1.trans (act v w)⟩
  obtain ⟨N,C,hC,H⟩ := WeightedMapping.mapping n t d (tsupport χ) χ.hasCompactSupport
  obtain ⟨D,hD,bd⟩ := C01_02.finite_bounds (h.2.2 _ (Set.subset_univ _) χ.hasCompactSupport) N
  obtain ⟨T,add,_,bound,op⟩ := H 0 a h (by simpa only [sub_zero] using
    (show ∀ x ξ, x ∉ tsupport χ → a (x,ξ) = 0 from fun x ξ hx => hs x hx ξ))
  obtain ⟨S,hS,ea⟩ := ha
  obtain ⟨v,hv,hf⟩ := extension u θ
  obtain ⟨w,hw,hg⟩ := extension (A u) χ
  let z : SobolevSpace n t := ⟨v,_,ht,hf⟩
  have eq : (T z).val = w := by
    apply ContinuousLinearMap.ext
    intro φ
    refine congrFun ?_ φ
    apply (P102.U4.testToSchwartz_denseRange n ℂ).equalizer (T z).val.continuous w.continuous
    funext i
    obtain ⟨j,hj,ej⟩ := transposed hψ hθ hS hex i
    simp only [Function.comp_apply,hw,ea,← hj,← hv]
    exact transferTest T add (mul_nonneg hC hD) (bound D hD (by simpa only [sub_zero] using bd))
      i j (fun k y hy => (op k y hy (testToSchwartz n ℂ i)).2.trans ((ej k).trans (hy (testToSchwartz n ℂ j)).symm)) z
  rw [← eq] at hg
  simpa [d] using rep_mem (T z).property hg

private lemma widen (h : OpenCone V G) (hv : V ≤ U) : OpenCone U G :=
  ⟨h.1,fun z hz => ⟨hv (h.2 z hz).1,(h.2 z hz).2⟩⟩

private lemma shrink (hg : ConicNeighborhood V q G) :
    ∃ (X D : Set (E n)) (H : Set (E n × E n)), IsCompact X ∧ X ⊆ V ∧ IsClosed D ∧
      (∀ y ∈ D, ‖y‖ = 1) ∧ X ×ˢ D ⊆ G ∧ ConicNeighborhood V q H ∧
      ∀ z ∈ H, z.1 ∈ interior X ∧ ray z.2 ∈ D := by
  obtain ⟨hx,hn,ht⟩ := hg.1.2 q hg.2
  have hr : (q.1,ray q.2) ∈ G := ht _ (inv_pos.mpr (norm_pos_iff.mpr hn))
  obtain ⟨A,hA,B,hB,hs⟩ := mem_nhds_prod_iff.mp (hg.1.1.mem_nhds hr)
  obtain ⟨X,hX,hxa,hxv⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr (inter_mem hA (V.isOpen.mem_nhds hx)))
  obtain ⟨Y,hY,hyb,hy⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hB)
  let D := Y ∩ Metric.sphere (0 : E n) 1
  have xv : X ⊆ V := fun _ h => (interior_subset (hxv h)).2
  refine ⟨X,D,interior X ×ˢ rays (interior Y),hX,xv,hY.isClosed.inter Metric.isClosed_sphere,
    fun y h => by simpa using h.2,fun z h => hs ⟨(interior_subset (hxv h.1)).1,interior_subset (hy h.2.1)⟩,
    ⟨product_cone isOpen_interior (interior_subset.trans xv) (rays_open isOpen_interior),
      hxa,hn,hyb⟩,?_⟩
  intro z hz
  refine ⟨hz.1,interior_subset hz.2.2,?_⟩
  simp [ray,norm_smul,norm_ne_zero_iff.mpr hz.2.1]

private lemma norm_ray (ξ : E n) (h : ξ ≠ 0) : ‖ξ‖ • ray ξ = ξ :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

private def Flat (V : Opens (E n)) (q : E n × E n) (a : Sym n) : Prop :=
  ∃ G, ConicNeighborhood V q G ∧ ∃ R : ℝ, 0 < R ∧
    ∀ m : ℝ, ∃ C : Sym n, IsSymbol V m C ∧
      ∀ z ∈ G, R < ‖z.2‖ → a =ᶠ[𝓝 z] C

private lemma flat_rapid (ha : RapidOnCone V G a) (hq : q ∈ G) : Flat V q a := by
  obtain ⟨X,D,H,hX,hv,hD,hd,hs,hh,h⟩ := shrink (V := V) (q := q) (G := G) ⟨ha.2.1,hq⟩
  obtain ⟨Y,F,J,hY,_,hf,hy,hs',hj,h'⟩ := shrink hh
  have cf : IsCompact F := (isCompact_sphere (0 : E n) 1).of_isClosed_subset hf
    (fun y e => by simpa using hy y e)
  obtain ⟨f,hf,hz,he,_⟩ := patchCut V.isOpen (hY.prod cf) (fun z hz => hy _ hz.2)
    hh.1 hs' one_pos
  refine ⟨J,hj,4*1,by norm_num,fun m => ⟨f*a,?_,?_⟩⟩
  · obtain ⟨_,ha'⟩ := ha.1
    apply lower_order (m := min m (-1)) _ (min_le_left _ _)
    apply localize hf (hh.1.1.inter (isOpen_lt continuous_const continuous_snd.norm)) hz
      (ha'.2.1.mono (fun z e => ⟨(hh.1.2 z e.1).1,trivial⟩))
    intro K _ _ α β
    obtain ⟨C,hC,bd⟩ := ha.2.2 _ (lt_of_le_of_lt (min_le_right m (-1)) (by norm_num))
      X D hX hD hd hs α β
    refine ⟨C,hC,fun x _ ξ hξ => ?_⟩
    have hn := (hh.1.2 (x,ξ) hξ.1).2.1
    have t := bd x (interior_subset (h _ hξ.1).1) (ray ξ) (h _ hξ.1).2 ‖ξ‖ (norm_pos_iff.mpr hn)
    rw [norm_ray ξ hn] at t
    exact t
  · intro z hz hr
    have hn := (hj.1.2 z hz).2.1
    have e := he (z.1,ray z.2) ⟨interior_subset (h' _ hz).1,(h' _ hz).2⟩ _ hr
    change f =ᶠ[𝓝 (z.1,‖z.2‖ • ray z.2)] 1 at e
    rw [norm_ray _ hn] at e
    filter_upwards [e] with w hw
    simp [hw]

private lemma expansion_id (a : Sym n) {N : ℕ} (h : 1 ≤ N)
    {z : E n × E n} (hb : b =ᶠ[𝓝 z] 1) : expansion a b N z = a z := by
  unfold expansion
  rw [Finset.sum_eq_single_of_mem 0 (index_mem.mpr (by simpa [degree] using (show 0 < N from h)))]
  · simp [mixed,show coords (0 : MI n) = [] by simp [coords],partials,degree,show b z = 1 from hb.self_of_nhds]
  intro α _ hn
  have hl : coords α ≠ [] := by
    intro e
    have he := coord_len α
    rw [e,List.length_nil] at he
    apply hn
    funext i
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans he.ge)
  have hz : mixed α 0 b z = 0 := by
    unfold mixed
    rw [(peq hb _).eq_of_nhds]
    change partials _ (fun _ => (1 : ℂ)) z = 0
    simp [pc,hl]
  simp [hz]

private lemma flat_identity (hk : IsProperPsi m K) (hl : IsProperPsi 0 L)
    (h : ProductKernel K L M) (ha : HasLocalLeftSymbol V m K a)
    (hb : HasLocalLeftSymbol V 0 L b) (hg : ConicNeighborhood V q G)
    {R : ℝ} (hr : 0 < R) (he : ∀ z ∈ G, R ≤ ‖z.2‖ → b z = 1) :
    ∃ c, HasLocalLeftSymbol V m M c ∧ Flat V q (a-c) := by
  obtain ⟨c,hc,hs⟩ := product_local uniqueSymbol hk hl h ha hb
  rw [add_zero] at hc
  refine ⟨c,hc,G,hg,R,hr,fun r => ?_⟩
  obtain ⟨N,hn⟩ := exists_nat_gt (max (m-r) 0)
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
  refine ⟨0 - (c - expansion a b N),symbol_sub symbol_zero
    (lower_order (hs.1 N hN) (by linarith [le_max_left (m-r) 0])),?_⟩
  intro z hz hR
  have e : b =ᶠ[𝓝 z] 1 := by
    filter_upwards [hg.1.1.mem_nhds hz,(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hR]
      with w hw h'
    exact he w hw (le_of_lt h')
  filter_upwards [e.eventually_nhds] with w hw
  simp [expansion_id a hN hw]

private def UnitNear (U : Opens (E n)) (q : E n × E n) (a : Sym n) : Prop :=
  ∃ G, ConicNeighborhood U q G ∧ ∃ R : ℝ, 0 < R ∧ ∀ z ∈ G, R ≤ ‖z.2‖ → a z = 1

private lemma patch (hg : ConicNeighborhood U q G) {R : ℝ} (hr : 0 < R) :
    ∃ f : Sym n, IsSymbol U 0 f ∧ UnitNear U q f ∧
      ∀ z, z.1 ∈ U → z ∉ G ∩ {w | R < ‖w.2‖} → f =ᶠ[𝓝 z] 0 := by
  obtain ⟨X,D,H,hX,_,hD,hd,hs,hh,h⟩ := shrink hg
  have cd : IsCompact D := (isCompact_sphere (0 : E n) 1).of_isClosed_subset hD
    (fun y e => by simpa using hd y e)
  obtain ⟨f,hf,hz,he,_⟩ := patchCut U.isOpen (hX.prod cd) (fun z hz => hd _ hz.2)
    hg.1 hs hr
  refine ⟨f,hf,⟨H,hh,5*R,by positivity,?_⟩,hz⟩
  intro z hz hR
  have hn := (hh.1.2 z hz).2.1
  have e := he (z.1,ray z.2) ⟨interior_subset (h _ hz).1,(h _ hz).2⟩ ‖z.2‖ (by linarith)
  change f =ᶠ[𝓝 (z.1,‖z.2‖ • ray z.2)] 1 at e
  rw [norm_ray _ hn] at e
  exact e.self_of_nhds

private lemma quant (ha : IsSymbol U m a) :
    ∃ K : Kernel U, IsProperPsi m K ∧ HasLocalLeftSymbol U m K a := by
  obtain ⟨b,hb⟩ := ProperAction.cutoff U
  obtain ⟨K,_,hk,hs⟩ := ProperAction.quantize ha b hb
  exact ⟨K,hk,K,⟨le_rfl,fun _ => rfl⟩,hs⟩

private lemma on_compact {C : Set (E n)} (hc : IsCompact C) (hu : C ⊆ U)
    (hk : IsProperPsi m K) (hl : IsProperPsi l L) :
    ∃ W : Opens (E n), W ≤ U ∧ C ⊆ W ∧ ∃ a b,
      HasLocalLeftSymbol W m K a ∧ HasLocalLeftSymbol W l L b := by
  obtain ⟨D,hD,hd,du⟩ := exists_compact_between hc U.isOpen hu
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff hD du
  obtain ⟨_,a,ha,_,ea⟩ := exact_output hk χ
  obtain ⟨_,b,hb,_,eb⟩ := exact_output hl χ
  let W : Opens (E n) := ⟨interior D,isOpen_interior⟩
  have hw : W ≤ U := interior_subset.trans du
  have e : ∀ x ∈ W, χ x = 1 := fun x hx => (hχ x (interior_subset hx)).self_of_nhds
  exact ⟨W,hw,hd,a,b,exact_local ha ea hw e,exact_local hb eb hw e⟩

open private psub from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.AmplitudeClassical

private lemma exp_diff {f e : Sym n} (hf : IsSymbol V 0 f)
    (ha : IsSymbol V m a) (hb : IsSymbol V m b) (he : IsSymbol V l e)
    (h : ∀ z : E n × E n, z.1 ∈ V → f =ᶠ[𝓝 z] 0 ∨ (a-b) =ᶠ[𝓝 z] e)
    (N : ℕ) : IsSymbol V l (expansion f a N - expansion f b N) := by
  rw [expansion_eq,expansion_eq,← Finset.sum_sub_distrib]
  apply symbol_sum
  intro α _
  have t := (C01_02.symbol_rules ((C01_02.symbol_rules hf).1 0 α)).2.1
    ((C01_02.symbol_rules he).1 α 0)
  have ht := symbol_scale (lower_order (l := l) t (by simp [degree]; positivity)) (factor α)
  apply symbol_of_compacts
  intro C hc _
  refine ⟨_,ht,fun x hx ξ => ?_⟩
  simp only [term,Pi.mul_apply,Pi.sub_apply]
  rcases h (x,ξ) (hc hx) with hz|hz
  · have eq : mixed 0 α f (x,ξ) = 0 := partials_vanish hz _
    simp [eq]
  · have eq : mixed α 0 e (x,ξ) = mixed α 0 a (x,ξ) - mixed α 0 b (x,ξ) :=
      ((peq hz.symm _).eq_of_nhds).trans
        (psub (V.isOpen.prod isOpen_univ) ha.2.1 hb.2.1 _ ⟨hc hx,trivial⟩)
    rw [eq]
    ring

open KernelLimit
private lemma exact_sym {c : Sym n} (hc : IsSymbol U m c) (he : IsAmplitudeKernel (left c) M) :
    HasLocalLeftSymbol U m M c :=
  ⟨M,⟨le_rfl,fun _ => rfl⟩,hc,M,he,0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩

private lemma small_diff {D P Q : Kernel U} {f p r : Sym n}
    (hd : IsProperPsi 0 D) (hk : IsProperPsi m K) (hl : IsProperPsi m L)
    (hp : ProductKernel D K P) (hr : ProductKernel D L Q)
    (hf : HasLocalLeftSymbol V 0 D f) (ha : HasLocalLeftSymbol V m K a)
    (hb : HasLocalLeftSymbol V m L b) (ep : HasLocalLeftSymbol V (0+m) P p)
    (er : HasLocalLeftSymbol V (0+m) Q r)
    (h : ∀ t, ∃ e, IsSymbol V t e ∧ ∀ z : E n × E n,
      z.1 ∈ V → f =ᶠ[𝓝 z] 0 ∨ (a-b) =ᶠ[𝓝 z] e) :
    Smoothing V (p-r) := by
  intro t
  obtain ⟨N,hN⟩ := exists_nat_gt (m-t)
  obtain ⟨e,he,eh⟩ := h t
  have x := product_expansion uniqueSymbol hd hk hp hf ha ep N
  have y := product_expansion uniqueSymbol hd hl hr hf hb er N
  have d := exp_diff (local_symbol hf) (local_symbol ha) (local_symbol hb) he eh N
  convert symbol_add (lower_order (l := t) (symbol_sub x y) (by linarith)) d using 1
  abel

set_option maxHeartbeats 350000 in
private lemma flat_detector (hk : IsProperPsi m K) (hl : IsProperPsi m L)
    (ha : HasLocalLeftSymbol V m K a) (hb : HasLocalLeftSymbol V m L b)
    (h : Flat V q (a-b)) (ea : DualAction K A) (eb : DualAction L B) :
    ∃ (D : Kernel U) , ∃ F f, IsProperPsi 0 D ∧ DualAction D F ∧
      HasLocalLeftSymbol U 0 D f ∧ UnitNear U q f ∧
      ∀ u t, memLocalSobolev t (F (A u) - F (B u)) := by
  obtain ⟨G,hg,R,hR,hs⟩ := h
  have hv : V ≤ U := by obtain ⟨_,⟨hv,_⟩,_⟩ := ha; exact hv
  obtain ⟨X,D₁,H,cX,xv,_,_,hsub,hh,hx⟩ := shrink hg
  obtain ⟨f,hf,hn,hz⟩ := patch (U := U) (G := H) (q := q) ⟨widen hh.1 hv,hh.2⟩ hR
  obtain ⟨D,hd,ef⟩ := quant hf
  obtain ⟨F,eF⟩ := (mapping hd).1
  refine ⟨D,F,f,hd,eF,ef,hn,?_⟩
  obtain ⟨P,hp,hP,_⟩ := composition hd hk
  obtain ⟨Q,hr,hQ,_⟩ := composition hd hl
  obtain ⟨p,sp,ep⟩ := global_product_symbol hd hk hp
  obtain ⟨r,sr,er⟩ := global_product_symbol hd hl hr
  have lp := exact_sym sp ep
  have lr := exact_sym sr er
  have inside : Smoothing V (p-r) := by
    apply small_diff hd hk hl hp hr (restrict_local hv ef) ha hb (restrict_local hv lp)
      (restrict_local hv lr)
    intro t
    obtain ⟨e,he,eg⟩ := hs t
    refine ⟨e,he,fun z zV => ?_⟩
    by_cases ht : z ∈ H ∩ {w | R < ‖w.2‖}
    · have hn' := (hh.1.2 z ht.1).2.1
      have mem : z ∈ G := by
        have hz' := (hg.1.2 (z.1,ray z.2) (by
          exact hsub ⟨interior_subset (hx _ ht.1).1,(hx _ ht.1).2⟩)).2.2
          ‖z.2‖ (norm_pos_iff.mpr hn')
        simpa only [norm_ray _ hn',Prod.mk.eta] using hz'
      exact .inr (eg z mem ht.2)
    exact .inl (hz z (hv zV) ht)
  obtain ⟨T,ct,xt,tv⟩ := exists_compact_between cX V.isOpen xv
  have all : Smoothing U (p-r) := by
    intro t
    refine ⟨U.isOpen,sp.2.1.sub sr.2.1,?_⟩
    intro C cu cc α β
    let Y := C \ interior T
    obtain ⟨W,wu,yw,a',b',ha',hb'⟩ := on_compact (C := Y) (cc.diff isOpen_interior)
      (Set.sdiff_subset.trans cu) hk hl
    let Z : Opens (E n) := ⟨(W : Set _) \ X,W.isOpen.sdiff cX.isClosed⟩
    have zw : Z ≤ W := Set.sdiff_subset
    have outside : Smoothing Z (p-r) := by
      have zu := zw.trans wu
      apply small_diff hd hk hl hp hr (restrict_local zu ef) (restrict_local zw ha')
        (restrict_local zw hb') (restrict_local zu lp) (restrict_local zu lr)
      exact fun l => ⟨0,symbol_zero,fun z hw => .inl (hz _ (zu hw)
        (fun h => hw.2 (interior_subset (hx z h.1).1)))⟩
    have yz : Y ⊆ Z := fun x h => ⟨yw h,fun h' => h.2 (xt h')⟩
    obtain ⟨C₁,h₁,e₁⟩ := (inside t).2.2 T tv ct α β
    obtain ⟨C₂,h₂,e₂⟩ := (outside t).2.2 Y yz (cc.diff isOpen_interior) α β
    refine ⟨C₁+C₂,add_nonneg h₁ h₂,fun x hx' ξ => ?_⟩
    have hρ : 0 < rho ξ := by unfold rho; positivity
    by_cases xx : x ∈ T
    · exact (e₁ x xx ξ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₂) (by positivity))
    exact (e₂ x ⟨hx',fun h => xx (interior_subset h)⟩ ξ).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₁) (by positivity))
  have eq : IsAmplitudeKernel (left (p-r)) (P-Q) := by
    rw [show left (p-r) = left p - left r by rfl]
    exact AmplitudeReduction.kernel_sub (leftAmplitude sp) (leftAmplitude sr) ep er
  have sm : IsPsiMinusInfinity (P-Q) := by
    intro t
    have h' := leftAmplitude (all t)
    obtain ⟨k,hk'⟩ := regular h' eq
    exact ⟨⟨k,hk'.1,hk'.2.1⟩,fun x hx' => ⟨U,hx',P-Q,⟨le_rfl,fun _ => rfl⟩,_,h',eq⟩⟩
  intro u t
  change memLocalSobolev t ((F.comp A - F.comp B) u)
  exact regularize sm (proper_sub hP.2 hQ.2) (dual_sub (dual_prod hp eF ea) (dual_prod hr eF eb)) u t

private lemma cone_inter {H : Set (E n × E n)} (hg : ConicNeighborhood V q G)
    (hh : ConicNeighborhood W q H) : ConicNeighborhood (V ⊓ W : Opens (E n)) q (G ∩ H) := by
  refine ⟨⟨hg.1.1.inter hh.1.1,fun z hz => ?_⟩,hg.2,hh.2⟩
  have a := hg.1.2 z hz.1
  have b := hh.1.2 z hz.2
  exact ⟨⟨a.1,b.1⟩,a.2.1,fun t ht => ⟨a.2.2 t ht,b.2.2 t ht⟩⟩

private lemma elliptic_error (ha : IsSymbol V m a) (he : IsSymbol V (m-1) (a-b))
    (hg : ConicNeighborhood V q G) {c R : ℝ} (hc : 0 < c) (hr : 0 < R)
    (hb : ∀ z ∈ G, R ≤ ‖z.2‖ → c * rho z.2 ^ m ≤ ‖b z‖) : EllipticAt V m a q := by
  obtain ⟨X,D,H,hX,hv,_,_,hs,hh,h⟩ := shrink hg
  obtain ⟨C,hC,e⟩ := he.2.2 X hv hX 0 0
  refine ⟨ha,H,hh,c/2,max R (2*C/c),by positivity,lt_max_of_lt_left hr,?_⟩
  intro z hz hR
  have hpos : 0 < rho z.2 := by unfold rho; positivity
  have hn := (hh.1.2 z hz).2.1
  have hzG : z ∈ G := by
    have t := (hg.1.2 (z.1,ray z.2) (hs ⟨interior_subset (h z hz).1,(h z hz).2⟩)).2.2
      ‖z.2‖ (norm_pos_iff.mpr hn)
    simpa only [norm_ray _ hn,Prod.mk.eta] using t
  have hC' : C / rho z.2 ≤ c/2 := by
    have hle := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hR)
    have hρ : ‖z.2‖ ≤ rho z.2 := Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_iff₀ hpos]
    nlinarith
  have hd : ‖a z - b z‖ ≤ (c/2) * rho z.2 ^ m := by
    have bd := e z.1 (interior_subset (h z hz).1) z.2
    simp only [mixed,show coords (0 : MI n) = [] by simp [coords],List.map_nil,
      List.nil_append,partials,List.foldr_nil,Pi.sub_apply,Pi.zero_apply,Finset.sum_const_zero,
      Nat.cast_zero,sub_zero,Real.rpow_sub hpos,Real.rpow_one] at bd
    exact bd.trans (by rw [← mul_div_assoc,mul_comm C,mul_div_assoc,mul_comm]; gcongr)
  have hh' := norm_sub_norm_le (b z) (a z)
  rw [norm_sub_rev] at hh'
  linarith [hb z hzG ((le_max_left _ _).trans hR)]

private lemma elliptic_prod (hk : IsProperPsi m K) (hl : IsProperPsi l L)
    (hp : ProductKernel K L M) (ek : KernelEllipticAt m K q) (el : KernelEllipticAt l L q) :
    KernelEllipticAt (m+l) M q := by
  obtain ⟨V,a,ha,_,G,hg,c,R,hc,hR,ea⟩ := ek
  obtain ⟨W,b,hb,_,H,hh,d,T,hd,hT,eb⟩ := el
  obtain ⟨p,hp',hs⟩ := product_local uniqueSymbol hk hl hp
    (restrict_local (W := V ⊓ W) inf_le_left ha) (restrict_local inf_le_right hb)
  refine ⟨_,p,hp',elliptic_error (local_symbol hp') hs.2.1.2 (cone_inter hg hh)
    (mul_pos hc hd) (show 0 < max R T by positivity) ?_⟩
  intro z hz h
  have hr : 0 < rho z.2 := by unfold rho; positivity
  rw [Pi.mul_apply,norm_mul,Real.rpow_add hr,mul_mul_mul_comm c]
  exact mul_le_mul (ea z hz.1 ((le_max_left _ _).trans h))
    (eb z hz.2 ((le_max_right _ _).trans h)) (by positivity) (norm_nonneg _)

private lemma unit_ell (ha : HasLocalLeftSymbol V 0 K a) (hu : UnitNear V q a) :
    KernelEllipticAt 0 K q := by
  obtain ⟨G,hg,R,hR,he⟩ := hu
  exact ⟨V,a,ha,local_symbol ha,G,hg,1,R,one_pos,hR,fun z hz h => by simp [he z hz h]⟩

set_option maxHeartbeats 450000 in
private lemma reduce_order (hk : IsProperPsi m K) (ek : KernelEllipticAt m K q) :
    ∃ D : Kernel U, IsProperPsi (-m) D ∧
      ∃ P, ProductKernel D K P ∧ IsProperPsi 0 P ∧ KernelEllipticAt 0 P q := by
  obtain ⟨V,a,ha,sa,G,hg,c,R,hc,hR,ea⟩ := ek
  have vu : V ≤ U := by obtain ⟨_,⟨hv,_⟩,_⟩ := ha; exact hv
  obtain ⟨X,Y,H,hX,hv,_,_,hs,hh,h⟩ := shrink hg
  obtain ⟨f,hf,⟨J,hj,T,hT,ef⟩,hz⟩ :=
    patch (U := U) (G := H) (q := q) ⟨widen hh.1 vu,hh.2⟩ hR
  have mem (z : E n × E n) (he : z ∈ H) : z ∈ G := by
    have hn := (hh.1.2 z he).2.1
    have t := (hg.1.2 (z.1,ray z.2) (hs ⟨interior_subset (h z he).1,(h z he).2⟩)).2.2
      ‖z.2‖ (norm_pos_iff.mpr hn)
    simpa only [norm_ray _ hn,Prod.mk.eta] using t
  have ne (z : E n × E n) (he : z ∈ H) (hr : R ≤ ‖z.2‖) : a z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by unfold rho; positivity) (ea z (mem z he) hr))
  have hd : IsSymbol U (-m) (f*a⁻¹) := by
    apply localize hf (hh.1.1.inter (isOpen_lt continuous_const continuous_snd.norm)) hz
    · exact (sa.2.1.mono (fun z e => ⟨(hh.1.2 z e.1).1,trivial⟩)).inv
        (fun z e => ne z e.1 (le_of_lt e.2))
    intro C _ _ α β
    obtain ⟨B,hB,bd⟩ := (C01_02.symbol_rules sa).2.2 X hv hX c hc α β
    exact ⟨B,hB,fun x _ ξ e => bd x (interior_subset (h _ e.1).1) ξ
      (ea (x,ξ) (mem (x,ξ) e.1) (le_of_lt e.2))⟩
  obtain ⟨D,hD,hf'⟩ := quant hd
  obtain ⟨P,hp,hP,_⟩ := composition hD hk
  obtain ⟨p,ep,sp⟩ := product_local uniqueSymbol hD hk hp (restrict_local vu hf') ha
  have he := sp.2.1.2
  rw [neg_add_cancel] at hP ep he
  have hn : ConicNeighborhood V q (H ∩ J) := by
    have t := cone_inter hh hj
    rwa [inf_eq_left.mpr vu] at t
  refine ⟨D,hD,P,hp,hP,V,p,ep,elliptic_error (local_symbol ep) he hn one_pos
    (show 0 < max R T by positivity) ?_⟩
  intro z hZ hr
  simp [ef z hZ.2 ((le_max_right _ _).trans hr),ne z hZ.1 ((le_max_left _ _).trans hr)]

private lemma local_add_hs {u v : DistributionSpace U}
    (hu : memLocalSobolev s u) (hv : memLocalSobolev s v) : memLocalSobolev s (u+v) := by
  intro θ
  have eval (w : DistributionSpace U) := CompactTransform.localized w θ
  have eq : sobolevWeight s (localizedFourier (u+v) θ) =
      sobolevWeight s (localizedFourier u θ) + sobolevWeight s (localizedFourier v θ) := by
    funext ξ
    have rep (w : DistributionSpace U) := (eval w).choose_spec.2.choose_spec.2.2.1 ξ
    obtain ⟨a,ea,ha⟩ := rep (u+v)
    obtain ⟨b,eb,hb⟩ := rep u
    obtain ⟨c,ec,hc⟩ := rep v
    have e : b = a := Subtype.ext (funext fun x => (eb x).trans (ea x).symm)
    have f : c = a := Subtype.ext (funext fun x => (ec x).trans (ea x).symm)
    subst b c
    simp only [Pi.add_apply,sobolevWeight,ha,hb,hc,add_apply,smul_add]
  rw [eq]
  exact (hu θ).add (hv θ)

private lemma lower_hs {u : DistributionSpace U} (hu : memLocalSobolev s u) (h : l ≤ s) :
    memLocalSobolev l u := by
  intro θ
  obtain ⟨_,_,_,_,_,_,hc,_⟩ := CompactTransform.localized u θ
  have hg : Continuous (fun ξ : E n => rho ξ ^ l) :=
    Continuous.rpow_const (by unfold rho; fun_prop) (fun ξ => Or.inl (by unfold rho; positivity))
  apply (hu θ).mono (hg.smul hc.continuous).aestronglyMeasurable
  filter_upwards with ξ
  change ‖sobolevWeight l (localizedFourier u θ) ξ‖ ≤ _
  rw [norm_weight,norm_weight]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
    (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖ξ‖])) h) (norm_nonneg _)

private def Good (s : Option ℝ) (u : DistributionSpace U) :=
  ∀ t : ℝ, (s = none ∨ s = some t) → memLocalSobolev t u

private def WF (s : Option ℝ) (u : DistributionSpace U) :=
  match s with
  | none => smoothWavefrontSet u
  | some t => sobolevWavefrontSet t u

private def shift (s : Option ℝ) (m : ℝ) := s.map (· - m)

private lemma good_map {s : Option ℝ} {u : DistributionSpace U} (hk : IsProperPsi m K)
    (ha : DualAction K A) (h : Good s u) : Good (shift s m) (A u) := by
  intro t ht
  have hu : memLocalSobolev (t+m) u := by
    apply h
    cases s with
    | none => exact .inl rfl
    | some r =>
      simp [shift] at ht
      exact .inr (by rw [← ht,sub_add_cancel])
  simpa using ((mapping hk).2 A ha).1 (t+m) u hu

private lemma point {s : Option ℝ} {u : DistributionSpace U} (h : q ∈ WF s u) :
    q.1 ∈ U ∧ q.2 ≠ 0 := by
  cases s <;> exact ⟨h.1,h.2.1⟩

private lemma whole_cone (hx : q.1 ∈ U) (hn : q.2 ≠ 0) :
    ConicNeighborhood U q ((U : Set _) ×ˢ rays Set.univ) :=
  ⟨product_cone U.isOpen (Set.Subset.refl _) (rays_open isOpen_univ),hx,hn,trivial⟩

private lemma good_cut {s : Option ℝ} {u : DistributionSpace U}
    (hx : q.1 ∈ U) (hn : q.2 ≠ 0) (h : q ∉ WF s u) :
    ∃ K : Kernel U, ∃ A V a, IsProperPsi 0 K ∧ DualAction K A ∧
      HasLocalLeftSymbol V 0 K a ∧ UnitNear V q a ∧ Good s (A u) := by
  have data : ∃ c : TestSpace U, (∀ᶠ x in 𝓝 q.1, c x = 1) ∧
      ∃ D, JointAnalysis.AN11.IsOpenCone D ∧ q.2 ∈ D ∧
        ∀ t : ℝ, (s = none ∨ s = some t) → ∃ r : ℝ, t ≤ r ∧
          weightedSquareFiniteOn r (localizedFourier u c) D := by
    cases s with
    | some t =>
      obtain ⟨c,hc,D,hd,hq,hm⟩ := (C04_01.notMem_sobolevWavefrontSet_iff t u q hx hn).mp h
      refine ⟨c,hc,D,hd,hq,fun r hr => ⟨t,?_,hm⟩⟩
      simp at hr
      exact hr.ge
    | none =>
      obtain ⟨c,hc,D,hd,hq,hm⟩ := (C04_01.notMem_smoothWavefrontSet_iff u q hx hn).mp h
      obtain ⟨_,_,_,_,_,_,hh,_⟩ := CompactTransform.localized u c
      refine ⟨c,hc,D,hd,hq,fun r _ => ?_⟩
      obtain ⟨k,hk⟩ := exists_nat_gt r
      exact ⟨k,hk.le,rapid_square hd.1.measurableSet hh.continuous hm k⟩
  obtain ⟨c,hc,D,hd,hξ,hf⟩ := data
  obtain ⟨b,γ,K,hγ,hs,hk,det⟩ := construct q _ (whole_cone hx hn) c hc D hd hξ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hp,_,_,V,a,G,ha,hg,he⟩ := det
  obtain ⟨A,ea⟩ := (mapping hp).1
  refine ⟨K,A,V,a,hp,ea,ha,⟨G,hg,he⟩,fun t ht => ?_⟩
  obtain ⟨r,le,hf'⟩ := hf t ht
  obtain ⟨_,_,_,_,_,_,hh,_⟩ := CompactTransform.localized u c
  exact lower_hs (local_output b c hγ hk ea u r (multiplier_mem hγ hd.1 hs hh.continuous hf')) le

private lemma compact_left {γ : E n → ℂ} {b c : TestSpace U} (h : Multiplier γ)
    (hk : IsAmplitudeKernel (amp b c γ) K) (hp : ProductKernel K L M)
    (hm : ProperlySupported M) : IsCompact (kernelSupport M) := by
  obtain ⟨θ,hθ⟩ := ProperAction.compact_cutoff b.hasCompactSupport b.tsupport_subset
  obtain ⟨_,T,_,e⟩ := hp
  have hw : weight M (fun z => 1 - θ z.1) (contDiff_const.sub (θ.contDiff.comp contDiff_fst)) = 0 := by
    apply kernel_ext
    intro u v
    have eq : kernelAction (weight M (fun z => 1 - θ z.1)
        (contDiff_const.sub (θ.contDiff.comp contDiff_fst))) u v =
        kernelAction M u (v - times θ v) := by
      change M _ = M _
      congr 1
      ext z
      change v z.1 * u z.2 * (1 - θ z.1) = (v z.1 - v z.1 * θ z.1) * u z.2
      ring
    have hz : ⇑(times b (v - times θ v)) = fun _ => 0 := by
      funext x
      change (v x - v x * θ x) * b x = 0
      by_cases hx : x ∈ tsupport b
      · simp [(hθ x hx).self_of_nhds]
      simp [image_eq_zero_of_notMem_tsupport hx]
    rw [eq,e,kernel_formula b c h hk]
    change testPairing _ _ = 0
    simp [testPairing,trans_apply b _ h,hz,inverseFourier]
  have sub : kernelSupport M ⊆ Prod.fst ⁻¹' tsupport θ := by
    intro z hz
    by_contra hn
    apply support_weight hw hz
    filter_upwards [((isClosed_tsupport θ).isOpen_compl.preimage continuous_fst).mem_nhds hn]
      with w he
    simp [image_eq_zero_of_notMem_tsupport (show w.1 ∉ tsupport θ from he)]
  have ht := (hm _ θ.tsupport_subset θ.hasCompactSupport).1
  rwa [Set.inter_eq_self_of_subset_left sub] at ht

private lemma criterion (ds : Detection.Expected.sobolev) (dc : Detection.Expected.smooth)
    {s : Option ℝ} {u : DistributionSpace U} (hx : q.1 ∈ U) (hn : q.2 ≠ 0)
    (hk : IsProperPsi 0 K) (ha : DualAction K A) (he : KernelEllipticAt 0 K q)
    (hg : Good s (A u)) : q ∉ WF s u := by
  obtain ⟨c,hc⟩ := ProperAction.compact_cutoff isCompact_singleton (Set.singleton_subset_iff.mpr hx)
  obtain ⟨b,γ,D,hγ,_,hd,det⟩ := construct q _ (whole_cone hx hn) c (hc _ rfl)
    _ (rays_open isOpen_univ) ⟨hn,trivial⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hD,eD,_⟩ := det
  obtain ⟨F,hF⟩ := (mapping hD).1
  obtain ⟨P,hp,hP,_⟩ := composition hD hk
  have hE := elliptic_prod hD hk hp eD he
  rw [add_zero] at hE hP
  have hC := compact_left hγ hd hp hP.2
  have hA := dual_prod hp hF ha
  have good (t : ℝ) (ht : s = none ∨ s = some t) : memLocalSobolev t (F (A u)) := by
    simpa using ((mapping hD).2 F hF).1 t (A u) (hg t ht)
  cases s with
  | none =>
    exact (dc u q hx hn).mpr ⟨P,hP,hC,hE,F.comp A,hA,
      SobolevEmbedding.localSmooth _ (fun k => good k (.inl rfl))⟩
  | some t =>
    obtain ⟨θ,hθ⟩ := ProperAction.compact_cutoff b.hasCompactSupport b.tsupport_subset
    obtain ⟨_,_,T,hT,hFT,_⟩ := CompactTransform.localized (F (A u)) θ
    exact (ds t u q hx hn).mpr ⟨P,hP,hC,hE,F.comp A,hA,T,⟨_,good t (.inr rfl) θ,hFT⟩,
      θ,fun x h => hθ x (support_output b c hγ hd hF (A u) h),hT⟩

private lemma narrow {H : Set (E n × E n)} (hh : ConicNeighborhood V q H)
    (hw : q.1 ∈ W) :
    ConicNeighborhood (V ⊓ W : Opens (E n)) q (H ∩ ((W : Set _) ×ˢ Set.univ)) := by
  refine ⟨⟨hh.1.1.inter (W.isOpen.prod isOpen_univ),fun z hz => ?_⟩,hh.2,hw,trivial⟩
  have t := hh.1.2 z hz.1
  exact ⟨⟨t.1,hz.2.1⟩,t.2.1,fun r hr => ⟨t.2.2 r hr,hz.2⟩⟩

private lemma forward (ds : Detection.Expected.sobolev) (dc : Detection.Expected.smooth)
    (hk : IsProperPsi m K) (ha : DualAction K A) (s : Option ℝ) (u : DistributionSpace U) :
    WF (shift s m) (A u) ⊆ WF s u := by
  intro q hq
  obtain ⟨hx,hn⟩ := point hq
  by_contra h
  obtain ⟨L,B,V,b,hl,hb,eb,⟨G,hg,R,hR,eg⟩,hgood⟩ := good_cut hx hn h
  obtain ⟨W,_,hw,a,_,ea,_⟩ := on_compact isCompact_singleton (Set.singleton_subset_iff.mpr hx) hk hk
  obtain ⟨P,hp,hP,_⟩ := composition hk hl
  rw [add_zero] at hP
  have hg' := narrow hg (hw rfl)
  have ea' := restrict_local (W := V ⊓ W) inf_le_right ea
  obtain ⟨p,ep,hflat⟩ := flat_identity hk hl hp ea' (restrict_local inf_le_left eb)
    hg' hR (fun z hz => eg z hz.1)
  obtain ⟨D,F,f,hd,hf,ef,hu,hs⟩ := flat_detector hk hP ea' ep hflat ha (dual_prod hp ha hb)
  apply criterion ds dc hx hn hd hf (unit_ell ef hu) _ hq
  intro t ht
  have g := good_map hk ha hgood t ht
  have j := ((mapping hd).2 F hf).1 t _ g
  rw [sub_zero] at j
  have e := local_add_hs (hs u t) j
  simpa only [ContinuousLinearMap.comp_apply,sub_add_cancel] using e

private lemma micro (ds : Detection.Expected.sobolev) (dc : Detection.Expected.smooth)
    (hk : IsProperPsi m K) (ha : DualAction K A) (s : Option ℝ) (u : DistributionSpace U) :
    WF s (A u) ⊆ kernelMicrosupport K := by
  intro q hq
  obtain ⟨hx,hn⟩ := point hq
  refine ⟨hx,hn,?_⟩
  rintro ⟨V,l,b,G,eb,hg,hr⟩
  obtain ⟨W,wu,hw,a,_,ea,_⟩ := on_compact isCompact_singleton (Set.singleton_subset_iff.mpr hx) hk hk
  let Z := V ⊓ W
  have ea' := restrict_local (W := Z) inf_le_right ea
  have hsm := local_unique uniqueSymbol ea' (restrict_local inf_le_left eb)
  have hflat : Flat Z q (a-0) := by
    obtain ⟨H,hh,R,hR,eh⟩ := flat_rapid hr hg
    refine ⟨_,narrow hh (hw rfl),R,hR,fun t => ?_⟩
    obtain ⟨e,he,h⟩ := eh t
    refine ⟨(a-b)+e,symbol_add (hsm t) (symbol_mono inf_le_left he),fun z hz h' => ?_⟩
    filter_upwards [h z hz.1 h'] with w hw'
    simp [← hw']
  have zero : DualAction (0 : Kernel U) 0 := by
    refine ⟨0,fun v w => ?_,fun v w => by simp⟩
    simp [kernelAction,testPairing]
  obtain ⟨D,F,f,hd,hf,ef,hu,hs⟩ := flat_detector hk ⟨psi_zero,proper_zero⟩ ea'
    (local_zero (show Z ≤ U from inf_le_right.trans wu)) hflat ha zero
  apply criterion ds dc hx hn hd hf (unit_ell ef hu) _ hq
  intro t _
  simpa using hs u t

private lemma reverse (ds : Detection.Expected.sobolev) (dc : Detection.Expected.smooth)
    (hk : IsProperPsi m K) (ha : DualAction K A) (s : Option ℝ) (u : DistributionSpace U)
    (he : KernelEllipticAt m K q) (h : q ∈ WF s u) : q ∈ WF (shift s m) (A u) := by
  obtain ⟨hx,hn⟩ := point h
  by_contra hq
  obtain ⟨L,B,V,b,hl,hb,eb,hu,hg⟩ := good_cut hx hn hq
  obtain ⟨P,hp,hP,_⟩ := composition hl hk
  have eP := elliptic_prod hl hk hp (unit_ell eb hu) he
  rw [zero_add] at hP eP
  obtain ⟨D,hd,Q,hQ,hq',eq⟩ := reduce_order hP eP
  obtain ⟨F,hf⟩ := (mapping hd).1
  have eg := good_map hd hf hg
  have es : shift (shift s m) (-m) = s := by cases s <;> simp [shift]
  rw [es] at eg
  exact criterion ds dc hx hn hq' (dual_prod hQ hf (dual_prod hp hb ha)) eq eg h

/-- Conditional on the two scalar detection equivalences. -/
theorem wavefront_conditional :
    Detection.Expected.sobolev → Detection.Expected.smooth → Expected.wavefront := by
  intro ds dc n U m K hk
  refine ⟨(mapping hk).1,fun A ha s u => ?_⟩
  have f := forward ds dc hk ha (some s) u
  have g := forward ds dc hk ha none u
  exact ⟨Set.subset_inter f (micro ds dc hk ha (some (s-m)) u),
    Set.subset_inter g (micro ds dc hk ha none u),fun q he =>
      ⟨⟨fun h => f h,reverse ds dc hk ha (some s) u he⟩,
       ⟨fun h => g h,reverse ds dc hk ha none u he⟩⟩⟩

end JointExpansions.AN19.OperatorAction

theorem _root_.«JointExpansions».«AN19».«OperatorAction».«wavefront» : _root_.«JointExpansions».«AN19».«OperatorAction».«Expected».«wavefront» :=
  @_root_.«JointExpansions».«AN19».«OperatorAction».«wavefront_conditional» (@_root_.«JointExpansions».«AN19».«Detection».«sobolev») (@_root_.«JointExpansions».«AN19».«Detection».«smooth»)
