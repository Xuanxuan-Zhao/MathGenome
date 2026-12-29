import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CommutatorSquare
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CommutatorSymbols
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactComposition
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SquareHamiltonExpansion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SquareUniformCancellation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SquareProductSupport

noncomputable section
open TopologicalSpace Filter Topology Set
open scoped ContDiff
namespace JointExpansions.AN19.CommutatorSquare
open CommutatorSymbols RealPrincipal.Geometry ProperCalculus Adjoint
variable {n : ℕ} {U : Opens (E n)}
  {q c : Phase n → ℝ} {W : Set (Phase n)} {V I : Set (Box n)}
  {F : Phase n → Box n} {u v : ℝ} {y : Trans n} {s L : ℝ} {N : ℕ}
  {k : Cuts n} {a b d e : ℝ → Phase n → ℝ}

theorem complex_bounds {m g : ℝ} (h : Family m g a) :
    Bounds m g (fun ε z => a ε z) := by
  refine ⟨fun ε hε => ⟨isOpen_univ, (Complex.ofRealCLM.contDiff.comp
    (h.1 ε hε)).contDiffOn, ?_⟩, h.2.1, h.2.2.1⟩
  intro α β
  obtain ⟨C,hC,hb⟩ := h.2.1 α β
  exact ⟨C,hC,fun x _ ξ => hb ε hε (x,ξ)⟩

theorem incoming_transition (hk : Good k V I u v y) :
    tsupport (deriv k.inc) ⊆ Icc k.left k.stop := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl,hr,_⟩ := hk
  apply closure_minimal _ isClosed_Icc
  intro t ht
  constructor
  · by_contra! h
    have he : k.inc =ᶠ[𝓝 t] fun _ => 0 :=
      (gt_mem_nhds h).mono fun z hz => hl z (le_of_lt hz)
    exact ht (he.deriv_eq.trans (deriv_const _ _))
  · by_contra! h
    have he : k.inc =ᶠ[𝓝 t] fun _ => 1 :=
      (lt_mem_nhds h).mono fun z hz => hr z (le_of_lt hz)
    exact ht (he.deriv_eq.trans (deriv_const _ _))

theorem incoming_support (hk : Good k V I u v y) :
    tsupport (deriv k.inc) ×ˢ tsupport k.side ⊆ I := by
  have sub := incoming_transition hk
  obtain ⟨_,_,_,_,_,_,_,_,_,hin,_⟩ := hk
  exact fun _ hx => hin ⟨sub hx.1,hx.2⟩

theorem incoming_in_box (huv : u ≤ v) (hk : Good k V I u v y) :
    tsupport (deriv k.inc) ⊆ Icc k.left k.right := by
  have sub := incoming_transition hk
  obtain ⟨_,hst,hsu,hvr,_⟩ := hk
  exact sub.trans (Icc_subset_Icc_right (hst.trans ((lt_of_le_of_lt huv hsu).trans hvr)).le)

theorem base_cutoff (h : HamiltonFlowBox U q W V F) (hk : Good k V I u v y) :
    ∃ ψ : TestSpace U, ∀ z ∈ W, F z ∈ Icc k.left k.right ×ˢ tsupport k.side →
      ∀ᶠ x in 𝓝 z.1, ψ x = 1 := by
  obtain ⟨_,_,_,_,_,_,_,hc,hs,_⟩ := hk
  obtain ⟨⟨_,hu,_⟩,_,_,_,_,_,_,G,hg,hv,hf⟩ := h
  let K := Icc k.left k.right ×ˢ tsupport k.side
  have hc' : IsCompact (G '' K) :=
    (isCompact_Icc.prod (show IsCompact (tsupport k.side) from hc)).image_of_continuousOn
      (hg.continuousOn.mono hs)
  have sub : Prod.fst '' (G '' K) ⊆ U := by
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact (hu (hv w (hs hw)).1).1
  obtain ⟨ψ,hψ⟩ := ProperAction.compact_cutoff (hc'.image continuous_fst) sub
  exact ⟨ψ,fun z hz hw => hψ z.1 ⟨cosphereProjection z,⟨_,hw,hf z hz⟩,rfl⟩⟩

theorem vanishing (h : Symbols q c W V I F u v y s N k L a b d e)
    {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) 1) {z : Phase n}
    (hz : z ∉ (Data.mk W F q c k s L N).active) :
    a ε z = 0 ∧ b ε z = 0 ∧ d ε z = 0 ∧ e ε z = 0 := by
  let p := Data.mk W F q c k s L N
  have hf := h.2.2.2.2.2.2.1 ε hε z
  by_cases hw : z ∈ W
  · obtain ⟨_,ha,hb,hd,he,_⟩ := hf.2.1 hw
    have hz' : p.w ε z * k.inc (F z).1 = 0 :=
      by_contra fun hn => hz (p.support h.1 hn)
    rw [p.w_eq ε hw] at hz'
    rw [ha,hb,hd,he]
    change k.high (radial z) * radial z ^ s * regularizer N ε (radial z) * Real.exp (-L*(F z).1/2) * k.side (F z).2 * k.dec (F z).1 * k.inc (F z).1 = 0 at hz'
    rcases mul_eq_zero.mp hz' with hh|hh <;> rw [hh] <;> simp
  · exact hf.1 hw

theorem inactive_jets (hf : HamiltonFlowBox U q W V F)
    (h : Symbols q c W V I F u v y s N k L a b d e)
    {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) 1) {z : Phase n}
    (hz : z ∉ (Data.mk W F q c k s L N).active) (α β : MI n) :
    mixed α β (fun w => a ε w) z = 0 ∧ mixed α β (fun w => b ε w) z = 0 ∧
    mixed α β (fun w => d ε w) z = 0 ∧ mixed α β (fun w => e ε w) z = 0 := by
  have hv := ((Data.mk W F q c k s L N).inactive hf h.1 hz).mono
    fun _ hw => vanishing h hε hw
  refine ⟨Scaled.mixed_zero ?_ α β, Scaled.mixed_zero ?_ α β,
    Scaled.mixed_zero ?_ α β, Scaled.mixed_zero ?_ α β⟩
  · exact hv.mono fun _ hw => by simp [hw.1]
  · exact hv.mono fun _ hw => by simp [hw.2.1]
  · exact hv.mono fun _ hw => by simp [hw.2.2.1]
  · exact hv.mono fun _ hw => by simp [hw.2.2.2]

theorem leading_squares (hf : HamiltonFlowBox U q W V F)
    (h : Symbols q c W V I F u v y s N k L a b d e)
    {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) 1) (z : Phase n) :
    a ε z = d ε z * b ε z ∧
    (2 ≤ radial z → -hamiltonAction q (a ε) z + c z * a ε z = b ε z ^ 2 + e ε z) := by
  have he := h.2.2.2.2.2.2.1 ε hε z
  refine ⟨he.2.2, fun hr => ?_⟩
  by_cases hw : z ∈ W
  · exact (he.2.1 hw).2.2.2.2.2 hr
  have hz : z ∉ (Data.mk W F q c k s L N).active := fun hz => hw hz.1
  have hzero : a ε =ᶠ[𝓝 z] fun _ => 0 :=
    ((Data.mk W F q c k s L N).inactive hf h.1 hz).mono
      fun _ hx => (vanishing h hε hx).1
  obtain ⟨ha,hb,_,hee⟩ := he.1 hw
  simp [hamiltonAction,hzero.fderiv_eq (𝕜 := ℝ),ha,hb,hee]


theorem chart_symbol {m : ℝ} {p : Sym n} (hp : UniformSymbol univ m p) :
    IsSymbol U m p := by
  refine ⟨U.isOpen,hp.2.1.mono (prod_mono (subset_univ _) (Subset.refl _)),?_⟩
  intro K _ _ α β
  obtain ⟨C,hC,hb⟩ := hp.2.2 α β
  exact ⟨C,hC,fun x _ => hb x (mem_univ x)⟩

/-- The same properly supported quantization attains both orders. -/
theorem quantize_two_orders {m g : ℝ} {p : ℝ → Sym n} (hp : Bounds m g p)
    {χ : Phase n → ℂ} (hχ : ProperAction.DiagonalCutoff U χ)
    {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) 1) :
    ∃ K : Kernel U, IsAmplitudeKernel (ProperAction.cut χ (p ε)) K ∧
      IsProperPsi m K ∧ HasLeftSymbol m K (p ε) ∧
      (0 < ε → IsProperPsi (m-g) K ∧ HasLeftSymbol (m-g) K (p ε)) := by
  obtain ⟨K,ha,hk,hl⟩ := ProperAction.quantize (chart_symbol (hp.1 ε hε)) χ hχ
  refine ⟨K,ha,hk,hl,fun h => ?_⟩
  obtain ⟨J,hj,hp',hl'⟩ := ProperAction.quantize
    (chart_symbol (hp.2.2 ε ⟨h,hε.2⟩)) χ hχ
  rw [KernelLimit.unique ha hj]
  exact ⟨hp',hl'⟩


theorem box_exterior (hf : HamiltonFlowBox U q W V F)
    {D : Set (Box n)} (hc : IsCompact D) (hs : D ⊆ V) :
    OpenCone U (puncturedChart U \ (W ∩ F ⁻¹' D)) := by
  obtain ⟨⟨_,_,hcone⟩,_,_,_,_,hhom,_,G,hg,hgv,hgf⟩ := hf
  have hcomp := hc.image_of_continuousOn (hg.continuousOn.mono hs)
  let D₁ := puncturedChart U \ (W ∩ F ⁻¹' D)
  have ho : IsOpen D₁ := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hn : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.mpr hz.1.2
    have hproj : ContinuousAt cosphereProjection z :=
      continuousAt_fst.prodMk ((continuous_snd.norm.continuousAt.inv₀ hn).smul continuousAt_snd)
    have hout : cosphereProjection z ∉ G '' D := by
      rintro ⟨w,hw,he⟩
      have hm := (hgv _ (hs hw)).1
      have heq : ((G w).1, ‖z.2‖ • (G w).2) = z := by
        rw [he]
        simp [cosphereProjection, smul_inv_smul₀ hn]
      have hpz := lt_of_le_of_ne (norm_nonneg z.2) (Ne.symm hn)
      have hz' := hcone _ hm _ hpz
      have hF := hhom _ hm _ hpz
      rw [heq] at hz' hF
      exact hz.2 ⟨hz',show F z ∈ D by rw [hF,(hgv _ (hs hw)).2.2]; exact hw⟩
    have hchart : IsOpen (puncturedChart (U : Set (E n))) := U.isOpen.prod isOpen_ne
    filter_upwards [hchart.mem_nhds hz.1,
      hproj.eventually (hcomp.isClosed.isOpen_compl.mem_nhds hout)] with w hw hnot
    exact ⟨hw, fun h => hnot ⟨_,h.2,hgf _ h.1⟩⟩
  have hop : OpenCone U D₁ := by
    refine ⟨ho,fun z hz => ⟨hz.1.1,hz.1.2,fun t ht => ?_⟩⟩
    refine ⟨⟨hz.1.1,smul_ne_zero ht.ne' hz.1.2⟩,fun h => hz.2 ?_⟩
    have hW := hcone _ h.1 _ (inv_pos.mpr ht)
    have hF := hhom _ h.1 _ (inv_pos.mpr ht)
    simp only [inv_smul_smul₀ ht.ne', Prod.mk.eta] at hW hF
    exact ⟨hW,show F z ∈ D by rw [hF];exact h.2⟩
  exact hop


/-- Outside the lift of a compact box set, a vanishing left symbol gives
rapid decay to every order on a common open cone. -/
theorem microsupport_of_vanishing (hf : HamiltonFlowBox U q W V F)
    {C : Set (Box n)} (hc : IsCompact C) (hs : C ⊆ V)
    {m : ℝ} {K : Kernel U} {p : Sym n} (hp : HasLeftSymbol m K p)
    (hv : ∀ z ∉ W ∩ F ⁻¹' C, p z = 0) :
    kernelMicrosupport K ⊆ W ∩ F ⁻¹' C := by
  let D := puncturedChart U \ (W ∩ F ⁻¹' C)
  have hop := box_exterior hf hc hs
  have ho := hop.1
  intro z hz
  by_contra hn
  apply hz.2.2
  refine ⟨U,m,p,D,⟨K,⟨le_rfl,fun _ => rfl⟩,hp⟩,⟨⟨hz.1,hz.2.1⟩,hn⟩,
    ⟨m,hp.1⟩,hop,?_⟩
  intro l _ X Y _ _ _ hxy α β
  refine ⟨0,le_rfl,fun x hx dir hdir t ht => ?_⟩
  have hm := (hop.2 (x,dir) (hxy ⟨hx,hdir⟩)).2.2 t ht
  have he : p =ᶠ[𝓝 (x,t • dir)] fun _ => 0 :=
    Filter.Eventually.mono (show ∀ᶠ w in 𝓝 (x,t • dir), w ∈ D from ho.mem_nhds hm) fun w hw => hv w hw.2
  simp [Scaled.mixed_zero he α β]

theorem incoming_vanish (h : Symbols q c W V I F u v y s N k L a b d e)
    {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) 1) (z : Phase n)
    (hz : z ∉ W ∩ F ⁻¹' (tsupport (deriv k.inc) ×ˢ tsupport k.side)) :
    e ε z = 0 := by
  have he := h.2.2.2.2.2.2.1 ε hε z
  by_cases hw : z ∈ W
  · rw [(he.2.1 hw).2.2.2.2.1]
    by_cases hd : deriv k.inc (F z).1 = 0
    · rw [hd,mul_zero]
    have hs : k.side (F z).2 = 0 :=
      by_contra fun hn => hz ⟨hw,subset_tsupport _ hd,subset_tsupport _ hn⟩
    simp [hs]
  · exact (he.1 hw).2.2.2

theorem incoming_compact (huv : u ≤ v) (hk : Good k V I u v y) :
    IsCompact (tsupport (deriv k.inc) ×ˢ tsupport k.side) ∧
    tsupport (deriv k.inc) ×ˢ tsupport k.side ⊆ V := by
  have sub := incoming_in_box huv hk
  obtain ⟨_,_,_,_,_,_,_,hc,hv,_⟩ := hk
  exact ⟨(isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) sub).prod hc,
    (prod_mono sub (Subset.refl _)).trans hv⟩

theorem incoming_microsupport (huv : u ≤ v) (hf : HamiltonFlowBox U q W V F)
    (h : Symbols q c W V I F u v y s N k L a b d e)
    {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) 1)
    {K : Kernel U} (hp : HasLeftSymbol (2*s) K (fun z => e ε z)) :
    kernelMicrosupport K ⊆ W ∩ F ⁻¹' (tsupport (deriv k.inc) ×ˢ tsupport k.side) := by
  obtain ⟨hc,hs⟩ := incoming_compact huv h.1
  apply microsupport_of_vanishing hf hc hs hp
  intro z hz
  simp [incoming_vanish h hε z hz]


open scoped ComplexConjugate

def symmetrize (K H : Kernel U) : Kernel U := (2 : ℂ)⁻¹ • (K + H)

theorem symmetric_average {μ : E n → ℝ} (hμ : Density U μ)
    {K H : Kernel U} (hs : StarKernel μ K H) :
    StarKernel μ (symmetrize K H) (symmetrize K H) := by
  intro φ
  obtain ⟨ψ,hψ,eψ⟩ := hs φ
  obtain ⟨θ,hθ,eθ⟩ := hs ψ
  have he : θ = φ := by
    apply TestFunction.ext
    intro z
    by_cases hz : z ∈ kernelDomain U
    · have hx := Complex.ofReal_ne_zero.mpr (hμ.2 z.1 hz.1).ne'
      have hy := Complex.ofReal_ne_zero.mpr (hμ.2 z.2 hz.2).ne'
      rw [hθ z hz,hψ z.swap ⟨hz.2,hz.1⟩]
      simp only [Prod.fst_swap,Prod.snd_swap,Prod.swap_swap,map_mul,map_div₀,
        Complex.conj_ofReal,starRingEnd_self_apply]
      field_simp
    · rw [image_eq_zero_of_notMem_tsupport (f := θ) (x := z) (fun h => hz (θ.tsupport_subset h)),
        image_eq_zero_of_notMem_tsupport (f := φ) (x := z) (fun h => hz (φ.tsupport_subset h))]
  rw [he] at eθ
  refine ⟨ψ,hψ,?_⟩
  simp [symmetrize,eψ,eθ,add_comm,map_ofNat]

theorem average_support (K H : Kernel U) :
    kernelSupport (symmetrize K H) ⊆ kernelSupport K ∪ kernelSupport H := by
    intro z hz
    by_contra h
    obtain ⟨a,⟨ha,ua,ea⟩,za⟩ := mem_sUnion.mp (show z ∈ ⋃₀ {W : Set (Phase n) |
      IsOpen W ∧ W ⊆ kernelDomain U ∧ ∀ φ : KernelTest U, tsupport φ ⊆ W → K φ = 0}
      from by_contra fun hn => h (.inl ⟨hz.1,hn⟩))
    obtain ⟨b,⟨hb,_,eb⟩,zb⟩ := mem_sUnion.mp (show z ∈ ⋃₀ {W : Set (Phase n) |
      IsOpen W ∧ W ⊆ kernelDomain U ∧ ∀ φ : KernelTest U, tsupport φ ⊆ W → H φ = 0}
      from by_contra fun hn => h (.inr ⟨hz.1,hn⟩))
    apply hz.2
    refine mem_sUnion.mpr ⟨a ∩ b,⟨ha.inter hb,inter_subset_left.trans ua,?_⟩,za,zb⟩
    intro φ hφ
    simp [symmetrize,ea φ (hφ.trans inter_subset_left),eb φ (hφ.trans inter_subset_right)]

theorem proper_average {K H : Kernel U} (hk : ProperlySupported K) (hh : ProperlySupported H) :
    ProperlySupported (symmetrize K H) := by
  have sub := average_support K H
  have piece (S : Set (Phase n)) (ha : IsCompact (kernelSupport K ∩ S))
      (hb : IsCompact (kernelSupport H ∩ S)) :
      IsCompact (kernelSupport (symmetrize K H) ∩ S) := by
    have he : kernelSupport (symmetrize K H) ∩ S =
        kernelSupport (symmetrize K H) ∩ ((kernelSupport K ∩ S) ∪ (kernelSupport H ∩ S)) := by
      rw [← union_inter_distrib_right,← inter_assoc,inter_eq_self_of_subset_left sub]
    rw [he]
    apply ProperAction.compact_support_piece (ha.union hb)
    rintro _ (h|h) <;> exact h.1.1
  intro C hC hc
  exact ⟨piece _ (hk C hC hc).1 (hh C hC hc).1,piece _ (hk C hC hc).2 (hh C hC hc).2⟩

/-- Pointwise quantization with a common diagonal cutoff and both order bounds.
The symbol of the adjoint is specified modulo one order at each scale. -/
def Preliminary (μ : E n → ℝ) (χ : Phase n → ℂ) (m g : ℝ) (G : Set (Phase n))
    (p : ℝ → Phase n → ℝ) (T H : ℝ → Kernel U) : Prop :=
  ∀ ε ∈ Icc (0:ℝ) 1,
    IsAmplitudeKernel (ProperAction.cut χ (fun z => p ε z)) (T ε) ∧
    kernelMicrosupport (T ε) ⊆ G ∧
    StarKernel μ (T ε) (H ε) ∧ ProperlySupported (H ε) ∧
    ∀ l : ℝ, l = m ∨ (0 < ε ∧ l = m-g) →
      IsProperPsi l (T ε) ∧ HasLeftSymbol l (T ε) (fun z => p ε z) ∧
      ∃ r, HasLeftSymbol l (H ε) r ∧ (fun z => (p ε z : ℂ)) ∈ LeadingSymbol U l r

theorem adjoint_unique {μ : E n → ℝ} {K H J : Kernel U}
    (h : StarKernel μ K H) (j : StarKernel μ K J) : H = J := by
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨a,ha,ea⟩ := h φ
  obtain ⟨b,hb,eb⟩ := j φ
  have he : a = b := by
    apply TestFunction.ext
    intro z
    by_cases hz : z ∈ kernelDomain U
    · rw [ha z hz,hb z hz]
    · rw [image_eq_zero_of_notMem_tsupport (f := a) (x := z) (fun t => hz (a.tsupport_subset t)),
        image_eq_zero_of_notMem_tsupport (f := b) (x := z) (fun t => hz (b.tsupport_subset t))]
  rw [ea,eb,he]

theorem preliminary_quantization {μ : E n → ℝ} (hμ : Density U μ)
    {χ : Phase n → ℂ} (hχ : ProperAction.DiagonalCutoff U χ)
    {m g : ℝ} {G : Set (Phase n)} (hp : Family m g a)
    (hs : ∀ ε ∈ Icc (0:ℝ) 1, ∀ K : Kernel U,
      HasLeftSymbol m K (fun z => a ε z) → kernelMicrosupport K ⊆ G) :
    ∃ T H : ℝ → Kernel U, Preliminary μ χ m g G a T H := by
  have step (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) :=
    quantize_two_orders (complex_bounds hp) hχ hε
  choose! T ht using step
  choose! H r hh using fun ε hε =>
    Adjoint.weighted hμ (ht ε hε).2.1.2 (ht ε hε).2.2.1
  refine ⟨T,H,fun ε hε => ?_⟩
  obtain ⟨hk,htm,hl,hg⟩ := ht ε hε
  have ha := hh ε hε
  refine ⟨hk,hs ε hε _ hl,ha.1,ha.2.1,fun l he => ?_⟩
  have hb : IsProperPsi l (T ε) ∧ HasLeftSymbol l (T ε) (fun z => a ε z) := by
    rcases he with rfl|⟨hpos,rfl⟩
    · exact ⟨htm,hl⟩
    · exact hg hpos
  obtain ⟨J,b,hj,_,hb',_,hc⟩ := Adjoint.weighted hμ hb.1.2 hb.2
  refine ⟨hb.1,hb.2,b,?_,?_⟩
  · rw [adjoint_unique ha.1 hj]
    exact hb'
  · simpa only [Complex.conj_ofReal] using hc

/-- A single diagonal cutoff which is independent of the output variable
over the specified compact base. -/
theorem adapted_cutoff (ρ : TestSpace U) :
    ∃ (ψ : TestSpace U) (χ : Phase n → ℂ), ProperAction.DiagonalCutoff U χ ∧
      (∀ x ∈ tsupport ρ, ∀ᶠ y in 𝓝 x, ψ y = 1) ∧
      ∀ x, ρ x = 1 → ∀ y, χ (x,y) = ψ y := by
  obtain ⟨ψ,hψ⟩ := ProperAction.compact_cutoff ρ.hasCompactSupport ρ.tsupport_subset
  obtain ⟨b,hb,hdiag,hpr⟩ := ProperAction.cutoff U
  let χ : Phase n → ℂ := fun z => ρ z.1 * ψ z.2 + (1 - ρ z.1) * b z
  refine ⟨ψ,χ,⟨?_,?_,?_⟩,hψ,fun x hx y => by simp [χ,hx]⟩
  · have hρ := ρ.contDiff.comp (contDiff_fst (E := E n) (F := E n))
    exact (hρ.mul (ψ.contDiff.comp contDiff_snd)).contDiffOn.add
      ((contDiffOn_const.sub hρ.contDiffOn).mul hb)
  · intro x hx
    by_cases hm : x ∈ tsupport ρ
    · filter_upwards [hdiag x hx, continuous_snd.continuousAt.eventually
        (show ∀ᶠ y in 𝓝 (x,x).2, ψ y = 1 from hψ x hm)] with z hz hzy
      change ψ z.2 = 1 at hzy
      simp [χ,hz,hzy]
    · have hn : ∀ᶠ z : Phase n in 𝓝 (x,x), ρ z.1 = 0 := by
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport ρ).isOpen_compl.mem_nhds hm)] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      filter_upwards [hdiag x hx, hn] with z hz hz'
      simp [χ,hz,hz']
  · intro C hu hc
    obtain ⟨D,hd,hc',hp⟩ := hpr C hu hc
    refine ⟨D ∪ (tsupport ρ ∪ tsupport ψ),
      union_subset hd (union_subset ρ.tsupport_subset ψ.tsupport_subset),
      hc'.union (ρ.hasCompactSupport.union ψ.hasCompactSupport),?_⟩
    intro z hz hn
    by_cases hbz : b z = 0
    · have hne : ρ z.1 * ψ z.2 ≠ 0 := by simpa [χ,hbz] using hn
      exact ⟨fun _ => .inr (.inr (subset_tsupport _ (right_ne_zero_of_mul hne))),
        fun _ => .inr (.inl (subset_tsupport _ (left_ne_zero_of_mul hne)))⟩
    · exact ⟨fun h => .inl ((hp z hz hbz).1 h), fun h => .inl ((hp z hz hbz).2 h)⟩

def FixedCut (ρ ψ : TestSpace U) (p : ℝ → Phase n → ℝ) (T : ℝ → Kernel U) : Prop :=
  ∀ ε ∈ Icc (0:ℝ) 1, CompactComposition.Base (tsupport ρ) (fun z => p ε z) ∧
    kernelSupport (T ε) ⊆ tsupport ρ ×ˢ tsupport ψ ∧
    IsAmplitudeKernel (fun z => (p ε (z.1,z.2.2) : ℂ) * ψ z.2.1) (T ε)

theorem fixed_cut_of_preliminary {ρ ψ : TestSpace U}
    {μ : E n → ℝ} {χ : Phase n → ℂ} {m g : ℝ} {G : Set (Phase n)}
    {T H : ℝ → Kernel U} (ht : Preliminary μ χ m g G a T H)
    (hχ : ∀ x, ρ x = 1 → ∀ y, χ (x,y) = ψ y)
    (hρ : ∀ ε ∈ Icc (0:ℝ) 1, ∀ z, a ε z ≠ 0 → ρ z.1 = 1) :
    FixedCut ρ ψ a T := by
  intro ε hε
  have he : ProperAction.cut χ (fun z => (a ε z : ℂ)) =
      (fun z => (a ε (z.1,z.2.2) : ℂ) * ψ z.2.1) := by
    funext z
    by_cases hz : a ε (z.1,z.2.2) = 0
    · simp [ProperAction.cut,hz]
    · simp [ProperAction.cut,hχ _ (hρ ε hε _ hz),mul_comm]
  have hk := (ht ε hε).1
  rw [he] at hk
  refine ⟨?_,?_,hk⟩
  · intro x hx ξ
    have heq : a ε (x,ξ) = 0 := by
      by_contra hn
      have hh : ρ x = 1 := hρ ε hε _ hn
      exact hx (subset_tsupport _ (show ρ x ≠ 0 by rw [hh]; exact one_ne_zero))
    simp [heq]
  have he' : ProperAction.cut (fun w => ρ w.1 * ψ w.2) (fun z => (a ε z : ℂ)) =
      (fun z => (a ε (z.1,z.2.2) : ℂ) * ψ z.2.1) := by
    funext z
    by_cases hz : a ε (z.1,z.2.2) = 0
    · simp [ProperAction.cut,hz]
    · have hr : ρ z.1 = 1 := hρ ε hε _ hz
      simp [ProperAction.cut,hr,mul_comm]
  rw [← he'] at hk
  intro z hz
  by_contra hn
  obtain ⟨w,hw,_,hne⟩ := ProperAction.support_meets hk hz
    ((isClosed_tsupport ρ).prod (isClosed_tsupport ψ)).isOpen_compl hn
  exact hw ⟨subset_tsupport _ (left_ne_zero_of_mul hne),
    subset_tsupport _ (right_ne_zero_of_mul hne)⟩

theorem preliminary_operators {μ : E n → ℝ} (hμ : Density U μ)
    (hf : HamiltonFlowBox U q W V F) (huv : u ≤ v)
    (h : Symbols q c W V I F u v y s N k L a b d e) :
    let G := W ∩ F ⁻¹' (Icc k.left k.right ×ˢ tsupport k.side)
    let J := W ∩ F ⁻¹' (tsupport (deriv k.inc) ×ˢ tsupport k.side)
    ∃ (ρ ψ : TestSpace U) (χ : Phase n → ℂ) (T H B Bs D Ds Err Es : ℝ → Kernel U),
      ProperAction.DiagonalCutoff U χ ∧
      Preliminary μ χ (2*s) (2*N) G a T H ∧ Preliminary μ χ s N G b B Bs ∧
      Preliminary μ χ s N G d D Ds ∧ Preliminary μ χ (2*s) (2*N) J e Err Es ∧
      (∀ x ∈ tsupport ρ, ∀ᶠ y in 𝓝 x, ψ y = 1) ∧
      FixedCut ρ ψ a T ∧ FixedCut ρ ψ b B ∧ FixedCut ρ ψ d D ∧ FixedCut ρ ψ e Err ∧
      ∀ ε ∈ Icc (0:ℝ) 1, ProperlySupported (symmetrize (T ε) (H ε)) ∧
        StarKernel μ (symmetrize (T ε) (H ε)) (symmetrize (T ε) (H ε)) := by
  obtain ⟨ρ,hρ⟩ := base_cutoff hf h.1
  obtain ⟨ψ,χ,hχ,hψ,hfix⟩ := adapted_cutoff ρ
  obtain ⟨hk,_,ha,hb,hd,he,_⟩ := id h
  obtain ⟨_,_,_,_,_,_,_,hc,hs,_⟩ := hk
  have hcomp := (isCompact_Icc (a := k.left) (b := k.right)).prod
    (show IsCompact (tsupport k.side) from hc)
  have hv (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) (z : Phase n)
      (hz : z ∉ W ∩ F ⁻¹' (Icc k.left k.right ×ˢ tsupport k.side)) :=
    vanishing h hε (z := z) (fun ht => hz ⟨ht.1,ht.2.1⟩)
  obtain ⟨T,H,hT⟩ := preliminary_quantization hμ hχ ha (fun ε hε _ hp =>
    microsupport_of_vanishing hf hcomp hs hp (fun z hz => by simp [(hv ε hε z hz).1]))
  obtain ⟨B,Bs,hB⟩ := preliminary_quantization hμ hχ hb (fun ε hε _ hp =>
    microsupport_of_vanishing hf hcomp hs hp (fun z hz => by simp [(hv ε hε z hz).2.1]))
  obtain ⟨D,Ds,hD⟩ := preliminary_quantization hμ hχ hd (fun ε hε _ hp =>
    microsupport_of_vanishing hf hcomp hs hp (fun z hz => by simp [(hv ε hε z hz).2.2.1]))
  obtain ⟨Err,Es,hE⟩ := preliminary_quantization hμ hχ he
    (fun _ hε _ hp => incoming_microsupport huv hf h hε hp)
  have hbase (z : Phase n) (hz : ρ z.1 ≠ 1) :
      z ∉ W ∩ F ⁻¹' (Icc k.left k.right ×ˢ tsupport k.side) :=
    fun hm => hz (hρ z hm.1 hm.2).self_of_nhds
  refine ⟨ρ,ψ,χ,T,H,B,Bs,D,Ds,Err,Es,hχ,hT,hB,hD,hE,hψ,
    fixed_cut_of_preliminary hT hfix (fun ε hε z hn => by_contra fun hz =>
      hn (hv ε hε z (hbase z hz)).1),
    fixed_cut_of_preliminary hB hfix (fun ε hε z hn => by_contra fun hz =>
      hn (hv ε hε z (hbase z hz)).2.1),
    fixed_cut_of_preliminary hD hfix (fun ε hε z hn => by_contra fun hz =>
      hn (hv ε hε z (hbase z hz)).2.2.1),
    fixed_cut_of_preliminary hE hfix (fun ε hε z hn => by_contra fun hz =>
      hn (hv ε hε z (hbase z hz)).2.2.2),fun ε hε => ?_⟩
  obtain ⟨_,_,hstar,hproper,hm⟩ := hT ε hε
  exact ⟨proper_average (hm _ (.inl rfl)).1.2 hproper,symmetric_average hμ hstar⟩

/-- The ordinary commutator before symmetrization. Both products have the
required box support, and the difference gains one order. -/
theorem preliminary_commutator (comm : Commutator.Expected.commutator)
    (micro : MicroIdeal.Expected.localProduct)
    {Q : Kernel U} (hq : IsProperPsi 1 Q)
    {μ : E n → ℝ} {χ : Phase n → ℂ} {m g : ℝ} {G : Set (Phase n)}
    {T H : ℝ → Kernel U} (ht : Preliminary μ χ m g G a T H)
    {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) 1) {l : ℝ} (hl : l = m ∨ (0 < ε ∧ l = m-g)) :
    ∃ X Y : Kernel U, ProductKernel Q (T ε) X ∧ ProductKernel (T ε) Q Y ∧
      kernelMicrosupport X ⊆ G ∧ kernelMicrosupport Y ⊆ G ∧ IsProperPsi l (X-Y) ∧
      ∀ (O : Opens (E n)) (p r : Sym n),
        HasLocalLeftSymbol O 1 Q p → HasLocalLeftSymbol O l (T ε) r →
        ∃ b, HasLocalLeftSymbol O l (X-Y) b ∧
          Commutator.principal p r ∈ LeadingSymbol O l b := by
  obtain ⟨_,hs,_,_,hord⟩ := ht ε hε
  have hp := (hord l hl).1
  obtain ⟨X,Y,hx,hy,hd,hb⟩ := comm hq hp
  have eq : 1+l-1 = l := by ring
  rw [eq] at hd hb
  refine ⟨X,Y,hx,hy,(micro hq hp hx).trans (inter_subset_right.trans hs),
    (micro hp hq hy).trans (inter_subset_left.trans hs),hd,?_⟩
  intro O p r h1 h2
  obtain ⟨b,hb',hc,_⟩ := hb O p r h1 h2
  exact ⟨b,hb',hc⟩

theorem choose_symbols {Q Qstar : Kernel U} {μ : E n → ℝ}
    (hi : Input Q Qstar q c μ) (hf : HamiltonFlowBox U q W V F)
    (huv : u ≤ v) (hseg : ∀ t ∈ Icc u v, (t,y) ∈ V) (ho : IsOpen I) (hy : (u,y) ∈ I)
    (s : ℝ) (N : ℕ) :
    ∃ k L a b d e, Symbols q c W V I F u v y s N k L a b d e :=
  CommutatorSymbols.construct hf hi.2.2.2.2.2.1 huv hseg ho hy s N


section FullSymbol
open KernelLimit Bookkeeping
open CompactComposition hiding Family

def multiplier (ψ : TestSpace U) : Sym n := fun z => ψ z.1

theorem multiplier_symbol (ψ : TestSpace U) : IsSymbol univ 0 (multiplier ψ) := by
  let P := ContinuousLinearMap.fst ℝ (E n) (E n)
  refine ⟨isOpen_univ,(ψ.contDiff.comp P.contDiff).contDiffOn,?_⟩
  intro X _ hx α β
  have hd := (smooth_partials isOpen_univ ψ.contDiff.contDiffOn (coords α)).continuousOn
  obtain ⟨M,hM⟩ := hx.exists_bound_of_continuousOn (hd.mono (subset_univ _))
  refine ⟨|M|,abs_nonneg _,fun x h ξ => ?_⟩
  unfold mixed
  rw [show multiplier ψ = ψ ∘ P from rfl,
    pull_partials isOpen_univ ψ.contDiff.contDiffOn P _ _ (mem_univ _)]
  simp only [List.map_append,List.map_map]
  by_cases hβ : β = 0
  · subst β
    have eq : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
    simp only [eq,List.map_nil,List.append_nil,Pi.zero_apply,Finset.sum_const_zero,
      Nat.cast_zero,sub_zero,Real.rpow_zero,mul_one]
    rw [show (⇑P ∘ fun v => (v,0)) = id from rfl,List.map_id]
    exact (hM x h).trans (le_abs_self M)
  · have hn : coords β ≠ [] := by
      intro he
      apply hβ
      funext i
      have hi := List.flatMap_eq_nil_iff.mp he i (List.mem_finRange i)
      simpa using hi
    obtain ⟨v,l,hl⟩ := List.exists_cons_of_ne_nil hn
    rw [hl,List.map_cons,partials_zero_dir _ _ (by
      apply List.mem_append_right
      exact List.mem_cons.mpr (.inl rfl)),
      Pi.zero_apply,norm_zero]
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

theorem multiplier_base (ψ : TestSpace U) : Base (tsupport ψ) (multiplier ψ) :=
  fun _ hx _ => image_eq_zero_of_notMem_tsupport (f := ψ) hx

theorem multiplier_action (ψ u : TestSpace U) :
    Op (multiplier ψ) u = fun x => ψ x * u x := by
  have hi : inverseFourier (fourier u) = u :=
    (FourierScale.schwartz (u.hasCompactSupport.toSchwartzMap u.contDiff)).2.2.1
  funext x
  change inverseFourier (fun ξ => ψ x * fourier u ξ) x = _
  conv_rhs => rw [← congrFun hi x]
  unfold inverseFourier
  simp only [mul_left_comm _ (ψ x),MeasureTheory.integral_const_mul]

theorem fixed_cut_action {ψ : TestSpace U} {p : Sym n} {m : ℝ}
    (hp : IsSymbol U m p) {T : Kernel U}
    (ht : IsAmplitudeKernel (fun z => p (z.1,z.2.2) * ψ z.2.1) T)
    (u v : TestSpace U) :
    kernelAction T u v = testPairing
      (fun x => inverseFourier (fun ξ => p (x,ξ) * fourier (Op (multiplier ψ) u) ξ) x) v := by
  rw [multiplier_action]
  let w : TestSpace U := ⟨fun y => ψ y * u y,ψ.contDiff.mul u.contDiff,
    u.hasCompactSupport.mul_left,tsupport_mul_subset_right.trans u.tsupport_subset⟩
  obtain ⟨K,hK,_⟩ := distributionLimit (U := U) (leftAmplitude hp)
  change kernelAction T u v = testPairing (Op p w) v
  rw [← agreement hp hK]
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  apply tendsto_nhds_unique (ht χ hχ (kernelTensor v u))
  apply (hK χ hχ (kernelTensor v w)).congr'
  filter_upwards with δ
  apply MeasureTheory.integral_congr_ae
  filter_upwards with z
  have he : cutoffKernel (fun z => p (z.1,z.2.2) * ψ z.2.1) χ δ z =
      cutoffKernel (left p) χ δ z * ψ z.2 := by
    unfold cutoffKernel inverseFourier left
    simp only [mul_right_comm _ (ψ z.2),← mul_assoc, MeasureTheory.integral_mul_const]
  rw [he]
  change _ * (v z.1 * (ψ z.2 * u z.2)) = _ * (v z.1 * u z.2)
  ring

variable {X Y : Set (E n)} {m g l j : ℝ} {P R : ℝ → Sym n}

def Based (X : Set (E n)) (P : ℝ → Sym n) : Prop :=
  IsCompact X ∧ ∀ ε ∈ Icc (0:ℝ) 1, Base X (P ε)

theorem uniform_univ {p : Sym n} (hp : UniformSymbol univ m p) :
    IsSymbol univ m p := by
  refine ⟨hp.1,hp.2.1,fun _ _ _ α β => ?_⟩
  obtain ⟨C,hC,hb⟩ := hp.2.2 α β
  exact ⟨C,hC,fun x _ => hb x (mem_univ _)⟩

theorem bounded_family (hb : Bounds m g P) (hx : Based X P) :
    CompactComposition.Family X m (P '' Icc 0 1) := by
  refine ⟨hx.1,?_,?_⟩
  · rintro _ ⟨ε,hε,rfl⟩
    exact ⟨by simpa [contDiffOn_univ] using (hb.1 ε hε).2.1,hx.2 ε hε⟩
  intro α β
  obtain ⟨C,hC,h⟩ := hb.2.1 α β
  refine ⟨C,hC,?_⟩
  rintro _ ⟨ε,hε,rfl⟩ x ξ
  exact h ε hε (x,ξ)

theorem family_uniform {A : Set (Sym n)} (ha : CompactComposition.Family X m A)
    {p : Sym n} (hp : p ∈ A) : UniformSymbol univ m p := by
  refine ⟨isOpen_univ,(ha.2.1 _ hp).1.contDiffOn,fun α β => ?_⟩
  obtain ⟨C,hC,h⟩ := ha.2.2 α β
  exact ⟨C,hC,fun x _ => h _ hp x⟩

theorem compose_bounds (hp : Bounds m g P) (hr : Bounds l j R)
    (hx : Based X P) (hy : Based Y R) (N : ℕ) :
    Bounds (m+l-N) (g+j) (fun ε => composeSymbol (P ε) (R ε) - expansion (P ε) (R ε) N) := by
  have hf := uniformExpansion (bounded_family hp hx) (bounded_family hr hy) N
  refine ⟨fun ε hε => family_uniform hf
    ⟨_,mem_image_of_mem P hε,_,mem_image_of_mem R hε,rfl⟩,?_,?_⟩
  · intro α β
    obtain ⟨C,hC,h⟩ := hf.2.2 α β
    exact ⟨C,hC,fun ε hε z =>
      h _ ⟨_,mem_image_of_mem P hε,_,mem_image_of_mem R hε,rfl⟩ z.1 z.2⟩
  intro ε hε
  have he : ε ∈ Icc (0:ℝ) 1 := ⟨hε.1.le,hε.2⟩
  rw [show m+l-N-(g+j) = (m-g)+(l-j)-N by ring]
  exact family_uniform (uniformExpansion
    (singleton_family hx.1 (hx.2 ε he) (uniform_univ (hp.2.2 ε hε)))
    (singleton_family hy.1 (hy.2 ε he) (uniform_univ (hr.2.2 ε hε))) N)
    ⟨_,rfl,_,rfl,rfl⟩

theorem composition_order (hp : Bounds m g P) (hr : Bounds l j R)
    (hx : Based X P) (hy : Based Y R) :
    Bounds (m+l) (g+j) (fun ε => composeSymbol (P ε) (R ε)) := by
  have he (a b : Sym n) : expansion a b 0 = 0 := by
    funext z
    simp [expansion,indices]
  simpa only [Nat.cast_zero,sub_zero,he] using compose_bounds hp hr hx hy 0

theorem multiplier_bounds (ψ : TestSpace U) :
    Bounds 0 0 (fun _ => multiplier ψ) := by
  have hf := singleton_family ψ.hasCompactSupport (multiplier_base ψ) (multiplier_symbol ψ)
  have hu := family_uniform hf (mem_singleton _)
  refine ⟨fun _ _ => hu,?_,fun _ _ => by simpa using hu⟩
  intro α β
  obtain ⟨C,hC,h⟩ := hu.2.2 α β
  exact ⟨C,hC,fun _ _ z => h _ (mem_univ _) z.2⟩

theorem multiplier_based (ψ : TestSpace U) :
    Based (tsupport ψ) (fun _ => multiplier ψ) :=
  ⟨ψ.hasCompactSupport,fun _ _ => multiplier_base ψ⟩

theorem mixed_locally_constant {p : Sym n} {z : Phase n} {c : ℂ}
    (h : p =ᶠ[𝓝 z] fun _ => c) {α : MI n} (ha : α ≠ 0) : mixed α 0 p z = 0 := by
  have hn : coords α ≠ [] := by
    intro he
    apply ha
    funext i
    simpa using List.flatMap_eq_nil_iff.mp he i (List.mem_finRange i)
  have hp (ds : List (Phase n)) (hne : ds ≠ []) :
      partials ds p =ᶠ[𝓝 z] fun _ => 0 := by
    induction ds with
    | nil => contradiction
    | cons v ds ih =>
      change (fun w => fderiv ℝ (partials ds p) w v) =ᶠ[𝓝 z] _
      by_cases hds : ds = []
      · subst ds
        filter_upwards [h.fderiv (𝕜 := ℝ)] with w hw
        change fderiv ℝ p w v = 0
        simp [hw]
      · filter_upwards [(ih hds).fderiv (𝕜 := ℝ)] with w hw
        simp [hw]
  unfold mixed
  exact (hp _ (by simp [hn])).self_of_nhds

theorem multiplier_expansion {ψ : TestSpace U} (hc : IsClosed X)
    (hψ : ∀ x ∈ X, ∀ᶠ y in 𝓝 x, ψ y = 1)
    {p : Sym n} (hb : Base X p) {N : ℕ} (hN : 0 < N) :
    expansion p (multiplier ψ) N = p := by
  funext z
  unfold expansion
  rw [Finset.sum_eq_single_of_mem 0 (index_mem.mpr (by simpa [degree] using hN))]
  · simp only [mix0]
    by_cases hx : z.1 ∈ X
    · simp [degree,multiplier,(hψ _ hx).self_of_nhds]
    · simp [hb _ hx z.2]
  intro α _ ha
  by_cases hx : z.1 ∈ X
  · have he : multiplier ψ =ᶠ[𝓝 z] fun _ => 1 :=
      continuous_fst.continuousAt.eventually (hψ _ hx)
    simp [mixed_locally_constant he ha]
  · simp [hb.mixed_zero hc hx z.2]

theorem cutoff_error_bounds {ψ : TestSpace U} (hp : Bounds m g P) (hx : Based X P)
    (hψ : ∀ x ∈ X, ∀ᶠ y in 𝓝 x, ψ y = 1) {N : ℕ} (hN : 0 < N) :
    Bounds (m-N) g (fun ε => composeSymbol (P ε) (multiplier ψ) - P ε) := by
  have hb := compose_bounds hp (multiplier_bounds ψ) hx (multiplier_based ψ) N
  simp only [add_zero] at hb
  have he (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) :=
    multiplier_expansion hx.1.isClosed hψ (hx.2 _ hε) hN
  refine ⟨fun ε hε => by simpa only [he ε hε] using hb.1 ε hε,?_,?_⟩
  · intro α β
    obtain ⟨C,hC,h⟩ := hb.2.1 α β
    exact ⟨C,hC,fun ε hε => by simpa only [he ε hε] using h ε hε⟩
  · intro ε hε
    simpa only [he ε ⟨hε.1.le,hε.2⟩] using hb.2.2 ε hε

theorem exact_cut_symbol {ψ : TestSpace U} {p : Sym n} {T : Kernel U}
    (hx : IsCompact X) (hb : Base X p) (hp : UniformSymbol univ m p)
    (ht : IsAmplitudeKernel (fun z => p (z.1,z.2.2) * ψ z.2.1) T) :
    IsAmplitudeKernel (left (composeSymbol p (multiplier ψ))) T := by
  have hψ := multiplier_symbol ψ
  have hY := multiplier_base ψ
  have hact := (exactComposition hx ψ.hasCompactSupport hb hY (uniform_univ hp) hψ).2.2 (U := U)
  have hu := (composition_order (P := fun _ => p) (g := 0) (m := m)
    ⟨fun _ _ => hp,fun α β => by
      obtain ⟨C,hC,h⟩ := hp.2.2 α β
      exact ⟨C,hC,fun _ _ z => h z.1 trivial z.2⟩, fun _ _ => by simpa using hp⟩
    (multiplier_bounds ψ) ⟨hx,fun _ _ => hb⟩ (multiplier_based ψ)).1 0 ⟨le_rfl,zero_le_one⟩
  have hs := chart_symbol (U := U) hu
  obtain ⟨K,hK,_⟩ := distributionLimit (U := U) (leftAmplitude hs)
  suffices T = K by rwa [this]
  apply Adjoint.kernel_ext
  intro u v
  rw [fixed_cut_action (chart_symbol hp) ht,agreement hs hK]
  exact congrArg (fun f => testPairing f v) (funext (hact u))

/-- All orders of the correction are controlled with the same exact
full symbol. No choice of representative depends on the truncation. -/
theorem full_symbol_of_fixed_cut {ρ ψ : TestSpace U} {T : ℝ → Kernel U}
    (hp : Family m g a) (ht : FixedCut ρ ψ a T)
    (hψ : ∀ x ∈ tsupport ρ, ∀ᶠ y in 𝓝 x, ψ y = 1) :
    ∃ P : ℝ → Sym n, Based (tsupport ρ) P ∧ Bounds m g P ∧
      (∀ ε ∈ Icc (0:ℝ) 1, IsAmplitudeKernel (left (P ε)) (T ε)) ∧
      ∀ N : ℕ, 0 < N → Bounds (m-N) g (fun ε z => P ε z - a ε z) := by
  let p : ℝ → Sym n := fun ε z => a ε z
  have hx : Based (tsupport ρ) p := ⟨ρ.hasCompactSupport,fun ε hε => (ht ε hε).1⟩
  have hb := complex_bounds hp
  refine ⟨fun ε => composeSymbol (p ε) (multiplier ψ),
    ⟨hx.1,fun ε hε => (hx.2 ε hε).compose⟩,?_,fun ε hε => ?_,fun N hN => ?_⟩
  · simpa only [add_zero] using composition_order hb (multiplier_bounds ψ) hx (multiplier_based ψ)
  · exact exact_cut_symbol hx.1 (hx.2 ε hε) (hb.1 ε hε) (ht ε hε).2.2
  · exact cutoff_error_bounds hb hx hψ hN

open private pair_ext pair_apply from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

theorem compact_product {p r : Sym n} {K L M : Kernel U}
    (hx : IsCompact X) (hy : IsCompact Y) (hyU : Y ⊆ U)
    (hp : Base X p) (hr : Base Y r)
    (hu : UniformSymbol univ m p) (hv : UniformSymbol univ l r)
    (hk : IsAmplitudeKernel (left p) K) (hl : IsAmplitudeKernel (left r) L)
    (hlp : IsProperPsi l L)
    (hc : IsAmplitudeKernel (left (composeSymbol p r)) M)
    (hs : IsSymbol U (m+l) (composeSymbol p r)) : ProductKernel K L M := by
  obtain ⟨A,_,B,_,ha,_⟩ := ProperAction.actions hlp
  refine ⟨A,B,ha,fun u v => ?_⟩
  let u' : TestSpace (n := n) ⊤ := ⟨u,u.contDiff,u.hasCompactSupport,subset_univ _⟩
  have smooth : ContDiff ℝ ∞ (Op r u) := ProperAction.smooth_op (uniform_univ hv) u'
  have sub : tsupport (Op r u) ⊆ Y := by
    apply closure_minimal _ hy.isClosed
    intro x hx'
    by_contra hn
    apply hx'
    simp [Op,inverseFourier,hr x hn]
  let w : TestSpace U := ⟨Op r u,smooth,hy.of_isClosed_subset (isClosed_tsupport _) sub,
    sub.trans hyU⟩
  have he : B u = w := by
    apply pair_ext
    intro t
    rw [pair_apply,pair_apply,← ha.1,agreement (chart_symbol hv) hl]
    rfl
  rw [he,agreement hs hc,agreement (chart_symbol hu) hk]
  have hact := (exactComposition hx hy hp hr (uniform_univ hu) (uniform_univ hv)).2.2 u
  exact congrArg (fun f => testPairing f v) (funext hact).symm

end FullSymbol

section UniformSmoothing
open KernelLimit MeasureTheory
open private raw_diff raw_regular raw_pair from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01

/-- Uniform base derivatives at arbitrary negative order suffice to
bound every derivative of the inverse Fourier integral. -/
def RapidAmplitude (U : Opens (E n)) (p : ℝ → Amp n) : Prop :=
  (∀ ε ∈ Icc (0:ℝ) 1, ∀ m, KernelLimit.Good U m (p ε)) ∧
  ∀ (b : List (Side n)) (s : ℝ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∈ kernelDomain U, ∀ ξ : E n,
      ‖b.foldr baseDer (p ε) (z.1,z.2,ξ)‖ ≤ C * rho ξ ^ s

theorem rapid_left {P : ℝ → Sym n} (h : ∀ m : ℝ, Bounds m 0 P) :
    RapidAmplitude U (fun ε => left (P ε)) := by
  have ha (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) (m : ℝ) :=
    leftAmplitude (chart_symbol (U := U) ((h m).1 ε hε))
  refine ⟨fun ε hε m => good_of_amp (ha ε hε m),?_⟩
  intro b s
  obtain ⟨α,γ,hb⟩ := base_perm b
  obtain ⟨C,hC,hbound⟩ := (h s).2.1 α 0
  refine ⟨C,hC,fun ε hε z hz ξ => ?_⟩
  have he : b.foldr baseDer (left (P ε)) = partials (b.map liftDir) (left (P ε)) := by
    unfold partials
    rw [List.foldr_map]
    rfl
  let L : Triple n →L[ℝ] Phase n :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hm : (z.1,z.2,ξ) ∈ ampSet U := ⟨hz.1,hz.2,trivial⟩
  rw [he,partials_perm (ampOpen U) (ha ε hε s).2.1 hb hm,
    show left (P ε) = P ε ∘ L from rfl,
    pull_partials (isOpen_univ.prod isOpen_univ) ((h s).1 ε hε).2.1 L _ _
      (show L (z.1,z.2,ξ) ∈ _ from ⟨trivial,trivial⟩)]
  simp only [List.map_append,List.map_map]
  cases coords γ with
  | nil =>
    rw [List.map_nil,List.append_nil]
    have h0 : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
    have H := hbound ε hε (z.1,ξ)
    simp only [mixed,h0,List.map_nil,List.append_nil,Pi.zero_apply,
      Finset.sum_const_zero,Nat.cast_zero,sub_zero] at H
    exact H
  | cons v vs =>
    rw [List.map_cons,partials_zero_dir _ _ (by
      apply List.mem_append_right
      exact List.mem_cons.mpr (.inl rfl)),Pi.zero_apply,norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (rho_pos _).le _)

variable {p : ℝ → Amp n}

theorem RapidAmplitude.step (hp : RapidAmplitude U p) (v : Side n) :
    RapidAmplitude U (fun ε => nextAmp v (p ε)) := by
  refine ⟨fun ε hε m => ?_,?_⟩
  · simpa using (hp.1 ε hε (m-1)).step v
  intro b s
  obtain ⟨A,hA,h1⟩ := hp.2 (b ++ [v]) (s-1)
  obtain ⟨B,hB,h2⟩ := hp.2 b (s-1)
  let i := Sum.elim id id v
  refine ⟨(1 + ‖linearPhase v‖ + ‖((0:ℕ):ℂ) * linearPhase v (axis i)‖) * (A+B),
    by positivity,fun ε hε z hz ξ => ?_⟩
  have hm : (z.1,z.2,ξ) ∈ ampSet U := ⟨hz.1,hz.2,trivial⟩
  have hh := Real.rpow_nonneg (rho_pos ξ).le (s-1)
  have h₁ := (h1 ε hε z hz ξ).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hh)
  have h₂ := (h2 ε hε z hz ξ).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hh)
  simpa [jet] using jet_estimate (hp.1 ε hε s).1 v b i 0 hm (m := s-1)
    (add_nonneg hA hB) (by simpa [jet] using h₁) (by simpa [jet] using h₂)
    (by simpa [jet] using h₂)

def integrableOrder (n : ℕ) := -(Module.finrank ℝ (E n) : ℝ) - 2

theorem RapidAmplitude.smooth (hp : RapidAmplitude U p) {ε : ℝ}
    (hε : ε ∈ Icc (0:ℝ) 1) :
    ContDiffOn ℝ ∞ (rawKernel (p ε)) (kernelDomain U : Set _) := by
  apply contDiffOn_infty.mpr
  intro j
  exact raw_regular j (hp.1 ε hε (integrableOrder n - j)) (by unfold integrableOrder; linarith)

theorem RapidAmplitude.bound (hp : RapidAmplitude U p) (j : ℕ) :
    ∃ C : ℝ, ∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∈ kernelDomain U,
      ‖iteratedFDeriv ℝ j (rawKernel (p ε)) z‖ ≤ C := by
  induction j generalizing p with
  | zero =>
    obtain ⟨C,_,hb⟩ := hp.2 [] (integrableOrder n)
    have hi := rho_int (n := n) (s := integrableOrder n) (by unfold integrableOrder; linarith)
    refine ⟨‖coeff n‖ * ∫ ξ : E n, C * rho ξ ^ integrableOrder n,fun ε hε z hz => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    change ‖coeff n * ∫ ξ : E n, wave (z.1-z.2) ξ * p ε (z.1,z.2,ξ)‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply norm_integral_le_of_norm_le (hi.const_mul C)
    filter_upwards with ξ
    rw [norm_mul,CompactSymbolTransform.norm_wave,one_mul]
    exact hb ε hε z hz ξ
  | succ j ih =>
    choose C hC using fun v => ih (hp.step v)
    refine ⟨∑ v, ‖insertDir v‖ * C v,fun ε hε z hz => ?_⟩
    let g := fun v => (insertDir v) ∘ rawKernel (nextAmp v (p ε))
    have hd (v : Side n) : ContDiffAt ℝ ∞ (rawKernel (nextAmp v (p ε))) z :=
      ((hp.step v).smooth hε).contDiffAt ((kernelDomain U).isOpen.mem_nhds hz)
    have he : fderiv ℝ (rawKernel (p ε)) =ᶠ[𝓝 z] fun w => ∑ v, g v w := by
      filter_upwards [(kernelDomain U).isOpen.mem_nhds hz] with w hw
      exact (raw_diff (hp.1 ε hε (integrableOrder n))
        (by unfold integrableOrder; linarith) hw).fderiv
    rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds,
      iteratedFDeriv_fun_sum_apply (f := g) (fun v _ =>
        ((insertDir v).contDiff.contDiffAt.comp z (hd v)).of_le (by simp))]
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun v _ =>
      ((insertDir v).norm_iteratedFDeriv_comp_left (hd v) (by simp : (j : ℕ∞ω) ≤ ∞)).trans
        (mul_le_mul_of_nonneg_left (hC v ε hε z hz) (norm_nonneg _))

theorem uniformly_smooth_of_rapid {P : ℝ → Sym n} {T : ℝ → Kernel U}
    (hp : ∀ m : ℝ, Bounds m 0 P)
    (ht : ∀ ε ∈ Icc (0:ℝ) 1, IsAmplitudeKernel (left (P ε)) (T ε)) :
    UniformSmooth T := by
  have h := rapid_left (U := U) hp
  refine ⟨fun ε => rawKernel (left (P ε)),fun ε hε =>
    ⟨h.smooth hε,raw_pair (leftAmplitude (chart_symbol ((hp (integrableOrder n)).1 ε hε)))
      (ht ε hε) (by unfold integrableOrder; linarith)⟩,?_⟩
  intro S hs _ j
  obtain ⟨C,hC⟩ := h.bound j
  exact ⟨C,fun ε hε z hz => hC ε hε z (hs hz)⟩

end UniformSmoothing
section UniformProducts
open CompactComposition hiding Family
open KernelLimit
open private mixed_sub from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01
variable {X Y : Set (E n)} {m l g j : ℝ} {P R : ℝ → Sym n} {K L : ℝ → Kernel U}

theorem Bounds.weaken (hp : Bounds m g P) (hm : m ≤ l) : Bounds l 0 P := by
  have h (α β : MI n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ z : Phase n,
      ‖mixed α β (P ε) z‖ ≤ C * rho z.2 ^ (l - (∑ i, β i : ℕ)) := by
    obtain ⟨C,hC,hb⟩ := hp.2.1 α β
    refine ⟨C,hC,fun ε hε z => (hb ε hε z).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    exact Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.mpr (by simp))
      (sub_le_sub hm le_rfl)
  have hu (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) : UniformSymbol univ l (P ε) := by
    refine ⟨isOpen_univ,(hp.1 ε hε).2.1,fun α β => ?_⟩
    obtain ⟨C,hC,hb⟩ := h α β
    exact ⟨C,hC,fun x _ ξ => hb ε hε (x,ξ)⟩
  exact ⟨hu,h,fun ε hε => by simpa using hu ε ⟨hε.1.le,hε.2⟩⟩

theorem Bounds.sub (hp : Bounds m g P) (hr : Bounds m g R) :
    Bounds m g (fun ε => P ε - R ε) := by
  have diff {a b : Sym n} {s : ℝ} (ha : UniformSymbol univ s a)
      (hb : UniformSymbol univ s b) (α β : MI n) (z : Phase n) :
      ‖mixed α β (a-b) z‖ ≤ ‖mixed α β a z‖ + ‖mixed α β b z‖ := by
    unfold mixed
    rw [mixed_sub isOpen_univ ha.2.1 hb.2.1 _ (show z ∈ _ from ⟨trivial,trivial⟩),
      Pi.sub_apply]
    exact norm_sub_le _ _
  have hu {a b : Sym n} {s : ℝ} (ha : UniformSymbol univ s a)
      (hb : UniformSymbol univ s b) : UniformSymbol univ s (a-b) := by
    refine ⟨isOpen_univ,ha.2.1.sub hb.2.1,fun α β => ?_⟩
    obtain ⟨A,hA,ea⟩ := ha.2.2 α β
    obtain ⟨B,hB,eb⟩ := hb.2.2 α β
    refine ⟨A+B,add_nonneg hA hB,fun x hx ξ => ?_⟩
    rw [add_mul]
    exact (diff ha hb α β (x,ξ)).trans (add_le_add (ea x hx ξ) (eb x hx ξ))
  refine ⟨fun ε hε => hu (hp.1 ε hε) (hr.1 ε hε),?_,
    fun ε hε => hu (hp.2.2 ε hε) (hr.2.2 ε hε)⟩
  intro α β
  obtain ⟨A,hA,ea⟩ := hp.2.1 α β
  obtain ⟨B,hB,eb⟩ := hr.2.1 α β
  refine ⟨A+B,add_nonneg hA hB,fun ε hε z => ?_⟩
  rw [add_mul]
  exact (diff (hp.1 ε hε) (hr.1 ε hε) α β z).trans
    (add_le_add (ea ε hε z) (eb ε hε z))

theorem product_family (hp : Bounds m g P) (hr : Bounds l j R)
    (hx : Based X P) (hy : Based Y R) (hyU : Y ⊆ U)
    (hk : ∀ ε ∈ Icc (0:ℝ) 1, IsAmplitudeKernel (left (P ε)) (K ε))
    (hl : ∀ ε ∈ Icc (0:ℝ) 1, IsAmplitudeKernel (left (R ε)) (L ε))
    (hlp : ∀ ε ∈ Icc (0:ℝ) 1, IsProperPsi l (L ε)) :
    ∃ M : ℝ → Kernel U, ∀ ε ∈ Icc (0:ℝ) 1,
      ProductKernel (K ε) (L ε) (M ε) ∧
      IsAmplitudeKernel (left (composeSymbol (P ε) (R ε))) (M ε) := by
  have hs (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) :=
    chart_symbol (U := U) ((composition_order hp hr hx hy).1 ε hε)
  choose! M hM using fun ε hε =>
    (distributionLimit (U := U) (leftAmplitude (hs ε hε))).exists
  exact ⟨M,fun ε hε => ⟨compact_product hx.1 hy.1 hyU (hx.2 ε hε) (hy.2 ε hε)
    (hp.1 ε hε) (hr.1 ε hε) (hk ε hε) (hl ε hε) (hlp ε hε) (hM ε hε)
    (hs ε hε),hM ε hε⟩⟩

theorem rapid_product (hp : Bounds m g P) (hr : Bounds l j R)
    (hx : Based X P) (hy : Based Y R)
    (he : ∀ N : ℕ, ∀ s : ℝ, Bounds s 0 (fun ε => expansion (P ε) (R ε) N)) :
    ∀ s : ℝ, Bounds s 0 (fun ε => composeSymbol (P ε) (R ε)) := by
  intro s
  obtain ⟨N,hN⟩ := exists_nat_gt (m+l-s)
  have h1 := (compose_bounds hp hr hx hy N).weaken (l := s) (by linarith)
  have h2 := (he N s).sub (he N s)
  simpa only [sub_self,zero_sub,sub_neg_eq_add,sub_add_cancel] using h1.sub (h2.sub (he N s))

theorem smoothing_product (hp : Bounds m g P) (hr : Bounds l j R)
    (hx : Based X P) (hy : Based Y R) (hyU : Y ⊆ U)
    (hk : ∀ ε ∈ Icc (0:ℝ) 1, IsAmplitudeKernel (left (P ε)) (K ε))
    (hl : ∀ ε ∈ Icc (0:ℝ) 1, IsAmplitudeKernel (left (R ε)) (L ε))
    (hlp : ∀ ε ∈ Icc (0:ℝ) 1, IsProperPsi l (L ε))
    (he : ∀ N : ℕ, ∀ s : ℝ, Bounds s 0 (fun ε => expansion (P ε) (R ε) N)) :
    ∃ M : ℝ → Kernel U, UniformSmooth M ∧
      ∀ ε ∈ Icc (0:ℝ) 1, ProductKernel (K ε) (L ε) (M ε) := by
  obtain ⟨M,hM⟩ := product_family hp hr hx hy hyU hk hl hlp
  exact ⟨M,uniformly_smooth_of_rapid (rapid_product hp hr hx hy he)
    (fun ε hε => (hM ε hε).2),fun ε hε => (hM ε hε).1⟩

open Bookkeeping

/-- Phase-local version of the uniform estimates. No openness is needed
because derivatives are taken in the ambient space. -/
def Estimates (S : Set (Phase n)) (m : ℝ) (P : ℝ → Sym n) : Prop :=
  (∀ ε ∈ Icc (0:ℝ) 1, ContDiff ℝ ∞ (P ε)) ∧
  ∀ α β : MI n, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∈ S,
    ‖mixed α β (P ε) z‖ ≤ C * rho z.2 ^ (m - degree β)

variable {S : Set (Phase n)}

theorem Bounds.estimates (hp : Bounds m g P) (S : Set (Phase n)) : Estimates S m P := by
  refine ⟨fun ε hε => by simpa [contDiffOn_univ] using (hp.1 ε hε).2.1,?_⟩
  intro α β
  obtain ⟨C,hC,h⟩ := hp.2.1 α β
  exact ⟨C,hC,fun ε hε z _ => h ε hε z⟩

theorem Estimates.glue (hp : Estimates S m P) (hq : Estimates Sᶜ m P) : Bounds m 0 P := by
  have all (α β : MI n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ z : Phase n,
      ‖mixed α β (P ε) z‖ ≤ C * rho z.2 ^ (m - degree β) := by
    obtain ⟨A,hA,ha⟩ := hp.2 α β
    obtain ⟨B,hB,hb⟩ := hq.2 α β
    refine ⟨max A B,le_max_of_le_left hA,fun ε hε z => ?_⟩
    have hn := Real.rpow_nonneg (rho_pos z.2).le (m - degree β)
    by_cases hz : z ∈ S
    · exact (ha ε hε z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
    · exact (hb ε hε z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)
  have hu (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) : UniformSymbol univ m (P ε) := by
    refine ⟨isOpen_univ,(hp.1 ε hε).contDiffOn,fun α β => ?_⟩
    obtain ⟨C,hC,h⟩ := all α β
    exact ⟨C,hC,fun x _ ξ => h ε hε (x,ξ)⟩
  exact ⟨hu,all,fun ε hε => by simpa using hu ε ⟨hε.1.le,hε.2⟩⟩

theorem Estimates.finite (hp : Estimates S m P) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∈ S, Bound N C m (P ε) z := by
  choose A hA h using hp.2
  let F := indices n (N+1) ×ˢ indices n (N+1)
  let f := fun t : MI n × MI n => A t.1 t.2
  refine ⟨∑ t ∈ F, f t,Finset.sum_nonneg (fun _ _ => hA _ _),?_⟩
  intro ε hε z hz α β hα
  apply (h α β ε hε z hz).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (rho_pos _).le _)
  exact Finset.single_le_sum (f := f) (fun _ _ => hA _ _)
    (show (α,β) ∈ F from Finset.mem_product.mpr
      ⟨index_mem.mpr (by dsimp; omega),index_mem.mpr (by dsimp; omega)⟩)

theorem Estimates.of_finite (hs : ∀ ε ∈ Icc (0:ℝ) 1, ContDiff ℝ ∞ (P ε))
    (hb : ∀ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∈ S, Bound N C m (P ε) z) :
    Estimates S m P := by
  refine ⟨hs,fun α β => ?_⟩
  obtain ⟨C,hC,h⟩ := hb (degree α + degree β)
  exact ⟨C,hC,fun ε hε z hz => h ε hε z hz α β le_rfl⟩

theorem Estimates.diff (hp : Estimates S m P) (α β : MI n) :
    Estimates S (m-degree β) (fun ε => mixed α β (P ε)) := by
  apply Estimates.of_finite (fun ε hε => mixed_smooth (hp.1 ε hε) _ _)
  intro N
  obtain ⟨C,hC,h⟩ := hp.finite (N + degree α + degree β)
  exact ⟨C,hC,fun ε hε z hz => C01_02.derivative_bounds isOpen_univ (mem_univ _)
    (hp.1 ε hε).contDiffOn α β N (h ε hε z hz)⟩

theorem Estimates.mul (hp : Estimates S m P) (hr : Estimates S l R) :
    Estimates S (m+l) (fun ε => P ε * R ε) := by
  apply Estimates.of_finite (fun ε hε => (hp.1 ε hε).mul (hr.1 ε hε))
  intro N
  obtain ⟨A,hA,ha⟩ := hp.finite N
  obtain ⟨B,hB,hb⟩ := hr.finite N
  obtain ⟨C,hC,h⟩ := C01_02.product_bounds N A B hA hB
  exact ⟨C,hC,fun ε hε z hz => h isOpen_univ (mem_univ _) (hp.1 ε hε).contDiffOn
    (hr.1 ε hε).contDiffOn (ha ε hε z hz) (hb ε hε z hz)⟩

theorem Estimates.sum {ι : Type} {F : ι → ℝ → Sym n} (t : Finset ι)
    (h : ∀ i, Estimates S m (F i)) : Estimates S m (fun ε => ∑ i ∈ t, F i ε) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun _ _ => contDiff_const,fun α β => ⟨0,le_rfl,fun _ _ z _ => ?_⟩⟩
    rw [CommutatorSymbols.Scaled.mixed_zero (a := 0) (z := z) (EventuallyEq.refl _ _) α β]
    simp
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨fun ε hε => ((h i).1 ε hε).add (ih.1 ε hε),fun α β => ?_⟩
    obtain ⟨A,hA,ha⟩ := (h i).2 α β
    obtain ⟨B,hB,hb⟩ := ih.2 α β
    refine ⟨A+B,add_nonneg hA hB,fun ε hε z hz => ?_⟩
    rw [mixed_sum ((h i).1 ε hε) (ih.1 ε hε),Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (ha ε hε z hz) (hb ε hε z hz))

theorem Estimates.scale (hp : Estimates S m P) (c : ℂ) :
    Estimates S m (fun ε z => c * P ε z) := by
  refine ⟨fun ε hε => contDiff_const.mul (hp.1 ε hε),fun α β => ?_⟩
  obtain ⟨A,hA,ha⟩ := hp.2 α β
  refine ⟨‖c‖*A,by positivity,fun ε hε z hz => ?_⟩
  have he (ds : List (Phase n)) :
      partials ds (fun w => c * P ε w) = fun w => c * partials ds (P ε) w := by
    induction ds with
    | nil => rfl
    | cons v ds ih =>
      funext w
      have hd := (smooth_partials isOpen_univ (hp.1 ε hε).contDiffOn ds).contDiffAt
        (univ_mem (f := 𝓝 w))
      change fderiv ℝ (partials ds (fun w => c * P ε w)) w v = _
      rw [ih,fderiv_const_mul (hd.differentiableAt (by simp))]
      rfl
  unfold mixed
  rw [he,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha ε hε z hz) (norm_nonneg _)

/-- For either ordering of the rapid factor it suffices to estimate the
products of the two differentiated symbols at each index. -/
theorem estimate_expansion (N : ℕ) (s : ℝ)
    (h : ∀ α : MI n, Estimates S s (fun ε => mixed 0 α (P ε) * mixed α 0 (R ε))) :
    Estimates S s (fun ε => expansion (P ε) (R ε) N) := by
  let F := fun α : MI n => fun ε => mixed 0 α (P ε) * mixed α 0 (R ε)
  let c := fun α : MI n => (-Complex.I) ^ degree α / ∏ i, (Nat.factorial (α i) : ℂ)
  have he : (fun ε => expansion (P ε) (R ε) N) =
      fun ε => ∑ α ∈ indices n N, (fun z => c α * F α ε z) := by
    funext ε z
    rw [Finset.sum_apply]
    unfold expansion
    apply Finset.sum_congr rfl
    intro α _
    simp only [F,c,Pi.mul_apply,div_eq_mul_inv]
    ring
  rw [he]
  exact Estimates.sum _ (fun α => (h α).scale (c α))

theorem expansion_on (hr : Bounds l j R) (hps : ∀ t : ℝ, Estimates S t P)
    (N : ℕ) (s : ℝ) : Estimates S s (fun ε => expansion (P ε) (R ε) N) := by
  apply estimate_expansion
  intro α
  have h := ((hps (s - (l-degree (0 : MI n)) + degree α)).diff 0 α).mul
    ((hr.estimates S).diff α 0)
  rw [add_sub_cancel_right,sub_add_cancel] at h
  exact h

theorem expansion_on_right (hp : Bounds m g P) (hrs : ∀ t : ℝ, Estimates S t R)
    (N : ℕ) (s : ℝ) : Estimates S s (fun ε => expansion (P ε) (R ε) N) := by
  apply estimate_expansion
  intro α
  have h := ((hp.estimates S).diff 0 α).mul
    ((hrs (s - (m-degree α) + degree (0 : MI n))).diff α 0)
  rw [add_sub_cancel_right,add_sub_cancel] at h
  exact h

theorem separated_expansion (hp : Bounds m g P) (hr : Bounds l j R)
    (hps : ∀ s : ℝ, Estimates S s P) (hrs : ∀ s : ℝ, Estimates Sᶜ s R)
    (N : ℕ) (s : ℝ) : Bounds s 0 (fun ε => expansion (P ε) (R ε) N) :=
  Estimates.glue (expansion_on hr hps N s) (expansion_on_right hp hrs N s)

theorem separated_products (hp : Bounds m g P) (hr : Bounds l j R)
    (hx : Based X P) (hy : Based Y R) (hxU : X ⊆ U) (hyU : Y ⊆ U)
    (hk : ∀ ε ∈ Icc (0:ℝ) 1, IsAmplitudeKernel (left (P ε)) (K ε))
    (hl : ∀ ε ∈ Icc (0:ℝ) 1, IsAmplitudeKernel (left (R ε)) (L ε))
    (hkp : ∀ ε ∈ Icc (0:ℝ) 1, IsProperPsi m (K ε))
    (hlp : ∀ ε ∈ Icc (0:ℝ) 1, IsProperPsi l (L ε))
    (hps : ∀ s : ℝ, Estimates S s P) (hrs : ∀ s : ℝ, Estimates Sᶜ s R) :
    ∃ A B : ℝ → Kernel U, UniformSmooth A ∧ UniformSmooth B ∧
      ∀ ε ∈ Icc (0:ℝ) 1, ProductKernel (K ε) (L ε) (A ε) ∧ ProductKernel (L ε) (K ε) (B ε) := by
  obtain ⟨A,ha,ea⟩ := smoothing_product hp hr hx hy hyU hk hl hlp
    (separated_expansion hp hr hps hrs)
  obtain ⟨B,hb,eb⟩ := smoothing_product hr hp hy hx hxU hl hk hkp
    (separated_expansion hr hp hrs (by simpa using hps))
  exact ⟨A,B,ha,hb,fun ε hε => ⟨ea ε hε,eb ε hε⟩⟩

theorem cutoff_rapid {a : ℝ → Phase n → ℝ} (hp : Bounds m g P)
    (herr : ∀ N : ℕ, 0 < N → Bounds (m-N) g (fun ε z => P ε z - a ε z))
    (hz : ∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∈ S, a ε =ᶠ[𝓝 z] fun _ => 0) (l : ℝ) :
    Estimates S l P := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (m-l) 0)
  have hn : 0 < N := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hN)
  have h := (herr N hn).weaken (l := l) (by linarith [le_max_left (m-l) 0])
  refine ⟨(hp.estimates S).1,fun α β => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.2.1 α β
  refine ⟨C,hC,fun ε hε z hzs => ?_⟩
  have he : P ε =ᶠ[𝓝 z] (fun w => P ε w - (a ε w : ℂ)) := by
    filter_upwards [hz ε hε z hzs] with w hw
    simp [hw]
  have eq (ds : List (Phase n)) :
      partials ds (P ε) =ᶠ[𝓝 z] partials ds (fun w => P ε w - (a ε w : ℂ)) := by
    induction ds with
    | nil => exact he
    | cons v ds ih =>
      filter_upwards [ih.fderiv (𝕜 := ℝ)] with w hw
      exact congrArg (fun L : Phase n →L[ℝ] ℂ => L v) hw
  unfold mixed
  rw [(eq _).self_of_nhds]
  exact hb ε hε z

/-- The portion of the family calculus needed before taking products.
The exact symbol has a compact base and is uniformly rapid outside G. -/
def Full (m g : ℝ) (G : Set (Phase n)) (T : ℝ → Kernel U) (P : ℝ → Sym n) : Prop :=
  (∃ X ⊆ (U : Set _), Based X P) ∧ Bounds m g P ∧
  (∀ s : ℝ, Estimates Gᶜ s P) ∧
  (∃ C ⊆ (U : Set _), IsCompact C ∧ ∀ ε ∈ Icc (0:ℝ) 1,
    kernelSupport (T ε) ⊆ C ×ˢ C ∧ kernelMicrosupport (T ε) ⊆ G) ∧
  (∀ ε ∈ Ioc (0:ℝ) 1, IsProperPsi (m-g) (T ε)) ∧
  ∀ ε ∈ Icc (0:ℝ) 1, IsProperPsi m (T ε) ∧ IsAmplitudeKernel (left (P ε)) (T ε)

def Initial (m g : ℝ) (G : Set (Phase n)) (T : ℝ → Kernel U)
    (a : ℝ → Phase n → ℝ) : Prop :=
  ∃ P, Full m g G T P ∧ ∀ N : ℕ, 0 < N → Bounds (m-N) g (fun ε z => P ε z - a ε z)

theorem initial_of_fixed {ρ ψ : TestSpace U} {G : Set (Phase n)}
    {χ : Phase n → ℂ} {μ : E n → ℝ} {H : ℝ → Kernel U}
    (ha : CommutatorSymbols.Family m g a)
    (hK : Preliminary μ χ m g G a K H)
    (hc : FixedCut ρ ψ a K) (hψ : ∀ x ∈ tsupport ρ, ∀ᶠ y in 𝓝 x, ψ y = 1)
    (hz : ∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∈ Gᶜ, a ε =ᶠ[𝓝 z] fun _ => 0) :
    Initial m g G K a := by
  obtain ⟨p,hb,hp,he,hr⟩ := full_symbol_of_fixed_cut ha hc hψ
  refine ⟨p,⟨⟨_,ρ.tsupport_subset,hb⟩,hp,cutoff_rapid hp hr hz,?_,?_,?_⟩,hr⟩
  · refine ⟨tsupport ρ ∪ tsupport ψ,union_subset ρ.tsupport_subset ψ.tsupport_subset,
      ρ.hasCompactSupport.union ψ.hasCompactSupport,fun ε hε =>
      ⟨(hc ε hε).2.1.trans (prod_mono subset_union_left subset_union_right),(hK ε hε).2.1⟩⟩
  · intro ε hε
    exact ((hK ε ⟨hε.1.le,hε.2⟩).2.2.2.2 _ (.inr ⟨hε.1,rfl⟩)).1
  · exact fun ε hε => ⟨((hK ε hε).2.2.2.2 _ (.inl rfl)).1,he ε hε⟩

theorem Full.smooth_with {G : Set (Phase n)} (hk : Full m g G K P)
    (hr : Bounds l j R) (hy : Based Y R) (hyU : Y ⊆ U)
    (hl : ∀ ε ∈ Icc (0:ℝ) 1, IsAmplitudeKernel (left (R ε)) (L ε))
    (hlp : ∀ ε ∈ Icc (0:ℝ) 1, IsProperPsi l (L ε))
    (hrs : ∀ s : ℝ, Estimates G s R) :
    ∃ A B : ℝ → Kernel U, UniformSmooth A ∧ UniformSmooth B ∧
      ∀ ε ∈ Icc (0:ℝ) 1, ProductKernel (L ε) (K ε) (A ε) ∧ ProductKernel (K ε) (L ε) (B ε) := by
  obtain ⟨⟨X,hX,hx⟩,hp,hps,_,_,ha⟩ := hk
  exact separated_products hr hp hy hx hyU hX hl (fun ε hε => (ha ε hε).2) hlp
    (fun ε hε => (ha ε hε).1) hrs hps

end UniformProducts
theorem initial_families {μ : E n → ℝ} (hμ : Density U μ)
    (hf : HamiltonFlowBox U q W V F) (huv : u ≤ v)
    (h : Symbols q c W V I F u v y s N k L a b d e) :
    let G := W ∩ F ⁻¹' (Icc k.left k.right ×ˢ tsupport k.side)
    let J := W ∩ F ⁻¹' (tsupport (deriv k.inc) ×ˢ tsupport k.side)
    ∃ (T H B Bs D Ds Err : ℝ → Kernel U),
      Initial (2*s) (2*N) G T a ∧ Initial s N G B b ∧
      Initial s N G D d ∧ Initial (2*s) (2*N) J Err e ∧
      (∃ ψ : TestSpace U, ∀ ε ∈ Icc (0:ℝ) 1,
        IsAmplitudeKernel (fun z => (b ε (z.1,z.2.2) : ℂ) * ψ z.2.1) (B ε)) ∧
      ∀ ε ∈ Icc (0:ℝ) 1, StarKernel μ (T ε) (H ε) ∧ StarKernel μ (B ε) (Bs ε) ∧
        StarKernel μ (D ε) (Ds ε) ∧ ProperlySupported (symmetrize (T ε) (H ε)) ∧
        StarKernel μ (symmetrize (T ε) (H ε)) (symmetrize (T ε) (H ε)) := by
  obtain ⟨ρ,ψ,χ,T,H,B,Bs,D,Ds,Err,Es,_,ht,hb,hd,he,hψ,ct,cb,cd,ce,hs⟩ :=
    preliminary_operators hμ hf huv h
  obtain ⟨hk,_,fa,fb,fd,fe,_⟩ := id h
  let G := W ∩ F ⁻¹' (Icc k.left k.right ×ˢ tsupport k.side)
  let J := W ∩ F ⁻¹' (tsupport (deriv k.inc) ×ˢ tsupport k.side)
  have outside (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) (z : Phase n) (hz : z ∈ Gᶜ) :
      ∀ᶠ w in 𝓝 z, a ε w = 0 ∧ b ε w = 0 ∧ d ε w = 0 ∧ e ε w = 0 := by
    apply Filter.Eventually.mono ((Data.mk W F q c k s L N).inactive hf hk
      (z := z) (fun hw => hz ⟨hw.1,hw.2.1⟩))
    exact fun _ hw => vanishing h hε hw
  have incoming (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) (z : Phase n) (hz : z ∈ Jᶜ) :
      e ε =ᶠ[𝓝 z] fun _ => 0 := by
    by_cases hw : z ∈ W
    · have hc := hf.2.2.2.1.continuousOn.continuousAt (hf.1.1.mem_nhds hw)
      have hnot : F z ∉ tsupport (deriv k.inc) ×ˢ tsupport k.side :=
        fun hh => hz ⟨hw,hh⟩
      filter_upwards [hc.preimage_mem_nhds
        (((isClosed_tsupport _).prod (isClosed_tsupport _)).isOpen_compl.mem_nhds hnot)]
        with w hw'
      exact incoming_vanish h hε w (fun ha => hw' ha.2)
    · exact (outside ε hε z (fun hm => hw hm.1)).mono fun _ hm => hm.2.2.2
  exact ⟨T,H,B,Bs,D,Ds,Err,
    initial_of_fixed fa ht ct hψ (fun ε hε z hz => (outside ε hε z hz).mono fun _ hw => hw.1),
    initial_of_fixed fb hb cb hψ (fun ε hε z hz => (outside ε hε z hz).mono fun _ hw => hw.2.1),
    initial_of_fixed fd hd cd hψ (fun ε hε z hz => (outside ε hε z hz).mono fun _ hw => hw.2.2.1),
    initial_of_fixed fe he ce hψ incoming,
    ⟨ψ,fun ε hε => (cb ε hε).2.2⟩,
    fun ε hε => ⟨(ht ε hε).2.2.1,(hb ε hε).2.2.1,(hd ε hε).2.2.1,hs ε hε⟩⟩


section Localization
open private mixed_sub from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01
open KernelLimit ProperAction
open CompactComposition hiding Family
open P102.U4 (smoothCutoffProduct testToSmooth)
open private pair_ext pair_apply pair_times from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
variable {m l : ℝ} {X Y C : Set (E n)} {P K : Kernel U} {r p : Sym n}

def times (χ u : TestSpace U) : TestSpace U := smoothCutoffProduct χ (testToSmooth ℂ u)

def CutSymbol (m : ℝ) (P : Kernel U) (χ : TestSpace U) (r : Sym n) : Prop :=
  UniformSymbol univ m r ∧ CompactComposition.Base (tsupport χ) r ∧
    ∀ u v, kernelAction P u (times χ v) = testPairing (Op r u) v

theorem cut_symbol_exists (hp : IsProperPsi m P) (χ : TestSpace U) :
    ∃ r, CutSymbol m P χ r := by
  obtain ⟨ψ,_,he,r,hr,hb,ha⟩ := (ProperAction.localization hp).1 χ
  have hf := singleton_family χ.hasCompactSupport hb hr
  refine ⟨r,family_uniform hf (mem_singleton _),hb,fun u v => ?_⟩
  let up : TestSpace (n := n) ⊤ := ⟨u,u.contDiff,u.hasCompactSupport,subset_univ _⟩
  let vp : TestSpace (n := n) ⊤ := ⟨v,v.contDiff,v.hasCompactSupport,subset_univ _⟩
  exact (he u v).trans (ha up vp)

def opTest (p : Sym n) (hp : UniformSymbol univ m p)
    (hx : IsCompact X) (hxU : X ⊆ U) (hb : CompactComposition.Base X p)
    (u : TestSpace U) : TestSpace U := by
  let u' : TestSpace (n := n) ⊤ := ⟨u,u.contDiff,u.hasCompactSupport,subset_univ _⟩
  have hsub : tsupport (Op p u) ⊆ X := by
    apply closure_minimal _ hx.isClosed
    intro x hn
    by_contra h
    apply hn
    simp [Op,inverseFourier,hb x h]
  exact ⟨Op p u,smooth_op (uniform_univ hp) u',
    hx.of_isClosed_subset (isClosed_tsupport _) hsub,hsub.trans hxU⟩

theorem cut_output {χ : TestSpace U} (hc : CutSymbol m P χ r)
    {A T} (ha : Acts (kernelAction P) A T) (u : TestSpace U) :
    ⇑(times χ (T u)) = Op r u := by
  let f := opTest r hc.1 χ.hasCompactSupport χ.tsupport_subset hc.2.1 u
  suffices times χ (T u) = f by rw [this]; rfl
  apply pair_ext
  intro v
  rw [pair_apply,pair_apply]
  change testPairing _ v = testPairing (Op r u) v
  rw [← hc.2.2,ha.1]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  change T u x * χ x * v x = T u x * (v x * χ x)
  ring

theorem cut_product_right {χ : TestSpace U} (hc : CutSymbol m P χ r)
    (hχ : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, χ y = 1)
    (hp : IsProperPsi m P) (hk : kernelSupport K ⊆ C ×ˢ C)
    (hx : IsCompact X) (hb : CompactComposition.Base X p) (hu : UniformSymbol univ l p)
    (he : IsAmplitudeKernel (left p) K) {M : Kernel U}
    (hm : IsAmplitudeKernel (left (composeSymbol p r)) M)
    (hs : IsSymbol U (l+m) (composeSymbol p r)) : ProductKernel K P M := by
  obtain ⟨A,_,T,_,ha,_⟩ := ProperAction.actions hp
  refine ⟨A,T,ha,fun u v => ?_⟩
  have eq : kernelAction K (T u) v = kernelAction K (times χ (T u)) v := by
    unfold kernelAction
    rw [← sub_eq_zero,← map_sub]
    apply ProperAction.vanish
    intro z hz
    filter_upwards [continuous_snd.continuousAt.eventually (hχ _ (hk hz).2)] with w hw
    change v w.1 * T u w.2 - v w.1 * (T u w.2 * χ w.2) = 0
    simp [hw]
  rw [eq,agreement hs hm,agreement (chart_symbol hu) he]
  have hact := (exactComposition hx χ.hasCompactSupport hb hc.2.1
    (uniform_univ hu) (uniform_univ hc.1)).2.2 u
  unfold Op at hact ⊢
  rw [cut_output hc ha]
  exact congrArg (fun f => testPairing f v) (funext hact).symm

theorem cut_product_left {χ : TestSpace U} (hc : CutSymbol m P χ r)
    (hχ : ∀ z ∈ kernelSupport P, z.2 ∈ X → ∀ᶠ y in 𝓝 z.1, χ y = 1)
    (hk : IsProperPsi l K)
    (hx : IsCompact X) (hxU : X ⊆ U) (hb : CompactComposition.Base X p)
    (hu : UniformSymbol univ l p) (he : IsAmplitudeKernel (left p) K) {M : Kernel U}
    (hm : IsAmplitudeKernel (left (composeSymbol r p)) M)
    (hs : IsSymbol U (m+l) (composeSymbol r p)) : ProductKernel P K M := by
  obtain ⟨A,_,T,_,ha,_⟩ := ProperAction.actions hk
  refine ⟨A,T,ha,fun u v => ?_⟩
  have ht : ⇑(T u) = Op p u := by
    suffices T u = opTest p hu hx hxU hb u by rw [this]; rfl
    apply pair_ext
    intro w
    rw [pair_apply,pair_apply,← ha.1,agreement (chart_symbol hu) he]
    rfl
  have eq : kernelAction P (T u) v = kernelAction P (T u) (times χ v) := by
    unfold kernelAction
    rw [← sub_eq_zero,← map_sub]
    apply ProperAction.vanish
    intro z hz
    by_cases hy : z.2 ∈ X
    · filter_upwards [continuous_fst.continuousAt.eventually (hχ z hz hy)] with w hw
      change v w.1 * T u w.2 - v w.1 * χ w.1 * T u w.2 = 0
      simp [hw]
    · filter_upwards [(hx.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hy] with w hw
      change v w.1 * T u w.2 - v w.1 * χ w.1 * T u w.2 = 0
      simp [ht,Op,inverseFourier,hb w.2 hw]
  rw [eq,hc.2.2,agreement hs hm]
  have hact := (exactComposition χ.hasCompactSupport hx hc.2.1 hb
    (uniform_univ hc.1) (uniform_univ hu)).2.2 u
  change testPairing _ v = testPairing
    (fun x => inverseFourier (fun ξ => r (x,ξ) * fourier (T u) ξ) x) v
  rw [ht]
  exact congrArg (fun f => testPairing f v) (funext hact).symm

theorem cut_symbol_difference {χ : TestSpace U} (hc : CutSymbol m P χ r)
    {D O : Opens (E n)} (hp : HasLocalLeftSymbol D l P p) (ho : O ≤ D)
    (hχ : ∀ x ∈ O, χ x = 1) :
    Smoothing O (r-p) := by
  obtain ⟨J,⟨hu,hr⟩,ha,A,hA,k,hk,he⟩ := hp
  have hsub : (O : Set (E n)) ⊆ (D : Set (E n)) := ho
  have hpu : IsSymbol O l p := ⟨O.isOpen,
    ha.2.1.mono (prod_mono hsub (Subset.refl _)),
    fun _ h => ha.2.2 _ (h.trans hsub)⟩
  have hru := chart_symbol (U := O) hc.1
  obtain ⟨B,hB,_⟩ := distributionLimit (U := O) (leftAmplitude hru)
  obtain ⟨F,hF,_⟩ := distributionLimit (U := O) (leftAmplitude hpu)
  have hko : ContDiffOn ℝ ∞ k (kernelDomain O : Set _) := hk.mono (prod_mono hsub hsub)
  obtain ⟨S,hS⟩ := smooth_distribution hko
  have eq : B - F = S := by
    apply Adjoint.kernel_ext
    intro u v
    let extend (w : TestSpace O) : TestSpace U :=
      ⟨w,w.contDiff,w.hasCompactSupport,w.tsupport_subset.trans (hsub.trans (show (D : Set (E n)) ⊆ (U : Set (E n)) from hu))⟩
    let inside (w : TestSpace O) : TestSpace D :=
      ⟨w,w.contDiff,w.hasCompactSupport,w.tsupport_subset.trans hsub⟩
    have hv : times χ (extend v) = extend v := by
      apply TestFunction.ext
      intro x
      change v x * χ x = v x
      by_cases hx : x ∈ tsupport v
      · rw [hχ x (v.tsupport_subset hx),mul_one]
      · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]
    have hb : kernelAction B u v = kernelAction J (inside u) (inside v) := by
      rw [agreement hru hB]
      have h := hc.2.2 (extend u) (extend v)
      rw [hv] at h
      exact h.symm.trans (hr (kernelTensor (inside v) (inside u)))
    have hf : kernelAction F u v = kernelAction A (inside u) (inside v) := by
      rw [agreement hpu hF,agreement ha hA]
      rfl
    change kernelAction B u v - kernelAction F u v = S _
    rw [hb,hf,hS]
    exact he (kernelTensor (inside v) (inside u))
  have hz : IsSmoothingKernel (0 : Kernel O) :=
    ⟨fun _ => 0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩
  exact uniqueSymbol (K := B) (L := F) ⟨hru,B,hB,by simpa using hz⟩ ⟨hpu,F,hF,by simpa using hz⟩
    (by rw [eq]; exact ⟨k,hko,hS⟩)

/-- A cone given by rays through a compact set of unit covectors. -/
def CompactRays (U : Opens (E n)) (G : Set (Phase n)) : Prop :=
  ∃ D ⊆ G, IsCompact D ∧ (∀ z ∈ D, z.1 ∈ U ∧ ‖z.2‖ = 1) ∧
    ∀ z ∈ G, ∃ w ∈ D, ∃ t : ℝ, 0 < t ∧ z = (w.1,t • w.2)

theorem box_rays (hf : HamiltonFlowBox U q W V F)
    {C : Set (Box n)} (hc : IsCompact C) (hs : C ⊆ V) :
    CompactRays U (W ∩ F ⁻¹' C) := by
  obtain ⟨⟨_,hu,_⟩,_,_,_,_,_,_,G,hg,hv,hf'⟩ := hf
  refine ⟨G '' C,?_,hc.image_of_continuousOn (hg.continuousOn.mono hs),?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨(hv w (hs hw)).1,show F (G w) ∈ C by rw [(hv w (hs hw)).2.2];exact hw⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨(hu (hv w (hs hw)).1).1,(hv w (hs hw)).2.1⟩
  · intro z hz
    have hn : z.2 ≠ 0 := (hu hz.1).2
    refine ⟨cosphereProjection z,⟨_,hz.2,hf' z hz.1⟩,‖z.2‖,norm_pos_iff.mpr hn,?_⟩
    simp [cosphereProjection,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]

theorem local_ray_estimate {χ : TestSpace U} (hc : CutSymbol m P χ r)
    {z : Phase n} (hz : KernelRapidAt P z) (hχ : ∀ᶠ x in 𝓝 z.1, χ x = 1)
    (s : ℝ) (α β : MI n) :
    ∃ D ∈ 𝓝 z, ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ D, ‖w.2‖ = 1 → ∀ t : ℝ, 0 < t →
      ‖mixed α β r (w.1,t • w.2)‖ ≤ M * rho (t • w.2) ^ (s - (∑ i, β i : ℕ)) := by
  obtain ⟨A,l,b,H,hb,zh,_,ho,hr⟩ := hz
  obtain ⟨O,hO,hopen,zo⟩ := mem_nhds_iff.mp
    (inter_mem (A.isOpen.mem_nhds (ho.2 z zh).1) hχ)
  let D : Opens (E n) := ⟨O,hopen⟩
  have hsub : D ≤ A := fun _ hx => (hO hx).1
  have hd := cut_symbol_difference hc hb hsub (fun x hx => (hO hx).2)
  obtain ⟨B,hB,T,hT,hbt⟩ := mem_nhds_prod_iff.mp (ho.1.mem_nhds zh)
  obtain ⟨X,hx,hX,hxc⟩ := local_compact_nhds (inter_mem hB (hopen.mem_nhds zo))
  obtain ⟨Y,hy,hY,hyc⟩ := local_compact_nhds hT
  let Z := Y ∩ {v : E n | ‖v‖ = 1}
  have hzc : IsClosed Z := hyc.isClosed.inter (isClosed_eq continuous_norm continuous_const)
  have hXD : X ⊆ (D : Set (E n)) := hX.trans inter_subset_right
  have hXZ : X ×ˢ Z ⊆ H := (prod_mono (hX.trans inter_subset_left)
    (show Z ⊆ T from inter_subset_left.trans hY)).trans hbt
  obtain ⟨M,hM,h1⟩ := hr (min s (-1)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
    X Z hxc hzc (fun _ hx => hx.2) hXZ α β
  obtain ⟨N,hN,h2⟩ := (hd s).2.2 X hXD hxc α β
  refine ⟨X ×ˢ Y,prod_mem_nhds hx hy,N+M,add_nonneg hN hM,?_⟩
  intro w hw hw1 t ht
  have hu := (hc.1.2.1.mono (prod_mono (subset_univ (D : Set (E n))) (Subset.refl _)))
  have hb' := hb.choose_spec.2.1.2.1.mono
    (prod_mono (show (D : Set (E n)) ⊆ (A : Set (E n)) from hsub) (Subset.refl _))
  have hdiff := h2 w.1 hw.1 (t • w.2)
  unfold mixed at hdiff
  rw [mixed_sub hopen hu hb' _ (show (w.1,t • w.2) ∈ _ from ⟨hXD hw.1,trivial⟩),
    Pi.sub_apply] at hdiff
  rw [add_mul]
  apply (norm_le_norm_sub_add _ _).trans
  refine add_le_add hdiff ((h1 w.1 hw.1 w.2 ⟨hw.2,hw1⟩ t ht).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (Real.one_le_sqrt.mpr (by simp)) (sub_le_sub (min_le_left _ _) le_rfl)) hM

theorem cut_symbol_rapid {χ : TestSpace U} (hc : CutSymbol m P χ r)
    {G D : Set (Phase n)} (hD : IsCompact D) (hDG : D ⊆ G)
    (hd : ∀ z ∈ D, z.1 ∈ U ∧ ‖z.2‖ = 1)
    (hray : ∀ z ∈ G, ∃ w ∈ D, ∃ t : ℝ, 0 < t ∧ z = (w.1,t • w.2))
    (hχ : ∀ z ∈ D, ∀ᶠ x in 𝓝 z.1, χ x = 1)
    (hdis : Disjoint (kernelMicrosupport P) G) (s : ℝ) :
    Estimates G s (fun _ => r) := by
  refine ⟨fun _ _ => by simpa [contDiffOn_univ] using hc.1.2.1,fun α β => ?_⟩
  have hr (z : Phase n) (hz : z ∈ D) : KernelRapidAt P z := by
    by_contra hn
    have hne : z.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [(hd z hz).2];exact one_ne_zero)
    exact Set.disjoint_left.mp hdis ⟨(hd z hz).1,hne,hn⟩ (hDG hz)
  choose A hA M hM hbound using fun z hz =>
    local_ray_estimate hc (hr z hz) (hχ z hz) s α β
  obtain ⟨t,ht⟩ := hD.elim_nhds_subcover' A hA
  refine ⟨∑ x ∈ t, M x.val x.property,Finset.sum_nonneg (fun x _ => hM _ _),?_⟩
  intro ε _ z hz
  obtain ⟨w,hw,u,hu,rfl⟩ := hray z hz
  obtain ⟨i,hi,hwi⟩ := mem_iUnion₂.mp (ht hw)
  apply (hbound i.val i.property w hwi (hd _ hw).2 u hu).trans
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun x : D => M x.val x.property) (fun _ _ => hM _ _) hi)
    (Real.rpow_nonneg (rho_pos _).le _)

theorem both_cutoffs (hp : IsProperPsi m P)
    (hx : IsCompact X) (hxU : X ⊆ U)
    (hc : IsCompact C) (hcU : C ⊆ U)
    {D : Set (Phase n)} (hd : IsCompact D) (hdU : ∀ z ∈ D, z.1 ∈ U) :
    ∃ χ : TestSpace U, (∀ z ∈ D, ∀ᶠ x in 𝓝 z.1, χ x = 1) ∧
      (∀ x ∈ C, ∀ᶠ y in 𝓝 x, χ y = 1) ∧
      ∀ z ∈ kernelSupport P, z.2 ∈ X → ∀ᶠ y in 𝓝 z.1, χ y = 1 := by
  have hproj := (hp.2 X hxU hx).2.image continuous_fst
  have h1 : Prod.fst '' D ⊆ (U : Set (E n)) := by
    rintro _ ⟨z,hz,rfl⟩
    exact hdU z hz
  have h2 : Prod.fst '' (kernelSupport P ∩ Prod.snd ⁻¹' X) ⊆ (U : Set (E n)) := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz.1.1.1
  obtain ⟨χ,hχ⟩ := compact_cutoff ((hd.image continuous_fst).union (hc.union hproj))
    (union_subset h1 (union_subset hcU h2))
  exact ⟨χ,fun z hz => hχ _ (.inl ⟨z,hz,rfl⟩),fun x h => hχ _ (.inr (.inl h)),
    fun z hz h => hχ _ (.inr (.inr ⟨z,⟨hz,h⟩,rfl⟩))⟩

theorem Full.order {G : Set (Phase n)} {T : ℝ → Kernel U} {a : ℝ → Sym n} {g : ℝ}
    (h : Full l g G T a) (hg : CompactRays U G) : Order l g G T a := by
  obtain ⟨⟨X,hxU,hx⟩,ha,he,hs,hgain,ht⟩ := h
  refine ⟨ha,⟨hs,?_⟩,hgain,ht⟩
  obtain ⟨C,hcU,hc,hs⟩ := hs
  obtain ⟨D,hDG,hd,hdU,hray⟩ := hg
  intro P m hp hdis
  obtain ⟨χ,hχ,hχC,hχX⟩ := both_cutoffs hp hx.1 hxU hc hcU hd (fun z hz => (hdU z hz).1)
  obtain ⟨r,hr⟩ := cut_symbol_exists hp χ
  have hb : Bounds m 0 (fun _ => r) := by
    refine ⟨fun _ _ => hr.1,fun α β => ?_,fun _ _ => by simpa using hr.1⟩
    obtain ⟨M,hM,hb⟩ := hr.1.2.2 α β
    exact ⟨M,hM,fun _ _ z => hb _ trivial z.2⟩
  have hy : Based (tsupport χ) (fun _ => r) :=
    ⟨χ.hasCompactSupport,fun _ _ => hr.2.1⟩
  have hrap := cut_symbol_rapid hr hd hDG hdU hray hχ hdis
  have hleft := rapid_product hb ha hy hx (separated_expansion hb ha hrap he)
  have hright := rapid_product ha hb hx hy
    (separated_expansion ha hb he (by simpa using hrap))
  have hl (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) :=
    chart_symbol (U := U) ((hleft (m+l)).1 ε hε)
  have hr' (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) :=
    chart_symbol (U := U) ((hright (l+m)).1 ε hε)
  choose! A hA using fun ε hε =>
    (distributionLimit (U := U) (leftAmplitude (hl ε hε))).exists
  choose! B hB using fun ε hε =>
    (distributionLimit (U := U) (leftAmplitude (hr' ε hε))).exists
  refine ⟨A,B,uniformly_smooth_of_rapid hleft hA,uniformly_smooth_of_rapid hright hB,?_⟩
  intro ε hε
  exact ⟨cut_product_left hr hχX (ht ε hε).1 hx.1 hxU (hx.2 ε hε) (ha.1 ε hε)
    (ht ε hε).2 (hA ε hε) (hl ε hε),
    cut_product_right hr hχC hp (hs ε hε).1 hx.1 (hx.2 ε hε) (ha.1 ε hε)
      (ht ε hε).2 (hB ε hε) (hr' ε hε)⟩

theorem Initial.quantizes {G : Set (Phase n)} {T : ℝ → Kernel U} {g : ℝ}
    (h : Initial l g G T a) (hg : CompactRays U G) : Quantizes l g G T a := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp.order hg,by simpa using he 1 one_pos⟩

end Localization
theorem quantized_families {μ : E n → ℝ} (hμ : Density U μ)
    (hf : HamiltonFlowBox U q W V F) (huv : u ≤ v)
    (h : Symbols q c W V I F u v y s N k L a b d e) :
    let G := W ∩ F ⁻¹' (Icc k.left k.right ×ˢ tsupport k.side)
    let J := W ∩ F ⁻¹' (tsupport (deriv k.inc) ×ˢ tsupport k.side)
    ∃ (T H B Bs D Ds Err : ℝ → Kernel U),
      Quantizes (2*s) (2*N) G T a ∧ Quantizes s N G B b ∧
      Quantizes s N G D d ∧ Quantizes (2*s) (2*N) J Err e ∧
      (∃ ψ : TestSpace U, ∀ ε ∈ Icc (0:ℝ) 1,
        IsAmplitudeKernel (fun z => (b ε (z.1,z.2.2) : ℂ) * ψ z.2.1) (B ε)) ∧
      ∀ ε ∈ Icc (0:ℝ) 1, StarKernel μ (T ε) (H ε) ∧ StarKernel μ (B ε) (Bs ε) ∧
        StarKernel μ (D ε) (Ds ε) ∧ ProperlySupported (symmetrize (T ε) (H ε)) ∧
        StarKernel μ (symmetrize (T ε) (H ε)) (symmetrize (T ε) (H ε)) := by
  obtain ⟨T,H,B,Bs,D,Ds,Err,ht,hb,hd,he,hψ,hs⟩ := initial_families hμ hf huv h
  obtain ⟨hc,hi⟩ := incoming_compact huv h.1
  obtain ⟨_,_,_,_,_,_,_,hk,hv,_⟩ := h.1
  have hg := box_rays hf (isCompact_Icc.prod (show IsCompact (tsupport k.side) from hk)) hv
  exact ⟨T,H,B,Bs,D,Ds,Err,ht.quantizes hg,hb.quantizes hg,hd.quantizes hg,
    he.quantizes (box_rays hf hc hi),hψ,hs⟩

section AdjointProducts
open KernelLimit ProperAction
open private Realized realized_add from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
variable {μ : E n → ℝ} {K H : Kernel U} {m : ℝ}

theorem star_action (hd : Density U μ) (hs : StarKernel μ K H)
    (φ : KernelTest U) :
    ∃ ψ : KernelTest U, (∀ z, ψ z = ratio μ z * conj (φ z.swap)) ∧
      tsupport ψ ⊆ Prod.swap ⁻¹' tsupport φ ∧ H φ = conj (K ψ) := by
  obtain ⟨ψ,hψ,eψ⟩ := star_test hd φ
  obtain ⟨θ,hθ,eθ⟩ := hs φ
  have he : ψ = θ := by
    apply TestFunction.ext
    intro z
    by_cases hz : z ∈ kernelDomain U
    · rw [hψ,hθ z hz]; rfl
    · rw [image_eq_zero_of_notMem_tsupport (f := ψ) (x := z) (fun h => hz (ψ.tsupport_subset h)),
        image_eq_zero_of_notMem_tsupport (f := θ) (x := z) (fun h => hz (θ.tsupport_subset h))]
  exact ⟨ψ,hψ,eψ,by rw [he]; exact eθ⟩

theorem star_proper (hd : Density U μ) (hs : StarKernel μ K H)
    (hk : ProperlySupported K) : ProperlySupported H := by
  apply proper_swap hk
  intro φ
  obtain ⟨ψ,_,hψ,e⟩ := star_action hd hs φ
  exact ⟨ψ,hψ,fun hz => by rw [e,hz,map_zero]⟩

theorem star_off_diagonal (hd : Density U μ) (hs : StarKernel μ K H)
    (hk : SmoothOffDiagonal K) : SmoothOffDiagonal H := by
  obtain ⟨k,hk,ek⟩ := hk
  have hsw : ContDiffOn ℝ ∞ Prod.swap (offDiag U) :=
    (contDiff_snd.prodMk contDiff_fst).contDiffOn
  have ham : MapsTo Prod.swap (KernelLimit.offDiag U) (KernelLimit.offDiag U) :=
    fun _ h => ⟨⟨h.1.2,h.1.1⟩,Ne.symm h.2⟩
  refine ⟨fun z => ratio μ z.swap * conj (k z.swap),
    ((ratio_smooth hd).comp hsw (fun _ h => (ham h).1)).mul
      (Complex.conjCLE.contDiff.comp_contDiffOn (hk.comp hsw ham)),?_⟩
  intro φ hφ
  obtain ⟨ψ,hψ,hsub,he⟩ := star_action hd hs φ
  rw [he,ek ψ,star_pair k φ ψ hψ]
  intro z hz
  exact ham (hφ (hsub hz))

theorem star_psi (hd : Density U μ) (hs : StarKernel μ K H)
    (hk : IsProperPsi m K) : IsProperPsi m H := by
  refine ⟨⟨star_off_diagonal hd hs hk.1.1,?_⟩,star_proper hd hs hk.2⟩
  intro x hx
  obtain ⟨χ,hχ⟩ := compact_cutoff isCompact_singleton (singleton_subset_iff.mpr hx)
  obtain ⟨r,hr⟩ := cut_symbol_exists hk χ
  obtain ⟨D,hD,ho,hxD⟩ := mem_nhds_iff.mp
    (inter_mem (U.isOpen.mem_nhds hx) (hχ x (mem_singleton x)))
  let O : Opens (E n) := ⟨D,ho⟩
  have hu : O ≤ U := fun _ h => (hD h).1
  have hμ : Density O μ := ⟨hd.1.mono hu,fun z hz => hd.2 z (hu hz)⟩
  have ha := chart_symbol (U := O) hr.1
  have hb := star_amp hμ ha
  obtain ⟨A,hA,_⟩ := distributionLimit (U := O) (leftAmplitude ha)
  obtain ⟨B,hB,_⟩ := distributionLimit (U := O) hb
  have eq : ∀ φ : KernelTest O, K (extendKernelTest hu φ) = A φ := by
    let F : Kernel O := K.comp (TestFunction.monoCLM ℂ)
    have sub : kernelDomain O ≤ kernelDomain U := prod_mono hu hu
    have hf (φ : KernelTest O) : F φ = K (extendKernelTest hu φ) := by
      change K (TestFunction.monoCLM ℂ φ) = _
      congr 1
      apply TestFunction.ext
      intro z
      rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,sub⟩]
      rfl
    suffices F = A by
      intro φ
      rw [← hf,this]
    apply Adjoint.kernel_ext
    intro u v
    let ex (w : TestSpace O) : TestSpace U :=
      ⟨w,w.contDiff,w.hasCompactSupport,w.tsupport_subset.trans hu⟩
    have hv : times χ (ex v) = ex v := by
      apply TestFunction.ext
      intro y
      change v y * χ y = v y
      by_cases hy : y ∈ tsupport v
      · rw [show χ y = 1 from (hD (v.tsupport_subset hy)).2,mul_one]
      rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
    rw [agreement ha hA]
    change F (kernelTensor v u) = _
    rw [hf]
    change kernelAction K (ex u) (ex v) = _
    exact (congrArg (kernelAction K (ex u)) hv.symm).trans (hr.2.2 (ex u) (ex v))
  refine ⟨O,hxD,B,⟨hu,?_⟩,_,hb,hB⟩
  intro φ
  obtain ⟨ψ,hψ,_,he⟩ := star_action hd hs (extendKernelTest hu φ)
  obtain ⟨θ,hθ,_⟩ := star_test hμ φ
  have hψθ : ψ = extendKernelTest hu θ := TestFunction.ext fun z => (hψ z).trans (hθ z).symm
  rw [he,hψθ,eq,star_limit hA hB φ θ hθ]

theorem amplitude_scale {p : CompactSymbolTransform.Amplitude n} (c : ℂ) (he : IsAmplitudeKernel p K) :
    IsAmplitudeKernel (c • p) (c • K) := by
  intro χ hχ φ
  apply ((he χ hχ φ).const_mul c).congr'
  filter_upwards with δ
  have eq (z : Phase n) : cutoffKernel (c • p) χ δ z = c * cutoffKernel p χ δ z := by
    unfold cutoffKernel inverseFourier
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm _ c,
      MeasureTheory.integral_const_mul]
  unfold kernelPairing
  simp_rw [eq,mul_assoc,MeasureTheory.integral_const_mul]

theorem realized_scale (c : ℂ) (hk : Realized m K) : Realized m (c • K) := by
  obtain ⟨p,hp,he⟩ := hk
  refine ⟨c • p,AmplitudeReduction.scale_amp (b := fun _ => c) contDiff_const hp,?_⟩
  exact amplitude_scale c he

theorem realized_psi (hr : Realized m K) (hk : ProperlySupported K) : IsProperPsi m K := by
  obtain ⟨p,hp,hK⟩ := hr
  obtain ⟨k,hk',he,_⟩ := regular hp hK
  exact ⟨⟨⟨k,hk',he⟩,fun _ hx => ⟨U,hx,K,⟨le_rfl,fun _ => rfl⟩,p,hp,hK⟩⟩,hk⟩

theorem average_psi (hd : Density U μ) (hs : StarKernel μ K H)
    (hk : ProperlySupported K) {p : Sym n} (hp : IsSymbol U m p)
    (he : IsAmplitudeKernel (left p) K) :
    IsProperPsi m (symmetrize K H) := by
  have ha := star_amp hd hp
  obtain ⟨B,hB,_⟩ := distributionLimit (U := U) ha
  have hb : StarKernel μ K B := by
    intro φ
    obtain ⟨ψ,hψ,_⟩ := star_test hd φ
    exact ⟨ψ,fun z _ => hψ z,star_limit he hB φ ψ hψ⟩
  rw [adjoint_unique hs hb]
  exact realized_psi (realized_scale _ (realized_add ⟨_,leftAmplitude hp,he⟩ ⟨_,ha,hB⟩))
    (proper_average hk (star_proper hd hb hk))

theorem average_orders {m g : ℝ} {G : Set (Phase n)} {T J : ℝ → Kernel U}
    (hd : Density U μ) (ht : Quantizes m g G T a)
    {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) 1) (hj : StarKernel μ (T ε) (J ε)) :
    IsProperPsi m (symmetrize (T ε) (J ε)) ∧
    (0 < ε → IsProperPsi (m-g) (symmetrize (T ε) (J ε))) := by
  obtain ⟨p,⟨hp,_,_,ha⟩,_⟩ := ht
  obtain ⟨hk,he⟩ := ha ε hε
  exact ⟨average_psi hd hj hk.2 (chart_symbol (hp.1 ε hε)) he,
    fun h => average_psi hd hj hk.2 (chart_symbol (hp.2.2 ε ⟨h,hε.2⟩)) he⟩

theorem product_exists (comm : Commutator.Expected.commutator)
    {l : ℝ} (hk : IsProperPsi m K) (hh : IsProperPsi l H) :
    ∃ M, ProductKernel K H M := by
  obtain ⟨M,_,hm,_⟩ := comm hk hh
  exact ⟨M,hm⟩

theorem form_remainders (comm : Commutator.Expected.commutator)
    {Q Qstar A B D Bs Ds Err : Kernel U} {s : ℝ}
    (hd : Density U μ) (hq : IsProperPsi 1 Q) (hqs : StarKernel μ Q Qstar)
    (ha : IsProperPsi (2*s) A) (has : StarKernel μ A A)
    (hb : IsProperPsi s B) (hbs : StarKernel μ B Bs)
    (hd' : IsProperPsi s D) (hds : StarKernel μ D Ds) :
    ∃ R S, Identities μ Q Qstar A B D Err R S := by
  obtain ⟨X,hX⟩ := product_exists comm (star_psi hd hqs hq) ha
  obtain ⟨Y,hY⟩ := product_exists comm ha hq
  obtain ⟨Z,hZ⟩ := product_exists comm (star_psi hd hbs hb) hb
  obtain ⟨M,hM⟩ := product_exists comm (star_psi hd hds hd') hb
  exact ⟨(-Complex.I) • (X-Y) - (Z + Err), A-M,has,Bs,Ds,X,Y,Z,M,hbs,hds,
    hX,hY,hZ,hM,by abel,by abel⟩

end AdjointProducts

/-- Exact kernel identities and the estimates on the factors. The lower
order estimates for the two differences are separate obligations. -/
theorem square_identities (comm : Commutator.Expected.commutator)
    {μ : E n → ℝ} {Q Qstar : Kernel U}
    (hi : Input Q Qstar q c μ) (hf : HamiltonFlowBox U q W V F)
    (huv : u ≤ v) (h : Symbols q c W V I F u v y s N k L a b d e) :
    let G := W ∩ F ⁻¹' (Icc k.left k.right ×ˢ tsupport k.side)
    let J := W ∩ F ⁻¹' (tsupport (deriv k.inc) ×ˢ tsupport k.side)
    ∃ T H B D Err R S : ℝ → Kernel U,
      Quantizes (2*s) (2*N) G T a ∧ Quantizes s N G B b ∧ Quantizes s N G D d ∧
      Quantizes (2*s) (2*N) J Err e ∧
      (∃ ψ : TestSpace U, ∀ ε ∈ Icc (0:ℝ) 1,
        IsAmplitudeKernel (fun z => (b ε (z.1,z.2.2) : ℂ) * ψ z.2.1) (B ε)) ∧
      ∀ ε ∈ Icc (0:ℝ) 1, StarKernel μ (T ε) (H ε) ∧
        IsProperPsi (2*s) (symmetrize (T ε) (H ε)) ∧
        (0 < ε → IsProperPsi (2*s-2*N) (symmetrize (T ε) (H ε))) ∧
        Identities μ Q Qstar (symmetrize (T ε) (H ε)) (B ε) (D ε) (Err ε) (R ε) (S ε) := by
  obtain ⟨T,H,B,Bs,D,Ds,Err,ht,hb,hd,he,hψ,hs⟩ := quantized_families hi.1 hf huv h
  have ha (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) :=
    average_orders (J := H) hi.1 ht hε (hs ε hε).1
  have step (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) :=
    form_remainders comm (Err := Err ε) hi.1 hi.2.1 hi.2.2.1
      (ha ε hε).1 (hs ε hε).2.2.2.2
      (hb.choose_spec.1.2.2.2 ε hε).1 (hs ε hε).2.1
      (hd.choose_spec.1.2.2.2 ε hε).1 (hs ε hε).2.2.1
  choose! R S hRS using step
  exact ⟨T,H,B,D,Err,R,S,ht,hb,hd,he,hψ,fun ε hε =>
    ⟨(hs ε hε).1,(ha ε hε).1,(ha ε hε).2,hRS ε hε⟩⟩

end JointExpansions.AN19.CommutatorSquare
noncomputable section
open TopologicalSpace Filter Topology Set
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN19.CommutatorSquare
open CommutatorSymbols RealPrincipal.Geometry ProperCalculus Adjoint Bookkeeping
variable {n : ℕ} {U : Opens (E n)}
  {q c : Phase n → ℝ} {W : Set (Phase n)} {V I : Set (Box n)}
  {F : Phase n → Box n} {u v : ℝ} {y : Trans n} {s L : ℝ} {N : ℕ}
  {k : Cuts n} {a b d e : ℝ → Phase n → ℝ}
  {m g l j : ℝ} {P R : ℝ → Sym n} {S G : Set (Phase n)}

theorem Estimates.mono (hp : Estimates S m P) {D : Set (Phase n)} (hd : D ⊆ S) :
    Estimates D m P := by
  refine ⟨hp.1,fun α β => ?_⟩
  obtain ⟨C,hC,h⟩ := hp.2 α β
  exact ⟨C,hC,fun ε hε z hz => h ε hε z (hd hz)⟩

theorem Estimates.add (hp : Estimates S m P) (hr : Estimates S m R) :
    Estimates S m (fun ε => P ε + R ε) := by
  refine ⟨fun ε hε => (hp.1 ε hε).add (hr.1 ε hε),fun α β => ?_⟩
  obtain ⟨A,hA,ha⟩ := hp.2 α β
  obtain ⟨B,hB,hb⟩ := hr.2 α β
  refine ⟨A+B,add_nonneg hA hB,fun ε hε z hz => ?_⟩
  rw [CompactComposition.mixed_sum (hp.1 ε hε) (hr.1 ε hε),Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha ε hε z hz) (hb ε hε z hz))

theorem Estimates.sub (hp : Estimates S m P) (hr : Estimates S m R) :
    Estimates S m (fun ε => P ε - R ε) := by
  have he : (fun ε z => (-1 : ℂ) * R ε z) = (fun ε => -R ε) := by
    funext ε z; simp
  have hh := hr.scale (-1)
  rw [he] at hh
  simpa only [sub_eq_add_neg] using hp.add hh

theorem Estimates.weaken (hp : Estimates S m P) (hl : m ≤ l) : Estimates S l P := by
  refine ⟨hp.1,fun α β => ?_⟩
  obtain ⟨C,hC,h⟩ := hp.2 α β
  exact ⟨C,hC,fun ε hε z hz => (h ε hε z hz).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.mpr (by simp))
      (sub_le_sub hl le_rfl)) hC)⟩

theorem const_estimates {p : Sym n} (hp : UniformSymbol univ m p) :
    Estimates univ m (fun _ => p) := by
  refine ⟨fun _ _ => by simpa [contDiffOn_univ] using hp.2.1,fun α β => ?_⟩
  obtain ⟨C,hC,h⟩ := hp.2.2 α β
  exact ⟨C,hC,fun _ _ z _ => h _ trivial z.2⟩

theorem Estimates.uniform (hp : Estimates univ m P) {ε : ℝ} (hε : ε ∈ Icc (0:ℝ) 1) :
    UniformSymbol univ m (P ε) :=
  (hp.glue (hp.mono (subset_univ _))).1 ε hε

theorem bounds_of_estimates (hp : Estimates univ m P)
    (hf : ∀ ε ∈ Ioc (0:ℝ) 1, Estimates univ (m-g) (fun _ => P ε)) : Bounds m g P :=
  ⟨fun _ h => hp.uniform h,(hp.glue (hp.mono (subset_univ _))).2.1,
    fun ε hε => (hf ε hε).uniform (ε := 0) ⟨le_rfl,zero_le_one⟩⟩

theorem Bounds.add (hp : Bounds m g P) (hr : Bounds m g R) :
    Bounds m g (fun ε => P ε + R ε) :=
  bounds_of_estimates ((hp.estimates _).add (hr.estimates _)) fun ε hε =>
    (const_estimates (hp.2.2 ε hε)).add (const_estimates (hr.2.2 ε hε))

theorem Bounds.scale (hp : Bounds m g P) (c : ℂ) :
    Bounds m g (fun ε z => c * P ε z) :=
  bounds_of_estimates ((hp.estimates _).scale c) fun ε hε =>
    (const_estimates (hp.2.2 ε hε)).scale c

theorem Bounds.mul (hp : Bounds m g P) (hr : Bounds l j R) :
    Bounds (m+l) (g+j) (fun ε => P ε * R ε) := by
  apply bounds_of_estimates ((hp.estimates _).mul (hr.estimates _))
  intro ε hε
  rw [show m+l-(g+j) = m-g+(l-j) by ring]
  exact (const_estimates (hp.2.2 ε hε)).mul (const_estimates (hr.2.2 ε hε))

theorem Bounds.raise (hp : Bounds m g P) (hl : m ≤ l) : Bounds l g P :=
  bounds_of_estimates ((hp.estimates _).weaken hl) fun ε hε =>
    (const_estimates (hp.2.2 ε hε)).weaken (sub_le_sub hl le_rfl)

theorem Bounds.congr (hp : Bounds m g P) (he : ∀ ε ∈ Icc (0:ℝ) 1, P ε = R ε) :
    Bounds m g R := by
  refine ⟨fun ε hε => he ε hε ▸ hp.1 ε hε,fun α β => ?_,fun ε hε => ?_⟩
  · obtain ⟨C,hC,h⟩ := hp.2.1 α β
    exact ⟨C,hC,fun ε hε => by rw [← he ε hε];exact h ε hε⟩
  · rw [← he ε ⟨hε.1.le,hε.2⟩]
    exact hp.2.2 ε hε

section Separable
open CompactSymbolTransform AmplitudeReduction
variable {X Y : Set (E n)} {f : E n → ℂ} {p : Sym n}

def sep (f : E n → ℂ) (p : Sym n) : Amplitude n := fun z => f z.1 * p z.2

theorem sep_smooth (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (sep f p) := (hf.comp contDiff_fst).mul (hp.comp contDiff_snd)

theorem sep_deriv (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p)
    (z w : E n × Phase n) :
    fderiv ℝ (sep f p) z w =
      fderiv ℝ f z.1 w.1 * p z.2 + f z.1 * fderiv ℝ p z.2 w.2 := by
  have ha := (hf.differentiable (by simp) z.1).hasFDerivAt.comp z
    (hasFDerivAt_fst (𝕜 := ℝ))
  have hb := (hp.differentiable (by simp) z.2).hasFDerivAt.comp z
    (hasFDerivAt_snd (𝕜 := ℝ))
  rw [show sep f p = (f ∘ Prod.fst) * (p ∘ Prod.snd) from rfl,
    (ha.mul hb).fderiv]
  simp [mul_comm,add_comm]

theorem sep_partials (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p)
    (xs : List (E n)) (ys : List (Phase n)) :
    partials (xs.map (fun v => (v,0)) ++ ys.map (fun w => (0,w))) (sep f p) =
      sep (partials xs f) (partials ys p) := by
  have smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (g : V → ℂ) (hg : ContDiff ℝ ∞ g) (ds : List V) :
      ContDiff ℝ ∞ (partials ds g) :=
    contDiffOn_univ.mp (KernelLimit.smooth_partials isOpen_univ hg.contDiffOn ds)
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons w ys ih =>
      funext z
      change fderiv ℝ (partials ([] ++ ys.map (fun w => (0,w))) (sep f p)) z (0,w) = _
      rw [List.map_nil] at ih
      change partials ([] ++ ys.map (fun w => (0,w))) (sep f p) = sep f (partials ys p) at ih
      rw [ih,sep_deriv hf (smooth p hp ys)]
      simp only [map_zero,zero_mul,zero_add]
      rfl
  | cons v xs ih =>
    funext z
    change fderiv ℝ (partials (xs.map (fun v => (v,0)) ++ ys.map (fun w => (0,w)))
      (sep f p)) z (v,0) = _
    rw [ih,sep_deriv (smooth f hf xs) (smooth p hp ys)]
    simp only [map_zero,mul_zero,add_zero]
    rfl

theorem sep_mixed (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (α γ β : MI n) :
    partials ((coords α).map (fun v => (v,0,0)) ++ (coords γ).map (fun v => (0,v,0)) ++
      (coords β).map (fun v => (0,0,v))) (sep f p) =
      sep (partials (coords α) f) (mixed γ β p) := by
  have he := sep_partials hf hp (coords α)
    ((coords γ).map (fun v => (v,(0 : E n))) ++ (coords β).map (fun v => (0,v)))
  rw [List.map_append,List.map_map,List.map_map] at he
  rw [List.append_assoc]
  exact he

theorem sep_term (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (α : MI n) :
    term α (sep f p) = fun z =>
      ((-Complex.I)^degree α / ∏ i, (Nat.factorial (α i) : ℂ)) *
        (f z.1 * mixed α α p z) := by
  funext z
  unfold term
  congr 1
  have he := sep_partials hf hp []
    ((coords α).map (fun v => ((0:E n),v)) ++ (coords α).map (fun v => (v,(0:E n))))
  simp only [List.map_nil,List.nil_append,List.map_append,List.map_map,Function.comp_def] at he
  rw [he]
  unfold mixed
  have eq := KernelLimit.partials_perm isOpen_univ hp.contDiffOn
    (List.perm_append_comm (l₁ := (coords α).map (fun v => ((0:E n),v)))
      (l₂ := (coords α).map (fun v => (v,(0:E n))))) (mem_univ z)
  exact congrArg (fun w => f z.1 * w) eq
theorem sep_control (ψ : TestSpace U) (hp : Estimates univ m P) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0:ℝ) 1, Controlled N C m (sep ψ (P ε)) := by
  obtain ⟨A,hA,ha⟩ := ((multiplier_bounds ψ).estimates univ).finite N
  obtain ⟨B,hB,hb⟩ := hp.finite N
  refine ⟨A*B,mul_nonneg hA hB,fun ε hε α γ β hdeg x y ξ => ?_⟩
  rw [sep_mixed ψ.contDiff (hp.1 ε hε)]
  have h0 : degree (0 : MI n) = 0 := by simp [degree]
  have hα := ha ε hε (x,ξ) trivial α 0 (by omega)
  have eq : coords (0 : MI n) = [] := by simp [coords,List.flatMap_eq_nil_iff]
  let L := ContinuousLinearMap.fst ℝ (E n) (E n)
  unfold mixed at hα
  rw [show multiplier ψ = ψ ∘ L from rfl,
    KernelLimit.pull_partials isOpen_univ ψ.contDiff.contDiffOn L _ _ (mem_univ _),
    eq,List.map_nil,List.append_nil,List.map_map,
    show (⇑L ∘ fun v => (v,0)) = id from rfl,List.map_id,h0,Nat.cast_zero,
    sub_zero,Real.rpow_zero,mul_one] at hα
  change ‖partials (coords α) ψ x * mixed γ β (P ε) (y,ξ)‖ ≤ _
  rw [norm_mul,mul_assoc]
  exact mul_le_mul hα (hb ε hε (y,ξ) trivial γ β (by omega)) (norm_nonneg _) hA

theorem sep_supported (ψ : TestSpace U) (hp : Estimates univ m P)
    (hy : Based Y P) {ε} (hε : ε ∈ Icc (0:ℝ) 1) :
    Supported (tsupport ψ) Y m (sep ψ (P ε)) := by
  refine ⟨⟨isOpen_univ,(sep_smooth ψ.contDiff (hp.1 ε hε)).contDiffOn,?_⟩,?_⟩
  · intro X _ _ Z _ _ α γ β
    obtain ⟨C,hC,h⟩ := sep_control ψ hp (degree α + degree γ + degree β)
    exact ⟨C,hC,fun x _ y _ ξ => h ε hε α γ β le_rfl x y ξ⟩
  · intro x y ξ hn
    change ψ x * P ε (y,ξ) ≠ 0 at hn
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hn),
      by_contra fun h => right_ne_zero_of_mul hn (hy.2 _ hε _ h _)⟩

theorem sep_remainder (ψ : TestSpace U) (hp : Estimates univ m P) (hy : Based Y P)
    (hN : 0 < N) :
    Estimates univ (m-N) (fun ε => remainder (sep ψ (P ε)) N) := by
  refine ⟨fun ε hε => ?_,fun α β => ?_⟩
  · have he := expansion ψ.hasCompactSupport hy.1 (sep_supported ψ hp hy hε) N hN
    simpa [contDiffOn_univ] using he.2.1
  obtain ⟨d,C,hC,he⟩ := estimates (m := m) ψ.hasCompactSupport hy.1 N hN α β
  obtain ⟨M,hM,hb⟩ := sep_control ψ hp d
  exact ⟨C*M,mul_nonneg hC hM,fun ε hε z _ =>
    he (sep_supported ψ hp hy hε) hM (hb ε hε) z.1 z.2⟩

theorem sep_order (ψ : TestSpace U) (hp : Estimates univ m P) (hy : Based Y P) :
    Estimates univ m (fun ε => symbol (sep ψ (P ε))) := by
  have he := (sep_remainder ψ hp hy (N := 1) one_pos).weaken (l := m) (by norm_num)
  have ht := ((multiplier_bounds ψ).estimates univ).mul hp
  rw [zero_add] at ht
  have eq (ε : ℝ) : remainder (sep ψ (P ε)) 1 + multiplier ψ * P ε =
      symbol (sep ψ (P ε)) := by
    unfold remainder
    rw [first_term]
    exact sub_add_cancel _ _
  simpa only [eq] using he.add ht

theorem sep_rapid (ψ : TestSpace U) (hp : Estimates univ m P) (hy : Based Y P)
    (hr : ∀ t : ℝ, Estimates S t P) (s : ℝ) :
    Estimates S s (fun ε => symbol (sep ψ (P ε))) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (m-s) 0)
  have hn : 0 < N := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hN)
  have he := ((sep_remainder ψ hp hy hn).weaken (l := s)
    (by linarith [le_max_left (m-s) 0])).mono (subset_univ S)
  have ht (α : MI n) : Estimates S s (fun ε => term α (sep ψ (P ε))) := by
    have hb := (hr (s+degree α)).diff α α
    rw [add_sub_cancel_right] at hb
    have h := ((multiplier_bounds ψ).estimates S).mul hb
    rw [zero_add] at h
    let c := (-Complex.I)^degree α / ∏ i, (Nat.factorial (α i) : ℂ)
    have H := h.scale c
    have eq (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) :
        term α (sep ψ (P ε)) = fun z => c * (multiplier ψ * mixed α α (P ε)) z :=
      sep_term ψ.contDiff (hp.1 ε hε) α
    refine ⟨fun ε hε => by simp only [eq ε hε];exact H.1 ε hε,fun μ ν => ?_⟩
    obtain ⟨C,hC,hb'⟩ := H.2 μ ν
    exact ⟨C,hC,fun ε hε => by simp only [eq ε hε];exact hb' ε hε⟩
  simpa only [remainder,sub_add_cancel] using he.add (Estimates.sum (indices n N) ht)

theorem sep_bounds (ψ : TestSpace U) (hp : Bounds m g P) (hy : Based Y P) :
    Bounds m g (fun ε => symbol (sep ψ (P ε))) ∧
    Bounds (m-1) g (fun ε => symbol (sep ψ (P ε)) - multiplier ψ * P ε) := by
  have hf (ε : ℝ) (hε : ε ∈ Ioc (0:ℝ) 1) : Based Y (fun _ => P ε) :=
    ⟨hy.1,fun _ _ => hy.2 ε ⟨hε.1.le,hε.2⟩⟩
  refine ⟨bounds_of_estimates (sep_order ψ (hp.estimates _) hy)
    (fun ε hε => sep_order ψ (const_estimates (hp.2.2 ε hε)) (hf ε hε)),?_⟩
  have h1 : Bounds (m-1) g (fun ε => remainder (sep ψ (P ε)) 1) := by
    apply bounds_of_estimates
    · simpa using sep_remainder ψ (hp.estimates _) hy (N := 1) one_pos
    intro ε hε
    rw [show m-1-g = m-g-1 by ring]
    simpa using sep_remainder ψ (const_estimates (hp.2.2 ε hε)) (hf ε hε) (N := 1) one_pos
  apply h1.congr
  intro ε _
  unfold remainder
  rw [first_term]
  rfl

theorem sep_kernel {K : Kernel U} {ψ : TestSpace U}
    (hy : IsCompact Y) (hp : Supported (tsupport ψ) Y m (sep ψ p))
    (hk : IsAmplitudeKernel (sep ψ p) K) :
    IsAmplitudeKernel (KernelLimit.left (symbol (sep ψ p))) K := by
  have hs := chart_symbol (U := U) (reduction ψ.hasCompactSupport hy hp).2.1
  obtain ⟨A,hA,_⟩ := KernelLimit.distributionLimit (U := U) (KernelLimit.leftAmplitude hs)
  suffices K = A by rwa [this]
  apply Adjoint.kernel_ext
  intro u v
  rw [KernelLimit.agreement hs hA]
  exact localized_action hk ψ.hasCompactSupport hy hp u v (fun _ _ _ _ _ => rfl)

end Separable

section Weighted
open KernelLimit ProperAction CompactSymbolTransform
open private weightedTest from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
variable {μ : E n → ℝ} {K H : Kernel U} {X C : Set (E n)}

theorem Estimates.conjugate (hp : Estimates S m P) :
    Estimates S m (fun ε z => conj (P ε z)) := by
  refine ⟨fun ε he => Complex.conjCLE.contDiff.comp (hp.1 ε he),fun α β => ?_⟩
  obtain ⟨A,hA,h⟩ := hp.2 α β
  refine ⟨A,hA,fun ε he z hz => ?_⟩
  unfold mixed
  rw [conj_partials isOpen_univ (hp.1 ε he).contDiffOn _ _ trivial,RCLike.norm_conj]
  exact h ε he z hz

theorem Bounds.conjugate (hp : Bounds m g P) :
    Bounds m g (fun ε z => conj (P ε z)) :=
  bounds_of_estimates (hp.estimates _).conjugate fun ε he =>
    (const_estimates (hp.2.2 ε he)).conjugate

theorem star_support (hd : Density U μ) (hs : StarKernel μ K H)
    (hk : kernelSupport K ⊆ C ×ˢ C) : kernelSupport H ⊆ C ×ˢ C := by
  intro z hz
  suffices z.swap ∈ kernelSupport K from ⟨(hk this).2,(hk this).1⟩
  refine ⟨⟨hz.1.2,hz.1.1⟩,?_⟩
  rintro ⟨W,⟨ho,hu,hw⟩,hzW⟩
  apply hz.2
  refine ⟨Prod.swap ⁻¹' W,⟨ho.preimage continuous_swap,?_,?_⟩,hzW⟩
  · exact fun _ h => ⟨(hu h).2,(hu h).1⟩
  · intro φ hφ
    obtain ⟨ψ,_,hψ,e⟩ := star_action hd hs φ
    rw [e,hw ψ (fun _ h => hφ (hψ h)),map_zero]

theorem output_cut {p : Amplitude n} (hk : IsAmplitudeKernel p K)
    (hc : kernelSupport K ⊆ C ×ˢ C) {ψ : TestSpace U}
    (hψ : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, ψ y = 1) :
    IsAmplitudeKernel (fun w => ψ w.1 * p w) K := by
  intro χ hχ φ
  let θ := weightedTest (fun z => ψ z.1) (ψ.contDiff.comp contDiff_fst) φ
  have eq : K θ = K φ := by
    rw [← sub_eq_zero,← map_sub]
    apply vanish
    intro z hz
    filter_upwards [continuous_fst.continuousAt.eventually (hψ z.1 (hc hz).1)] with w hw
    change ψ w.1 * φ w - φ w = 0
    rw [show ψ w.1 = 1 from hw,one_mul,sub_self]
  rw [← eq]
  apply (hk χ hχ θ).congr'
  filter_upwards with δ
  apply MeasureTheory.integral_congr_ae
  filter_upwards with z
  have e : cutoffKernel (fun w => ψ w.1 * p w) χ δ z = ψ z.1 * cutoffKernel p χ δ z := by
    unfold cutoffKernel inverseFourier
    simp only [mul_assoc,mul_left_comm _ (ψ z.1),MeasureTheory.integral_const_mul]
  rw [e]
  change _ * (ψ z.1 * φ z) = _
  ring

variable {T A : ℝ → Kernel U}

theorem full_of_left (ho : OpenCone U (puncturedChart U \ G))
    (hx : X ⊆ U) (hb : Based X P) (hp : Bounds m g P)
    (hr : ∀ t, Estimates Gᶜ t P)
    (hu : C ⊆ U) (hc : IsCompact C)
    (hk : ∀ ε ∈ Icc (0:ℝ) 1, kernelSupport (T ε) ⊆ C ×ˢ C)
    (he : ∀ ε ∈ Icc (0:ℝ) 1, IsAmplitudeKernel (left (P ε)) (T ε)) :
    Full m g G T P := by
  have hpr (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) : ProperlySupported (T ε) := by
    have hh := compact_support_piece (K := T ε) (hc.prod hc) (fun _ h => ⟨hu h.1,hu h.2⟩)
    rw [inter_eq_self_of_subset_left (hk ε hε)] at hh
    intro D _ hD
    exact ⟨hh.inter_right (hD.isClosed.preimage continuous_fst),
      hh.inter_right (hD.isClosed.preimage continuous_snd)⟩
  refine ⟨⟨X,hx,hb⟩,hp,hr,⟨C,hu,hc,fun ε hε => ⟨hk ε hε,?_⟩⟩,?_,?_⟩
  · have hsym := chart_symbol (U := U) (hp.1 ε hε)
    have hleft : HasLeftSymbol m (T ε) (P ε) := by
      refine ⟨hsym,T ε,he ε hε,fun _ => 0,contDiffOn_const,?_⟩
      intro φ
      simp [kernelPairing]
    intro z hz
    by_contra hn
    apply hz.2.2
    refine ⟨U,m,P ε,puncturedChart U \ G,⟨T ε,⟨le_rfl,fun _ => rfl⟩,hleft⟩,⟨⟨hz.1,hz.2.1⟩,hn⟩,
      ⟨m,hsym⟩,ho,?_⟩
    intro t _ D Y _ _ _ hxy α β
    obtain ⟨M,hM,h⟩ := (hr t).2 α β
    refine ⟨M,hM,fun x hxx dir hdir r ht => ?_⟩
    exact h ε hε _ ((ho.2 (x,dir) (hxy ⟨hxx,hdir⟩)).2.2 r ht).2
  · intro ε hε
    have hi := show ε ∈ Icc (0:ℝ) 1 from ⟨hε.1.le,hε.2⟩
    exact realized_psi ⟨_,leftAmplitude (chart_symbol (hp.2.2 ε hε)),he ε hi⟩ (hpr ε hi)
  · intro ε hε
    exact ⟨realized_psi ⟨_,leftAmplitude (chart_symbol (hp.1 ε hε)),he ε hε⟩
      (hpr ε hε),he ε hε⟩

theorem Full.star (ho : OpenCone U (puncturedChart U \ G))
    (hd : Density U μ) (ht : Full m g G T P)
    (hs : ∀ ε ∈ Icc (0:ℝ) 1, StarKernel μ (T ε) (A ε)) :
    ∃ R, Full m g G A R ∧ Bounds (m-1) g (fun ε z => R ε z - conj (P ε z)) := by
  obtain ⟨⟨X,hx,hb⟩,hp,hr,⟨C,hu,hc,hk⟩,_,he⟩ := ht
  obtain ⟨χ,hχ⟩ := compact_cutoff (hb.1.union hc) (union_subset hx hu)
  have hm : ContDiffOn ℝ ∞ (fun x => (μ x : ℂ)) (U : Set _) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hd.1
  have hn (x) (h : x ∈ U) : (μ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd.2 x h).ne'
  let ψ := P102.U4.coefficientTestProduct ⟨fun x => (μ x : ℂ)⁻¹,hm.inv hn⟩ χ
  let θ := P102.U4.coefficientTestProduct ⟨fun x => (μ x : ℂ),hm⟩ χ
  let R : ℝ → Sym n := fun ε z => θ z.1 * conj (P ε z)
  have hR : Bounds m g R := by
    simpa only [zero_add] using! (multiplier_bounds θ).mul hp.conjugate
  have hB : Based X R := by
    refine ⟨hb.1,fun ε hε x hxx ξ => ?_⟩
    simp [R,hb.2 ε hε x hxx ξ]
  have hrapid (t : ℝ) : Estimates Gᶜ t R := by
    simpa only [zero_add] using! ((multiplier_bounds θ).estimates Gᶜ).mul (hr t).conjugate
  obtain ⟨h1,h2⟩ := sep_bounds ψ hR hB
  have hsupp (ε) (hε : ε ∈ Icc (0:ℝ) 1) :=
    star_support hd (hs ε hε) (hk ε hε).1
  have hsep (ε) (hε : ε ∈ Icc (0:ℝ) 1) := sep_supported ψ (hR.estimates _) hB hε
  refine ⟨_,full_of_left ho ψ.tsupport_subset ⟨ψ.hasCompactSupport,?_⟩ h1
    (sep_rapid ψ (hR.estimates _) hB hrapid) hu hc hsupp ?_,?_⟩
  · intro ε hε x hxx ξ
    exact by_contra fun h => hxx (support_symbol (hsep ε hε) x ξ h)
  · intro ε hε
    apply sep_kernel hb.1 (hsep ε hε)
    have ha := star_amp hd (chart_symbol (hp.1 ε hε))
    obtain ⟨B,hB',_⟩ := distributionLimit (U := U) ha
    have hstar : StarKernel μ (T ε) B := by
      intro φ
      obtain ⟨φ',hφ,_⟩ := star_test hd φ
      exact ⟨φ',fun z _ => hφ z,star_limit (he ε hε).2 hB' φ φ' hφ⟩
    rw [← adjoint_unique (hs ε hε) hstar] at hB'
    have eq : sep ψ (R ε) = fun w => χ w.1 * rightStar μ (P ε) w := by
      funext ⟨x,y,ξ⟩
      change (μ x : ℂ)⁻¹ * χ x * ((μ y : ℂ) * χ y * conj (P ε (y,ξ))) =
        χ x * ((μ y : ℂ) / μ x * conj (P ε (y,ξ)))
      by_cases hy : y ∈ X
      · rw [(hχ y (.inl hy)).self_of_nhds,div_eq_mul_inv]; ring
      · simp [hb.2 ε hε y hy ξ]
    rw [eq]
    exact output_cut hB' (hsupp ε hε) (fun x h => hχ x (.inr h))
  · apply h2.congr
    intro ε hε
    funext ⟨x,ξ⟩
    rw [Pi.sub_apply]
    congr 1
    change (μ x : ℂ)⁻¹ * χ x * ((μ x : ℂ) * χ x * conj (P ε (x,ξ))) = conj (P ε (x,ξ))
    by_cases hh : x ∈ X
    · rw [(hχ x (.inl hh)).self_of_nhds]
      simp [hn x (hx hh)]
    · simp [hb.2 ε hε x hh ξ]

theorem Full.average (ho : OpenCone U (puncturedChart U \ G))
    (hp : Full m g G T P) (hr : Full m g G A R) :
    Full m g G (fun ε => symmetrize (T ε) (A ε))
      (fun ε z => (2 : ℂ)⁻¹ * (P ε z + R ε z)) := by
  obtain ⟨⟨X,hx,hb⟩,bp,rp,⟨C,hu,hc,hk⟩,_,he⟩ := hp
  obtain ⟨⟨Y,hy,hd⟩,br,rr,⟨D,hv,hD,hL⟩,_,hf⟩ := hr
  refine full_of_left ho (union_subset hx hy) ⟨hb.1.union hd.1,?_⟩
    ((bp.add br).scale _) (fun t => ((rp t).add (rr t)).scale _) (union_subset hu hv)
    (hc.union hD) ?_ ?_
  · intro ε hε x hxx ξ
    simp [hb.2 ε hε x (fun h => hxx (.inl h)) ξ,hd.2 ε hε x (fun h => hxx (.inr h)) ξ]
  · intro ε hε z hz
    rcases average_support _ _ hz with h|h
    · exact ⟨.inl ((hk ε hε).1 h).1,.inl ((hk ε hε).1 h).2⟩
    · exact ⟨.inr ((hL ε hε).1 h).1,.inr ((hL ε hε).1 h).2⟩
  · intro ε hε
    have hn := amplitude_scale (-1) (hf ε hε).2
    have hneg := AmplitudeReduction.scale_amp (b := fun _ => (-1:ℂ)) contDiff_const
      (leftAmplitude (chart_symbol (U := U) (br.1 ε hε)))
    have hs := AmplitudeReduction.kernel_sub (leftAmplitude (chart_symbol (bp.1 ε hε)))
      hneg (he ε hε).2 hn
    have en : (-1 : ℂ) • A ε = -A ε := by ext φ; simp
    rw [en,sub_neg_eq_add] at hs
    have eq : left (P ε) - AmplitudeReduction.scaleBase (fun _ => -1) (left (R ε)) =
        left (P ε + R ε) := by funext w; simp [left,AmplitudeReduction.scaleBase]
    rw [eq] at hs
    exact amplitude_scale (2 : ℂ)⁻¹ hs

def PrincipalFamily (m g : ℝ) (G : Set (Phase n)) (T : ℝ → Kernel U)
    (a : ℝ → Phase n → ℝ) : Prop :=
  ∃ P, Full m g G T P ∧ Bounds (m-1) g (fun ε z => P ε z - a ε z)

theorem Initial.principal (ht : Initial m g G T a) : PrincipalFamily m g G T a := by
  obtain ⟨p,hp,he⟩ := ht
  exact ⟨p,hp,by simpa using he 1 one_pos⟩

theorem PrincipalFamily.star (ho : OpenCone U (puncturedChart U \ G))
    (hd : Density U μ) (ht : PrincipalFamily m g G T a)
    (hs : ∀ ε ∈ Icc (0:ℝ) 1, StarKernel μ (T ε) (A ε)) :
    PrincipalFamily m g G A a := by
  obtain ⟨p,hp,he⟩ := ht
  obtain ⟨r,hr,hf⟩ := hp.star ho hd hs
  refine ⟨r,hr,(hf.add he.conjugate).congr ?_⟩
  intro ε _
  funext z
  simp

theorem PrincipalFamily.average (ho : OpenCone U (puncturedChart U \ G))
    (ht : PrincipalFamily m g G T a) (ha : PrincipalFamily m g G A a) :
    PrincipalFamily m g G (fun ε => symmetrize (T ε) (A ε)) a := by
  obtain ⟨p,hp,he⟩ := ht
  obtain ⟨r,hr,hf⟩ := ha
  refine ⟨_,hp.average ho hr,((he.add hf).scale (2:ℂ)⁻¹).congr ?_⟩
  intro ε _
  funext z
  simp only [Pi.add_apply]
  ring

theorem PrincipalFamily.quantizes (ht : PrincipalFamily m g G T a)
    (hg : CompactRays U G) : Quantizes m g G T a := by
  obtain ⟨p,hp,he⟩ := ht
  exact ⟨p,hp.order hg,he⟩
end Weighted
end JointExpansions.AN19.CommutatorSquare
noncomputable section
open TopologicalSpace Filter Topology Set
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN19.CommutatorSquare
open CommutatorSymbols RealPrincipal.Geometry ProperCalculus Adjoint Bookkeeping
variable {n : ℕ} {U : Opens (E n)}
  {q c : Phase n → ℝ} {W : Set (Phase n)} {V I : Set (Box n)}
  {F : Phase n → Box n} {u v : ℝ} {y : Trans n} {s L : ℝ} {N : ℕ}
  {k : Cuts n} {a b d e : ℝ → Phase n → ℝ}
  {m g l j : ℝ} {P R : ℝ → Sym n} {S G : Set (Phase n)}

section Products
open KernelLimit ProperAction
open CompactComposition hiding Family
open private Realized Patch weighted_patch weightedTest pair_ext pair_apply from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
variable {K H M : Kernel U} {T A : ℝ → Kernel U} {C D X Y : Set (E n)}

theorem support_of_cut {χ : TestSpace U} (hm : Realized m M)
    (he : ∀ u v, kernelAction M (times χ u) (times χ v) = kernelAction M u v) :
    kernelSupport M ⊆ tsupport χ ×ˢ tsupport χ := by
  let f : Phase n → ℂ := fun z => χ z.1 * χ z.2
  have hf : ContDiff ℝ ∞ f :=
    (χ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)
  have h : Patch m M univ := ⟨isOpen_univ,M,hm,fun _ _ => rfl⟩
  obtain ⟨L,_,eL⟩ := weighted_patch h f hf (subset_univ _)
  have e : L = M := by
    apply Adjoint.kernel_ext
    intro u v
    rw [← he u v]
    unfold kernelAction
    rw [eL]
    congr 1
    apply TestFunction.ext
    intro z
    change χ z.1 * χ z.2 * (v z.1 * u z.2) = v z.1 * χ z.1 * (u z.2 * χ z.2)
    ring
  subst L
  intro z hz
  by_contra hn
  apply hz.2
  refine ⟨(kernelDomain U : Set _) ∩ (tsupport χ ×ˢ tsupport χ)ᶜ,
    ⟨(kernelDomain U).isOpen.inter ((isClosed_tsupport χ).prod (isClosed_tsupport χ)).isOpen_compl,
      inter_subset_left,?_⟩,hz.1,hn⟩
  intro φ hφ
  rw [eL]
  suffices weightedTest f hf φ = 0 by rw [this,map_zero]
  apply TestFunction.ext
  intro w
  change χ w.1 * χ w.2 * φ w = 0
  by_contra hh
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hh
  exact (hφ (subset_tsupport _ h2)).2
    ⟨subset_tsupport _ (mul_ne_zero_iff.mp h1).1,subset_tsupport _ (mul_ne_zero_iff.mp h1).2⟩

theorem product_support {χ : TestSpace U} (hm : Realized m M)
    (hk : kernelSupport K ⊆ C ×ˢ C) (hh : kernelSupport H ⊆ D ×ˢ D)
    (hc : ∀ x ∈ C ∪ D, ∀ᶠ y in 𝓝 x, χ y = 1) (hp : ProductKernel K H M) :
    kernelSupport M ⊆ tsupport χ ×ˢ tsupport χ := by
  obtain ⟨_,F,ha,he⟩ := hp
  apply support_of_cut hm
  intro u v
  have hu : F (times χ u) = F u := by
    apply pair_ext
    intro w
    rw [pair_apply,pair_apply,← ha.1,← ha.1]
    unfold kernelAction
    rw [← sub_eq_zero,← map_sub]
    apply vanish
    intro z hz
    filter_upwards [continuous_snd.continuousAt.eventually (hc _ (.inr (hh hz).2))] with t ht
    change w t.1 * (u t.2 * χ t.2) - w t.1 * u t.2 = 0
    simp [ht]
  rw [he,he,hu]
  unfold kernelAction
  rw [← sub_eq_zero,← map_sub]
  apply vanish
  intro z hz
  filter_upwards [continuous_fst.continuousAt.eventually (hc _ (.inl (hk hz).1))] with t ht
  change v t.1 * χ t.1 * F u t.2 - v t.1 * F u t.2 = 0
  simp [ht]

theorem compose_rapid (hp : Bounds m g P) (hr : Bounds l j R)
    (hx : Based X P) (hy : Based Y R)
    (hps : ∀ t : ℝ, Estimates S t P) (t : ℝ) :
    Estimates S t (fun ε => composeSymbol (P ε) (R ε)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (m+l-t)
  have h1 := ((compose_bounds hp hr hx hy N).estimates S).weaken (l := t) (by linarith)
  simpa only [sub_add_cancel] using h1.add (expansion_on hr hps N t)

theorem compose_rapid_right (hp : Bounds m g P) (hr : Bounds l j R)
    (hx : Based X P) (hy : Based Y R)
    (hrs : ∀ t : ℝ, Estimates S t R) (t : ℝ) :
    Estimates S t (fun ε => composeSymbol (P ε) (R ε)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (m+l-t)
  have h1 := ((compose_bounds hp hr hx hy N).estimates S).weaken (l := t) (by linarith)
  simpa only [sub_add_cancel] using h1.add (expansion_on_right hp hrs N t)

theorem expansion_one (p r : Sym n) : expansion p r 1 = p * r := by
  funext z
  unfold expansion
  rw [Finset.sum_eq_single_of_mem 0 (index_mem.mpr (by simp [degree]))]
  · simp [mix0,degree]
  intro α hα hn
  exfalso
  apply hn
  funext i
  have h : α i ≤ degree α :=
    Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact Nat.eq_zero_of_le_zero (h.trans (Nat.lt_one_iff.mp (index_mem.mp hα)).le)

theorem Full.product (ho : OpenCone U (puncturedChart U \ G))
    (ht : Full m g G T P) (ha : Full l j G A R) :
    ∃ M : ℝ → Kernel U, Full (m+l) (g+j) G M (fun ε => composeSymbol (P ε) (R ε)) ∧
      (∀ ε ∈ Icc (0:ℝ) 1, ProductKernel (T ε) (A ε) (M ε)) ∧
      Bounds (m+l-1) (g+j) (fun ε => composeSymbol (P ε) (R ε) - P ε * R ε) := by
  obtain ⟨⟨X,hx,hb⟩,bp,rp,⟨C,hu,hc,hk⟩,_,he⟩ := ht
  obtain ⟨⟨Y,hy,hd⟩,br,_,⟨D,hv,hD,hL⟩,_,hf⟩ := ha
  obtain ⟨χ,hχ⟩ := compact_cutoff (hc.union hD) (union_subset hu hv)
  obtain ⟨M,hm⟩ := product_family bp br hb hd hy (fun ε h => (he ε h).2)
    (fun ε h => (hf ε h).2) (fun ε h => (hf ε h).1)
  have hq := composition_order bp br hb hd
  refine ⟨M,full_of_left ho hx ⟨hb.1,?_⟩ hq (compose_rapid bp br hb hd rp)
    χ.tsupport_subset χ.hasCompactSupport ?_ (fun ε h => (hm ε h).2),
    fun ε h => (hm ε h).1,?_⟩
  · intro ε h
    exact (exactComposition hb.1 hd.1 (hb.2 ε h) (hd.2 ε h)
      (uniform_univ (bp.1 ε h)) (uniform_univ (br.1 ε h))).2.1
  · intro ε h
    exact product_support (m := m+l) ⟨_,leftAmplitude (chart_symbol (hq.1 ε h)),(hm ε h).2⟩
      (hk ε h).1 (hL ε h).1 hχ (hm ε h).1
  · simpa only [Nat.cast_one,expansion_one] using compose_bounds bp br hb hd 1

theorem PrincipalFamily.product (ho : OpenCone U (puncturedChart U \ G))
    (ht : PrincipalFamily m g G T a) (ha : PrincipalFamily l j G A b) :
    ∃ M : ℝ → Kernel U, PrincipalFamily (m+l) (g+j) G M (fun ε z => a ε z * b ε z) ∧
      ∀ ε ∈ Icc (0:ℝ) 1, ProductKernel (T ε) (A ε) (M ε) := by
  obtain ⟨p,hp,ep⟩ := ht
  obtain ⟨r,hr,er⟩ := ha
  obtain ⟨M,hM,hm,em⟩ := hp.product ho hr
  have ea := hp.2.1.sub (ep.raise (l := m) (by linarith))
  have h1 := ep.mul hr.2.1
  have h2 := ea.mul er
  rw [show m-1+l = m+l-1 by ring] at h1
  rw [show m+(l-1) = m+l-1 by ring] at h2
  refine ⟨M,⟨_,hM,((em.add h1).add h2).congr ?_⟩,hm⟩
  intro ε _
  funext z
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Complex.ofReal_mul]
  ring

theorem difference_support (K H : Kernel U) :
    kernelSupport (K-H) ⊆ kernelSupport K ∪ kernelSupport H := by
    intro z hz
    by_contra h
    obtain ⟨a,⟨ha,ua,ea⟩,za⟩ := mem_sUnion.mp (show z ∈ ⋃₀ {W : Set (Phase n) |
      IsOpen W ∧ W ⊆ kernelDomain U ∧ ∀ φ : KernelTest U, tsupport φ ⊆ W → K φ = 0}
      from by_contra fun hn => h (.inl ⟨hz.1,hn⟩))
    obtain ⟨b,⟨hb,_,eb⟩,zb⟩ := mem_sUnion.mp (show z ∈ ⋃₀ {W : Set (Phase n) |
      IsOpen W ∧ W ⊆ kernelDomain U ∧ ∀ φ : KernelTest U, tsupport φ ⊆ W → H φ = 0}
      from by_contra fun hn => h (.inr ⟨hz.1,hn⟩))
    apply hz.2
    refine mem_sUnion.mpr ⟨a ∩ b,⟨ha.inter hb,inter_subset_left.trans ua,?_⟩,za,zb⟩
    intro φ hφ
    simp [ea φ (hφ.trans inter_subset_left),eb φ (hφ.trans inter_subset_right)]


theorem Full.sub_at (ho : OpenCone U (puncturedChart U \ G))
    (ht : Full m g G T P) (ha : Full m g G A R)
    (hq : Bounds l g (fun ε => P ε - R ε)) :
    Full l g G (fun ε => T ε - A ε) (fun ε => P ε - R ε) := by
  obtain ⟨⟨X,hx,hb⟩,bp,rp,⟨C,hu,hc,hk⟩,_,he⟩ := ht
  obtain ⟨⟨Y,hy,hd⟩,br,rr,⟨D,hv,hD,hL⟩,_,hf⟩ := ha
  refine full_of_left ho (union_subset hx hy) ⟨hb.1.union hd.1,?_⟩ hq
    (fun t => (rp t).sub (rr t)) (union_subset hu hv) (hc.union hD) ?_ ?_
  · intro ε hε x hxx ξ
    simp [hb.2 ε hε x (fun h => hxx (.inl h)) ξ,hd.2 ε hε x (fun h => hxx (.inr h)) ξ]
  · intro ε hε z hz
    rcases difference_support _ _ hz with h|h
    · exact ⟨.inl ((hk ε hε).1 h).1,.inl ((hk ε hε).1 h).2⟩
    · exact ⟨.inr ((hL ε hε).1 h).1,.inr ((hL ε hε).1 h).2⟩
  · intro ε hε
    exact AmplitudeReduction.kernel_sub (leftAmplitude (chart_symbol (bp.1 ε hε)))
      (leftAmplitude (chart_symbol (br.1 ε hε))) (he ε hε).2 (hf ε hε).2

theorem PrincipalFamily.sub (ho : OpenCone U (puncturedChart U \ G))
    (ht : PrincipalFamily m g G T a) (ha : PrincipalFamily m g G A b) :
    PrincipalFamily m g G (fun ε => T ε - A ε) (fun ε z => a ε z - b ε z) := by
  obtain ⟨P,hp,ep⟩ := ht
  obtain ⟨R,hr,er⟩ := ha
  refine ⟨_,hp.sub_at ho hr (hp.2.1.sub hr.2.1),(ep.sub er).congr ?_⟩
  intro ε _
  funext z
  simp only [Pi.sub_apply,Complex.ofReal_sub]
  ring

theorem PrincipalFamily.enlarge (ht : PrincipalFamily m g S T a) (hs : S ⊆ G) :
    PrincipalFamily m g G T a := by
  obtain ⟨p,⟨base,bp,rp,⟨C,hu,hc,hk⟩,gain,ker⟩,ep⟩ := ht
  exact ⟨p,⟨base,bp,fun t => (rp t).mono (compl_subset_compl.mpr hs),
    ⟨C,hu,hc,fun ε h => ⟨(hk ε h).1,(hk ε h).2.trans hs⟩⟩,gain,ker⟩,ep⟩

theorem PrincipalFamily.cancel (ho : OpenCone U (puncturedChart U \ G))
    (ht : PrincipalFamily m g G T a) (ha : PrincipalFamily m g G A b)
    (hab : ∀ ε ∈ Icc (0:ℝ) 1, ∀ z, a ε z = b ε z) :
    ∃ p, Full (m-1) g G (fun ε => T ε - A ε) p := by
  obtain ⟨P,hp,ep⟩ := ht
  obtain ⟨R,hr,er⟩ := ha
  refine ⟨_,hp.sub_at ho hr ?_⟩
  apply (ep.sub er).congr
  intro ε h
  funext z
  simp [hab ε h z]

theorem square_factors {μ : E n → ℝ} (hμ : Density U μ)
    (hf : HamiltonFlowBox U q W V F) (huv : u ≤ v)
    (h : Symbols q c W V I F u v y s N k L a b d e) :
    let G := W ∩ F ⁻¹' (Icc k.left k.right ×ˢ tsupport k.side)
    let J := W ∩ F ⁻¹' (tsupport (deriv k.inc) ×ˢ tsupport k.side)
    ∃ (A B D Err Bs Ds Z H : ℝ → Kernel U),
      PrincipalFamily (2*s) (2*N) G A a ∧ PrincipalFamily s N G B b ∧
      PrincipalFamily s N G D d ∧ PrincipalFamily (2*s) (2*N) J Err e ∧
      PrincipalFamily (2*s) (2*N) G Z (fun ε z => b ε z ^ 2) ∧
      (∃ p, Order (2*s-1) (2*N) G (fun ε => A ε - H ε) p) ∧
      (∃ ψ : TestSpace U, ∀ ε ∈ Icc (0:ℝ) 1,
        IsAmplitudeKernel (fun z => (b ε (z.1,z.2.2) : ℂ) * ψ z.2.1) (B ε)) ∧
      ∀ ε ∈ Icc (0:ℝ) 1, StarKernel μ (A ε) (A ε) ∧ StarKernel μ (B ε) (Bs ε) ∧
        StarKernel μ (D ε) (Ds ε) ∧ ProductKernel (Bs ε) (B ε) (Z ε) ∧
        ProductKernel (Ds ε) (B ε) (H ε) := by
  obtain ⟨T,J,B,Bs,D,Ds,Err,ht,hb,hd,he,hψ,hs⟩ := initial_families hμ hf huv h
  obtain ⟨_,_,_,_,_,_,_,hk,hv,_⟩ := h.1
  have hc : IsCompact (Icc k.left k.right ×ˢ tsupport k.side) := isCompact_Icc.prod (show IsCompact (tsupport k.side) from hk)
  have ho := box_exterior hf hc hv
  have ha := ht.principal.average ho (ht.principal.star ho hμ (A := J) (fun ε h => (hs ε h).1))
  have hbs := hb.principal.star ho hμ (A := Bs) (fun ε h => (hs ε h).2.1)
  have hds := hd.principal.star ho hμ (A := Ds) (fun ε h => (hs ε h).2.2.1)
  obtain ⟨Z,hZ,hz⟩ := hbs.product ho hb.principal
  obtain ⟨H,hH,hh⟩ := hds.product ho hb.principal
  rw [← two_mul,← two_mul] at hZ hH
  obtain ⟨p,hp⟩ := ha.cancel ho hH (fun _ hε z => (leading_squares hf h hε z).1)
  refine ⟨_,B,D,Err,Bs,Ds,Z,H,ha,hb.principal,hd.principal,he.principal,?_,
    ⟨p,hp.order (box_rays hf hc hv)⟩,hψ,fun ε hε => ⟨(hs ε hε).2.2.2.2,
    (hs ε hε).2.1,(hs ε hε).2.2.1,hz ε hε,hh ε hε⟩⟩
  simpa only [pow_two] using hZ

end Products

open KernelLimit
open CompactComposition hiding Family
variable {X Y : Set (E n)} {T A : ℝ → Kernel U}
  {Q Qstar : Kernel U} {μ : E n → ℝ} {r rstar : Sym n} {ψ : TestSpace U}
  {f : ℝ → Phase n → ℝ}

section CutComparison

/-- Bounds on compact base sets follow by a finite cover by compact neighborhoods. -/
theorem symbol_of_patches {p : Sym n}
    (h : ∀ x ∈ U, ∃ V : Opens (E n), x ∈ V ∧ IsSymbol V m p) :
    IsSymbol U m p := by
  refine ⟨U.isOpen,?_,?_⟩
  · intro z hz
    obtain ⟨V,hv,hp⟩ := h z.1 hz.1
    exact (hp.2.1.contDiffAt ((V.isOpen.prod isOpen_univ).mem_nhds
      (show z ∈ (V : Set _) ×ˢ univ from ⟨hv,trivial⟩))).contDiffWithinAt
  intro K hku hk α β
  have loc (x : E n) (hx : x ∈ K) :
      ∃ D ∈ 𝓝 x, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ D, ∀ ξ,
        ‖mixed α β p (y,ξ)‖ ≤ M * rho ξ ^ (m - (∑ i, β i : ℕ)) := by
    obtain ⟨V,hv,hp⟩ := h x (hku hx)
    obtain ⟨D,hd,hD,hc⟩ := local_compact_nhds (V.isOpen.mem_nhds hv)
    exact ⟨D,hd,hp.2.2 D hD hc α β⟩
  choose D hD M hM hb using loc
  obtain ⟨t,ht⟩ := hk.elim_nhds_subcover' D hD
  refine ⟨∑ x ∈ t, M x.val x.property,Finset.sum_nonneg (fun x _ => hM _ _),?_⟩
  intro x hx ξ
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (ht hx)
  apply (hb i.val i.property x hxi ξ).trans
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun x : K => M x.val x.property) (fun _ _ => hM _ _) hi)
    (Real.rpow_nonneg (rho_pos _).le _)

theorem symbol_restrict {p : Sym n} {O : Opens (E n)}
    (h : IsSymbol U m p) (ho : O ≤ U) : IsSymbol O m p :=
  ⟨O.isOpen,h.2.1.mono (prod_mono ho (Subset.refl _)),fun _ hu => h.2.2 _ (hu.trans ho)⟩

/-- The cutoff may represent the operator at a larger order than its leading class. -/
theorem CutSymbol.leading {p : Sym n} {O : Opens (E n)}
    (hr : CutSymbol l Q ψ r) (h : Leading m Q p)
    (ho : O ≤ U) (hψ : ∀ x ∈ O, ψ x = 1) :
    IsSymbol O m p ∧ IsSymbol O (m-1) (r-p) := by
  constructor
  · apply symbol_of_patches
    intro x hx
    obtain ⟨V,_,hv,_,hp⟩ := h x (ho hx)
    exact ⟨V,hv,hp.1⟩
  · apply symbol_of_patches
    intro x hx
    obtain ⟨V,b,hv,hb,hp⟩ := h x (ho hx)
    have hd := cut_symbol_difference hr hb (show O ⊓ V ≤ V from inf_le_right)
      (fun y hy => hψ y hy.1) (m-1)
    have he := symbol_restrict hp.2 (show O ⊓ V ≤ V from inf_le_right)
    have hz := symbol_sub he he le_rfl le_rfl
    have hh := symbol_sub hd (symbol_sub hz he le_rfl le_rfl) le_rfl le_rfl
    refine ⟨O ⊓ V,⟨hx,hv⟩,?_⟩
    simpa only [sub_self,zero_sub,sub_neg_eq_add,sub_add_sub_cancel] using hh

theorem constant_bounds {p : Sym n} (hp : UniformSymbol univ m p) :
    Bounds m 0 (fun _ => p) := by
  refine bounds_of_estimates (const_estimates hp) ?_
  intro ε _
  simpa using const_estimates hp

theorem CutSymbol.constant_based (hr : CutSymbol m Q ψ r) :
    Based (tsupport ψ) (fun _ => r) :=
  ⟨ψ.hasCompactSupport,fun _ _ => hr.2.1⟩

/-- Realize the difference on the same output cutoff, before using the
order-zero leading class of the skew part. -/
theorem CutSymbol.smul_sub (hs : CutSymbol m Qstar ψ rstar)
    (hr : CutSymbol m Q ψ r) (w : ℂ) :
    CutSymbol m (w • (Qstar - Q)) ψ (fun z => w * (rstar z - r z)) := by
  have hd : UniformSymbol univ m (fun z => w * (rstar z - r z)) :=
    (((constant_bounds hs.1).sub (constant_bounds hr.1)).scale w).1 0 ⟨le_rfl,zero_le_one⟩
  refine ⟨hd,fun x hx ξ => by simp [hs.2.1 x hx ξ,hr.2.1 x hx ξ],?_⟩
  have h1 := chart_symbol (U := U) hs.1
  have h2 := chart_symbol (U := U) hr.1
  obtain ⟨K,hK,_⟩ := distributionLimit (U := U) (leftAmplitude h1)
  obtain ⟨H,hH,_⟩ := distributionLimit (U := U) (leftAmplitude h2)
  have hKH : IsAmplitudeKernel (left (fun z => w * (rstar z - r z))) (w • (K-H)) :=
    amplitude_scale w (AmplitudeReduction.kernel_sub (leftAmplitude h1) (leftAmplitude h2) hK hH)
  intro u v
  rw [← agreement (chart_symbol hd) hKH]
  change w * (kernelAction Qstar u (times ψ v) - kernelAction Q u (times ψ v)) =
    w * (kernelAction K u v - kernelAction H u v)
  rw [hs.2.2,hr.2.2,agreement h1 hK,agreement h2 hH]

end CutComparison
section CommutatorSymbol

/-- The symbol of the two exact products. Both localizations use one output cutoff. -/
def commutatorSymbol (rstar r p : Sym n) : Sym n := fun z =>
  -Complex.I * (composeSymbol rstar p z - composeSymbol p r z)

/-- Subtract the leading term after expanding both products through the
first derivatives. Both omitted tails have order m-1 with the full gain g. -/
theorem commutator_error (hi : Input Q Qstar q c μ)
    (hr : CutSymbol 1 Q ψ r) (hs : CutSymbol 1 Qstar ψ rstar)
    (hx : X ⊆ U) (hp : Based X P) (hψ : ∀ x ∈ X, ∀ᶠ y in 𝓝 x, ψ y = 1)
    (bp : Bounds m g P) (ba : Bounds m g (fun ε z => (a ε z : ℂ)))
    (bf : Bounds m g (fun ε z => (f ε z : ℂ)))
    (ep : Bounds (m-1) g (fun ε z => P ε z - a ε z))
    (hb : ∀ ε ∈ Icc (0:ℝ) 1, Base X (fun z => (a ε z : ℂ)) ∧
      Base X (fun z => (f ε z : ℂ)))
    (he : ∀ ε ∈ Icc (0:ℝ) 1, ∀ z : Phase n, 2 ≤ ‖z.2‖ →
      f ε z = -hamiltonAction q (a ε) z + c z * a ε z) :
    Bounds (m-1) g (fun ε z => commutatorSymbol rstar r (P ε) z - f ε z) := by
  obtain ⟨_,_,_,hq,⟨χ,hχ,hq'⟩,_,hc'⟩ := hi
  let O : Opens (E n) :=
    ⟨(U : Set _) ∩ interior {x | ψ x = 1},U.isOpen.inter isOpen_interior⟩
  have ho : O ≤ U := inter_subset_left
  have hxO : X ⊆ O := fun x h => ⟨hx h,mem_interior_iff_mem_nhds.mpr (hψ x h)⟩
  have hone : ∀ x ∈ O, ψ x = 1 := fun x h => show x ∈ {w | ψ w = 1} from interior_subset h.2
  obtain ⟨hQ,hR⟩ := hr.leading hq' ho hone
  obtain ⟨hC,hD⟩ := (hs.smul_sub hr (-Complex.I)).leading hc' ho hone
  rw [sub_self] at hR
  rw [zero_sub] at hD
  have dq (z : Phase n) (hz : z.1 ∈ O) (hn : z.2 ≠ 0) : DifferentiableAt ℝ q z := by
    have hopen : IsOpen (puncturedChart (U : Set (E n))) := U.isOpen.prod isOpen_ne
    exact (hq.1.contDiffAt (hopen.mem_nhds ⟨ho hz,hn⟩)).differentiableAt (by simp)
  have err := SquareUniformCancellation.finite_remainder
    (q := q) (c := c) (a := a) (f := f) hp.1 hxO hr.1 hs.1 hχ hQ hR hC hD dq bp ba bf ep
    (fun ε h => ⟨hp.2 ε h,hb ε h⟩) (fun ε h z _ => he ε h z)
  have leftTail := compose_bounds (constant_bounds hs.1) bp hs.constant_based hp 2
  have rightTail := compose_bounds bp (constant_bounds hr.1) hp hr.constant_based 2
  rw [zero_add, Nat.cast_ofNat, show 1 + m - 2 = m - 1 by ring] at leftTail
  rw [add_zero, Nat.cast_ofNat, show m + 1 - 2 = m - 1 by ring] at rightTail
  apply (err.add ((leftTail.sub rightTail).scale (-Complex.I))).congr
  intro ε _
  funext z
  simp only [commutatorSymbol,Pi.add_apply,Pi.sub_apply]
  ring

end CommutatorSymbol

section CommutatorFamily

theorem support_smul (w : ℂ) (K : Kernel U) :
    kernelSupport (w • K) ⊆ kernelSupport K := by
  intro z hz
  refine ⟨hz.1,fun hn => hz.2 ?_⟩
  obtain ⟨D,⟨hd,hu,hk⟩,hD⟩ := mem_sUnion.mp hn
  exact mem_sUnion.mpr ⟨D,⟨hd,hu,fun φ hφ => by simp [hk φ hφ]⟩,hD⟩

/-- Pass from the compact composition formulas to both uncut products.
Proper support controls the two projections uniformly in the parameter. -/
theorem commutator_products {C : Set (E n)} (ho : OpenCone U (puncturedChart U \ G))
    (hq : IsProperPsi 1 Q) (hqstar : IsProperPsi 1 Qstar)
    (hr : CutSymbol 1 Q ψ r) (hs : CutSymbol 1 Qstar ψ rstar)
    (hx : X ⊆ U) (hp : Based X P)
    (hleft : ∀ z ∈ kernelSupport Qstar, z.2 ∈ X → ∀ᶠ y in 𝓝 z.1, ψ y = 1)
    (hu : C ⊆ U) (hc : IsCompact C) (hright : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, ψ y = 1)
    (bp : Bounds m g P) (rp : ∀ t, Estimates Gᶜ t P)
    (hk : ∀ ε ∈ Icc (0:ℝ) 1, kernelSupport (A ε) ⊆ C ×ˢ C)
    (he : ∀ ε ∈ Icc (0:ℝ) 1, IsProperPsi m (A ε) ∧ IsAmplitudeKernel (left (P ε)) (A ε))
    (b : Bounds m g (fun ε => commutatorSymbol rstar r (P ε))) :
    ∃ M N : ℝ → Kernel U,
      (∀ ε ∈ Icc (0:ℝ) 1, ProductKernel Qstar (A ε) (M ε) ∧ ProductKernel (A ε) Q (N ε)) ∧
      Full m g G (fun ε => -Complex.I • (M ε - N ε))
        (fun ε => commutatorSymbol rstar r (P ε)) := by
  have bs := constant_bounds hs.1
  have br := constant_bounds hr.1
  have bl := composition_order bs bp hs.constant_based hp
  have bright := composition_order bp br hp hr.constant_based
  have sl (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) := chart_symbol (U := U) (bl.1 ε hε)
  have sr (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) := chart_symbol (U := U) (bright.1 ε hε)
  choose! M hM using fun ε hε =>
    (distributionLimit (U := U) (leftAmplitude (sl ε hε))).exists
  choose! N hN using fun ε hε =>
    (distributionLimit (U := U) (leftAmplitude (sr ε hε))).exists
  have prods (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) :
      ProductKernel Qstar (A ε) (M ε) ∧ ProductKernel (A ε) Q (N ε) :=
    ⟨cut_product_left hs hleft (he ε hε).1 hp.1 hx (hp.2 ε hε) (bp.1 ε hε) (he ε hε).2
        (hM ε hε) (sl ε hε),
     cut_product_right hr hright hq (hk ε hε) hp.1 (hp.2 ε hε) (bp.1 ε hε) (he ε hε).2
        (hN ε hε) (sr ε hε)⟩
  obtain ⟨D,hdu,hd,hD⟩ := SquareProductSupport.compact_products hqstar hq C hu hc
  refine ⟨M,N,prods,full_of_left ho (union_subset ψ.tsupport_subset hx)
    ⟨ψ.hasCompactSupport.union hp.1,?_⟩ b ?_ hdu hd ?_ ?_⟩
  · intro ε hε x hxx ξ
    have hm := hs.2.1.compose (b := P ε) x (fun h => hxx (.inl h)) ξ
    have hn := (hp.2 ε hε).compose (b := r) x (fun h => hxx (.inr h)) ξ
    simp only [commutatorSymbol,hm,hn,sub_self,mul_zero]
  · intro t
    have rl := compose_rapid_right bs bp hs.constant_based hp rp t
    have rr := compose_rapid bp br hp hr.constant_based rp t
    exact (rl.sub rr).scale (-Complex.I)
  · intro ε hε
    obtain ⟨hl,hr'⟩ := hD (he ε hε).1 (hk ε hε) (prods ε hε).1 (prods ε hε).2
    exact (support_smul _ _).trans ((difference_support _ _).trans (union_subset hl hr'))
  · intro ε hε
    exact amplitude_scale (-Complex.I) (AmplitudeReduction.kernel_sub
      (leftAmplitude (sl ε hε)) (leftAmplitude (sr ε hε)) (hM ε hε) (hN ε hε))

/-- Localize both fixed factors by a common cutoff covering the symbol base,
the box rays and the projections needed for the two products. -/
theorem commutator_principal (hi : Input Q Qstar q c μ)
    (ho : OpenCone U (puncturedChart U \ G)) (hg : CompactRays U G)
    (ha : PrincipalFamily m g G A a)
    (ba : Bounds m g (fun ε z => (a ε z : ℂ))) (bf : Bounds m g (fun ε z => (f ε z : ℂ)))
    (hz : ∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∉ G, a ε z = 0 ∧ f ε z = 0)
    (heq : ∀ ε ∈ Icc (0:ℝ) 1, ∀ z : Phase n, 2 ≤ ‖z.2‖ →
      f ε z = -hamiltonAction q (a ε) z + c z * a ε z) :
    ∃ M N : ℝ → Kernel U,
      (∀ ε ∈ Icc (0:ℝ) 1, ProductKernel Qstar (A ε) (M ε) ∧ ProductKernel (A ε) Q (N ε)) ∧
      PrincipalFamily m g G (fun ε => -Complex.I • (M ε - N ε)) f := by
  have hq := hi.2.1
  have hqs := star_psi hi.1 hi.2.2.1 hq
  obtain ⟨p,⟨⟨X,hx,hp⟩,bp,rp,⟨C,hu,hc,hk⟩,_,he⟩,ep⟩ := ha
  obtain ⟨D,_,hd,hdu,hray⟩ := hg
  obtain ⟨ψ,hψD,hψC,hψL⟩ := both_cutoffs hqs hp.1 hx (hc.union hp.1)
    (union_subset hu hx) hd (fun z h => (hdu z h).1)
  obtain ⟨r,hr⟩ := cut_symbol_exists hq ψ
  obtain ⟨rstar,hs⟩ := cut_symbol_exists hqs ψ
  let Y := X ∪ Prod.fst '' D
  have hy : Y ⊆ U := by
    refine union_subset hx ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (hdu z hz).1
  have hpY : Based Y p :=
    ⟨hp.1.union (hd.image continuous_fst),fun ε hε x h => hp.2 ε hε x (fun i => h (.inl i))⟩
  have hψ : ∀ x ∈ Y, ∀ᶠ y in 𝓝 x, ψ y = 1 := by
    rintro x (h|⟨z,hz,rfl⟩)
    · exact hψC x (.inr h)
    · exact hψD z hz
  have hb (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) :
      Base Y (fun z => (a ε z : ℂ)) ∧ Base Y (fun z => (f ε z : ℂ)) := by
    have zero (x : E n) (hx : x ∉ Y) (ξ : E n) := hz ε hε (x,ξ) (by
      intro h
      obtain ⟨w,hw,t,_,he⟩ := hray _ h
      exact hx (.inr ⟨w,hw,(congrArg Prod.fst he).symm⟩))
    exact ⟨fun x h ξ => by simp [(zero x h ξ).1],fun x h ξ => by simp [(zero x h ξ).2]⟩
  have err := commutator_error hi hr hs hy hpY hψ bp ba bf ep hb heq
  have b : Bounds m g (fun ε => commutatorSymbol rstar r (p ε)) := by
    apply ((err.raise (l := m) (by linarith)).add bf).congr
    intro ε _
    funext z
    simp only [Pi.add_apply,sub_add_cancel]
  obtain ⟨M,N,prods,hfull⟩ := commutator_products ho hq hqs hr hs hx hp hψL hu hc
    (fun x h => hψC x (.inl h)) bp rp (fun ε h => (hk ε h).1) he b
  exact ⟨M,N,prods,_,hfull,err⟩

end CommutatorFamily

theorem square_leading_bounds (fb : Family s N b) (fe : Family (2*s) (2*N) e) :
    Bounds (2*s) (2*N) (fun ε z => ((b ε z ^ 2 + e ε z : ℝ) : ℂ)) := by
  have bb := complex_bounds fb
  have h := bb.mul bb
  rw [← two_mul,← two_mul] at h
  apply (h.add (complex_bounds fe)).congr
  intro ε _
  funext z
  simp [pow_two]

/-- The positive square and the incoming term account for the entire leading
symbol. Cancellation lowers the order by one, including at fixed positive ε. -/
theorem square_result (hi : Input Q Qstar q c μ) (hf : HamiltonFlowBox U q W V F)
    (huv : u ≤ v) (h : Symbols q c W V I F u v y s N k L a b d e) :
    Result μ Q Qstar W F s N k a b d e := by
  let G := W ∩ F ⁻¹' (Icc k.left k.right ×ˢ tsupport k.side)
  let J := W ∩ F ⁻¹' (tsupport (deriv k.inc) ×ˢ tsupport k.side)
  obtain ⟨A,B,D,Err,Bs,Ds,Z,H,ha,hb,hd,he,hz,hS,hψ,hid⟩ :=
    square_factors hi.1 hf huv h
  obtain ⟨hk,_,fa,fb,_,fe,_⟩ := id h
  obtain ⟨_,_,_,_,_,_,_,hside,hbox,_⟩ := id hk
  have hc : IsCompact (Icc k.left k.right ×ˢ tsupport k.side) :=
    isCompact_Icc.prod (show IsCompact (tsupport k.side) from hside)
  have ho := box_exterior hf hc hbox
  have hg := box_rays hf hc hbox
  have hj := box_rays hf (incoming_compact huv hk).1 (incoming_compact huv hk).2
  have hjg : J ⊆ G := fun _ hz => ⟨hz.1,incoming_in_box huv hk hz.2.1,hz.2.2⟩
  let f : ℝ → Phase n → ℝ := fun ε z => b ε z ^ 2 + e ε z
  have hout (ε : ℝ) (hε : ε ∈ Icc (0:ℝ) 1) (z : Phase n) (hz : z ∉ G) :
      a ε z = 0 ∧ f ε z = 0 := by
    obtain ⟨ha',hb',_,he'⟩ := vanishing h hε (z := z) (fun hw => hz ⟨hw.1,hw.2.1⟩)
    exact ⟨ha',by simp [f,hb',he']⟩
  obtain ⟨M,T,hprod,hcomm⟩ := commutator_principal (f := f) hi ho hg ha
    (complex_bounds fa) (square_leading_bounds fb fe) hout
    (fun ε hε z hnorm => ((leading_squares hf h hε z).2 hnorm).symm)
  obtain ⟨p,hp⟩ := (hcomm.sub ho hz).cancel ho (he.enlarge hjg)
    (fun ε _ z => by simp [f])
  let R := fun ε => -Complex.I • (M ε - T ε) - Z ε - Err ε
  refine ⟨A,B,D,Err,R,fun ε => A ε - H ε,ha.quantizes hg,hb.quantizes hg,hd.quantizes hg,
    he.quantizes hj,⟨p,hp.order hg⟩,hS,hψ,?_⟩
  intro ε hε
  obtain ⟨aa,bs,ds,zz,hh⟩ := hid ε hε
  exact ⟨aa,Bs ε,Ds ε,M ε,T ε,Z ε,H ε,bs,ds,(hprod ε hε).1,(hprod ε hε).2,
    zz,hh,by unfold R; abel,by rw [add_comm,sub_add_cancel]⟩

theorem construct_conditional : Expected.construct := by
  intro n U Q Qstar μ q c W V I F u v y hi hf huv hseg ho hy s N
  obtain ⟨k,L,a,b,d,e,h⟩ := choose_symbols hi hf huv hseg ho hy s N
  exact ⟨k,L,a,b,d,e,h,square_result hi hf huv h⟩

end JointExpansions.AN19.CommutatorSquare

theorem _root_.«JointExpansions».«AN19».«CommutatorSquare».«construct» : _root_.«JointExpansions».«AN19».«CommutatorSquare».«Expected».«construct» :=
  @_root_.«JointExpansions».«AN19».«CommutatorSquare».«construct_conditional»
