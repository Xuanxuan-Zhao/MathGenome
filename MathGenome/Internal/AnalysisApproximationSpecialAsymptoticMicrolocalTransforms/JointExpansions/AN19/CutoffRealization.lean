import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CutoffRealization
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.DetectorConstruction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_02
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
namespace JointExpansions.AN19.CutoffRealization
open DetectorConstruction KernelLimit LocalMapping
open private pairCLM pair_apply from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
variable {n : ℕ} {U : Opens (E n)} {s : ℝ} {w : DistributionSpace U}
  {a d : Sym n} {K L : Kernel U}

private lemma compact_of_bound {D : Set (E n × E n)} (hc : IsCompact D)
    (hu : D ⊆ kernelDomain U) (hs : kernelSupport K ⊆ D) :
    IsCompact (kernelSupport K) := by
  simpa only [Set.inter_eq_self_of_subset_left hs] using
    ProperAction.compact_support_piece (K := K) hc hu

private lemma compact_add (hk : IsCompact (kernelSupport K))
    (hl : IsCompact (kernelSupport L)) : IsCompact (kernelSupport (K+L)) := by
  apply compact_of_bound (hk.union hl) (Set.union_subset (fun _ h => h.1) (fun _ h => h.1))
  intro z hz
  by_contra hn
  apply hz.2
  refine Set.mem_sUnion.mpr ⟨(kernelDomain U : Set _) ∩ (kernelSupport K ∪ kernelSupport L)ᶜ,
    ⟨(kernelDomain U).isOpen.inter (hk.union hl).isClosed.isOpen_compl,
    Set.inter_subset_left,?_⟩,hz.1,hn⟩
  intro φ hφ
  have aux (M : Kernel U) (h : kernelSupport M ⊆ kernelSupport K ∪ kernelSupport L) :
      M φ = 0 := by
    apply ProperAction.vanish
    intro y hy
    exact notMem_tsupport_iff_eventuallyEq.mp (fun e => (hφ e).2 (h hy))
  change K φ + L φ = 0
  rw [aux K Set.subset_union_left,aux L Set.subset_union_right,add_zero]

private def Realizes (s : ℝ) (w : DistributionSpace U) (a : Sym n) : Prop :=
  ∃ K : Kernel U, IsProperPsi 0 K ∧ HasLocalLeftSymbol U 0 K a ∧
    IsCompact (kernelSupport K) ∧ ∃ T, DualAction K T ∧ memLocalSobolev s (T w) ∧
    ∃ D : Set (E n), IsCompact D ∧ D ⊆ U ∧
      ∀ χ : TestSpace U, (∀ x ∈ D, ∀ᶠ y in 𝓝 x, χ y = 1) →
        ∀ φ : TestSpace U, T w (times φ χ) = T w φ

private lemma atom (ha : a ∈ atoms s w) : Realizes s w a := by
  obtain ⟨b,c,γ,D,h,hc,hd,hs,hf,rfl⟩ := ha
  have hp := amp_good b c h
  obtain ⟨K,hk,_⟩ := distributionLimit (U := U) hp
  have hb := support_bound b c hk
  obtain ⟨k,hr⟩ := regular hp hk
  have hK : IsProperPsi 0 K :=
    ⟨⟨⟨k,hr.1,hr.2.1⟩,fun _ hx => ⟨U,hx,K,⟨le_rfl,fun _ => rfl⟩,_,hp,hk⟩⟩,
      DetectorConstruction.proper b c hb⟩
  obtain ⟨T,ht⟩ := (mapping_conditional hK).1
  obtain ⟨_,_,_,_,_,_,hg,_⟩ := CompactTransform.localized w c
  refine ⟨K,hK,hasSymbol b c h hc hk (full_symbol b h),
    compact_of_bound (IsCompact.prod b.hasCompactSupport c.hasCompactSupport)
      (Set.prod_mono b.tsupport_subset c.tsupport_subset) hb,T,ht,
    local_output b c h hk ht w s (multiplier_mem h hd hs hg.continuous hf),
    tsupport b,b.hasCompactSupport,b.tsupport_subset,?_⟩
  intro χ hχ φ
  have e : times b (times φ χ) = times b φ := by
    ext x
    change χ x * φ x * b x = φ x * b x
    by_cases hx : x ∈ tsupport b
    · rw [(hχ x hx).self_of_nhds,one_mul]
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero,mul_zero]
  rw [dual_formula b c h hk ht,dual_formula b c h hk ht]
  unfold transFreq
  rw [e]

private lemma zero_realizes : Realizes s w 0 := by
  apply atom
  refine ⟨0,0,0,∅,Composition.symbol_zero (U := ⊤),?_,isOpen_empty,?_,?_,?_⟩
  · simp
  · simp
  · simp [weightedSquareFiniteOn]
  · ext
    simp

private lemma add_realizes (ha : Realizes s w a) (hd : Realizes s w d) :
    Realizes s w (a+d) := by
  obtain ⟨K,hK,hka,hkc,T,⟨S,hs,ht⟩,hm,D,hD,hu,he⟩ := ha
  obtain ⟨L,hL,hld,hlc,B,⟨R,hr,hb⟩,hp,F,hF,hv,hf⟩ := hd
  refine ⟨K+L,⟨Composition.psi_add hK.1 hL.1,Composition.proper_add hK.2 hL.2⟩,
    Composition.local_add hka hld,compact_add hkc hlc,T+B,⟨S+R,?_,?_⟩,?_,
    D ∪ F,hD.union hF,Set.union_subset hu hv,?_⟩
  · intro u v
    change kernelAction K u v + kernelAction L u v = testPairing (S v + R v) u
    rw [hs,hr,← pair_apply,← pair_apply,← pair_apply,map_add]
  · intro u v
    change T u v + B u v = u (S v + R v)
    rw [ht,hb,map_add]
  · intro χ
    have e : sobolevWeight s (localizedFourier ((T+B) w) χ) =
        sobolevWeight s (localizedFourier (T w) χ) + sobolevWeight s (localizedFourier (B w) χ) := by
      funext ξ
      exact smul_add (rho ξ ^ s) (localizedFourier (T w) χ ξ) (localizedFourier (B w) χ ξ)
    rw [e]
    exact (hm χ).add (hp χ)
  · intro χ hχ φ
    change T w (times φ χ) + B w (times φ χ) = T w φ + B w φ
    rw [he χ (fun x hx => hχ x (.inl hx)),hf χ (fun x hx => hχ x (.inr hx))]

theorem realize (s : ℝ) (w : DistributionSpace U) (a : Sym n)
    (ha : a ∈ AddSubmonoid.closure (atoms s w)) :
    ∃ K : Kernel U, IsProperPsi 0 K ∧ HasLeftSymbol 0 K a ∧
      IsCompact (kernelSupport K) ∧ ∃ T, DualAction K T ∧
      ∃ f : SobolevSpace n s, ∃ χ : TestSpace U, ∀ φ : TestSpace U,
        T w φ = f.val (sch (times φ χ)) := by
  have h : Realizes s w a :=
    AddSubmonoid.closure_induction (motive := fun x _ => Realizes s w x)
      (fun _ hx => atom hx) zero_realizes (fun _ _ _ _ => add_realizes) ha
  obtain ⟨K,hK,⟨L,⟨_,e⟩,hl⟩,hc,T,ht,hm,D,hD,hu,he⟩ := h
  have eq : K = L := by
    ext φ
    exact e φ
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff hD hu
  obtain ⟨_,_,f,hf,hFT,_⟩ := CompactTransform.localized (T w) χ
  refine ⟨K,hK,eq.symm ▸ hl,hc,T,ht,⟨f,_,hm χ,hFT⟩,χ,?_⟩
  intro φ
  change T w φ = f (sch (times φ χ))
  rw [hf]
  change T w φ = T w (times χ (times φ χ))
  have comm (u v : TestSpace U) : times u v = times v u := by
    ext x
    exact mul_comm (v x) (u x)
  rw [comm χ,he χ hχ,he χ hχ]

end JointExpansions.AN19.CutoffRealization
