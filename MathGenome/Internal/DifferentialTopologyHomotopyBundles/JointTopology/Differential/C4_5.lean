import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C4_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DEvenJet
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBorel

open Set
open scoped ContDiff
namespace JointTopology.Differential

private lemma rectangle {a b : ℝ} {W : Set (ℝ × ℝ)} (ho : IsOpen W)
    (hw : Icc a b ×ˢ {0} ⊆ W) :
    ∃ l u r : ℝ, 0 < r ∧ Icc a b ⊆ Ioo l u ∧ Ioo l u ×ˢ Ioo (-r) r ⊆ W := by
  by_cases hab : a ≤ b
  · obtain ⟨S,T,hS,hT,hK,h0,hST⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton ho hw
    obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds (h0 (mem_singleton (0 : ℝ))))
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at ht
    obtain ⟨l, m, ⟨hl,hm⟩, hL⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hS.mem_nhds (hK (left_mem_Icc.mpr hab)))
    obtain ⟨n, u, ⟨hn,hu⟩, hU⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hS.mem_nhds (hK (right_mem_Icc.mpr hab)))
    refine ⟨l,u,r,hr,Icc_subset_Ioo hl hu, fun p hp => hST ⟨?_,ht hp.2⟩⟩
    rcases lt_or_ge p.1 a with h|h
    · exact hL ⟨hp.1.1,h.trans hm⟩
    rcases lt_or_ge b p.1 with k|k
    · exact hU ⟨hn.trans k,hp.1.2⟩
    exact hK ⟨h,k⟩
  · exact ⟨0,0,1,one_pos,by simp [Icc_eq_empty_of_lt (lt_of_not_ge hab)], by simp⟩

private lemma factorEven {a b l u r : ℝ} (hr : 0 < r) (hk : Icc a b ⊆ Ioo l u)
    (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Ioo l u ×ˢ Ioo (-r) r))
    (he : ∀ s ∈ Ioo l u, ∀ v ∈ Ioo (-r) r, f (s,-v) = f (s,v)) :
    ∃ (V : Set (ℝ × ℝ)) (A : ℝ × ℝ → ℝ), IsOpen V ∧ Icc a b ×ˢ {0} ⊆ V ∧
      ContDiffOn ℝ ∞ A V ∧ ∀ s ∈ Ioo l u, ∀ v ∈ Ioo (-r) r,
        (s,v^2) ∈ V → A (s,v^2) = f (s,v) := by
  have hs := EvenJet.evenSqrt l u r hr f hf he
  have hi : Icc a b ×ˢ {(0:ℝ)} ⊆ Ioo l u ×ˢ Iio (r^2) := by
    rintro ⟨s,v⟩ ⟨hx,hv⟩
    change v = 0 at hv
    subst v
    exact ⟨hk hx, sq_pos_of_pos hr⟩
  obtain ⟨V,A,ho,hkV,_,ha,eq⟩ := oneSidedExtension _ _ isCompact_Icc
    (isOpen_Ioo.prod isOpen_Iio) hi _ (hs.mono fun p hp => ⟨hp.1.1,hp.2,hp.1.2⟩)
  refine ⟨V,A,ho,hkV,ha,fun s hx v hv hV => ?_⟩
  have e := eq (show (s,v^2) ∈ V ∩ {p | 0 ≤ p.2} from ⟨hV,sq_nonneg v⟩)
  change A (s,v^2) = f (s,√(v^2)) at e
  rw [e, Real.sqrt_sq_eq_abs]
  rcases le_total 0 v with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, he s hx v hv]

theorem evenOddDivision : Contracts.evenOddDivisionType := by
  intro a b W ho hw h hh
  obtain ⟨l,u,r,hr,hk,hR⟩ := rectangle ho hw
  let R := Ioo l u ×ˢ Ioo (-r) r
  let flipV := fun p : ℝ × ℝ => (p.1,-p.2)
  have hm : MapsTo flipV R R := by
    intro p hp
    exact ⟨hp.1,neg_lt_neg hp.2.2,neg_lt.mp hp.2.1⟩
  have hd : ContDiffOn ℝ ∞ h R := hh.mono hR
  have hf : ContDiffOn ℝ ∞ (h ∘ flipV) R :=
    hd.comp (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn hm
  let E := fun p => (h p + h (flipV p)) / 2
  let O := fun p => (h p - h (flipV p)) / 2
  obtain ⟨g,hg,eg⟩ := EvenJet.oddDivision l u r hr O ((hd.sub hf).div_const 2) (by
    intro s hs v hv
    simp only [O,flipV,neg_neg]
    ring)
  obtain ⟨X,A,hX,iX,hA,eA⟩ := factorEven hr hk E ((hd.add hf).div_const 2) (by
    intro s hs v hv
    simp only [E,flipV,neg_neg,add_comm])
  obtain ⟨Y,B,hY,iY,hB,eB⟩ := factorEven hr hk g hg (fun s hs v hv => (eg s hs v hv).1)
  let q := fun p : ℝ × ℝ => (p.1,p.2^2)
  have hq : Continuous q := continuous_fst.prodMk (continuous_snd.pow 2)
  refine ⟨R ∩ q ⁻¹' (X ∩ Y), X ∩ Y, A, B,
    (isOpen_Ioo.prod isOpen_Ioo).inter ((hX.inter hY).preimage hq), ?_,
    fun _ hp => hR hp.1, hX.inter hY, subset_inter iX iY,
    hA.mono inter_subset_left, hB.mono inter_subset_right, ?_⟩
  · rintro ⟨s,v⟩ ⟨hs,hv⟩
    change v = 0 at hv
    subst v
    have hi : (s, (0:ℝ)) ∈ Icc a b ×ˢ {0} := ⟨hs,rfl⟩
    refine ⟨⟨hk hs,neg_lt_zero.mpr hr,hr⟩, ?_⟩
    change (s,(0:ℝ)^2) ∈ X ∩ Y
    simpa using And.intro (iX hi) (iY hi)
  · intro p hp
    have hs := hp.1.1
    have hv := hp.1.2
    refine ⟨hp.2, ?_⟩
    rw [eA p.1 hs p.2 hv hp.2.1, eB p.1 hs p.2 hv hp.2.2, ← (eg p.1 hs p.2 hv).2]
    simp only [E,O,Prod.mk.eta]
    ring

end JointTopology.Differential
