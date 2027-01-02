import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ApproxFixed
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PermutationSpace

namespace PC2D1.FND06.ApproxFixed
open PC2D1.FND06.PermutationSpace Topology Filter Set
universe u v
variable {L : Type u} {a : L → ℕ} {M : Str a}

private theorem finite_control (U : Set (Aut M)) (h : U ∈ 𝓝 1) :
    ∃ D : Finset ℕ, ∀ g : Aut M, (∀ x : D, g.val x = x) → g ∈ U := by
  rw [nhds_subtype_eq_comap, mem_comap] at h
  obtain ⟨V,hV,hVU⟩ := h
  rw [forward.isInducing.nhds_eq_comap, mem_comap] at hV
  obtain ⟨S,hS,hSV⟩ := hV
  rw [nhds_pi, Filter.mem_pi] at hS
  obtain ⟨I,hI,t,ht,hs⟩ := hS
  refine ⟨hI.toFinset, fun g hg => hVU (hSV (hs ?_))⟩
  intro n hn
  change g.val n ∈ t n
  rw [show g.val n = n from hg ⟨n, hI.mem_toFinset.mpr hn⟩]
  exact mem_of_mem_nhds (ht n)

variable {K : Type v} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction (Aut M) K] [ContinuousSMul (Aut M) K]

private theorem cover (M : Str a) [MulAction (Aut M) K] [ContinuousSMul (Aut M) K]
    (W : Set (K × K)) (hw : IsOpen W) (hd : ∀ x, (x,x) ∈ W) :
    ∃ (D : Finset ℕ) (T : Finset K) (P O : K → Set K),
      (∀ x, ∃ i : T, x ∈ P i) ∧
      (∀ i, O i ×ˢ O i ⊆ W) ∧
      ∀ (i : T) (g : Aut M), (∀ x : D, g.val x = x) →
        ∀ x ∈ P i, g • x ∈ O i := by
  classical
  have localCover (x : K) :
      ∃ (P O : Set K) (U : Set (Aut M)), IsOpen P ∧ x ∈ P ∧ O ×ˢ O ⊆ W ∧
        U ∈ 𝓝 1 ∧ ∀ g ∈ U, ∀ y ∈ P, g • y ∈ O := by
    obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp (hw.mem_nhds (hd x))
    have hc : Continuous (fun p : Aut M × K => p.1 • p.2) := continuous_smul
    have ho : (1 : Aut M) • x ∈ interior (A ∩ B) := by
      rw [one_smul, mem_interior_iff_mem_nhds]
      exact inter_mem hA hB
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp
      ((isOpen_interior.preimage hc).mem_nhds (x := (1,x)) ho)
    refine ⟨interior V, A ∩ B, U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hV,
      fun p hp => hAB ⟨hp.1.1,hp.2.2⟩, hU, ?_⟩
    exact fun g hg y hy => interior_subset (hUV (a := (g,y)) ⟨hg,interior_subset hy⟩)
  choose P O U hp hx hw' hu hm using localCover
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover P hp
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  obtain ⟨D,hD⟩ := finite_control (M := M) (⋂ i : T, U i)
    (iInter_mem.mpr fun i => hu i)
  refine ⟨D,T,P,O,?_,hw',fun i g hg => hm i g (mem_iInter.mp (hD g hg) i)⟩
  intro x
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hT (mem_univ x))
  exact ⟨⟨i,hi⟩,hxi⟩

private def restrictAut (D E : Finset ℕ) (g : Aut M)
    (h : ∀ x : D, g.val x ∈ E) : Emb M D E where
  map := ⟨fun x => ⟨g.val x,h x⟩,
    fun _ _ he => Subtype.ext (g.val.injective (congrArg Subtype.val he))⟩
  rel r t := (smul_eq_iff g.val M M).mp g.property r (fun i => t i)

private theorem mono (hom : Homogeneous M) (ram : Ramsey M)
    (D : Finset ℕ) (F : Finset (Aut M)) {r : ℕ} (hr : 0 < r)
    (color : Aut M → Fin r) :
    ∃ (g : Aut M) (i : Fin r), ∀ f ∈ F, ∃ k : Aut M,
      color k = i ∧ ∀ x : D, k.val x = (g * f⁻¹).val x := by
  classical
  let E := F.biUnion fun f => D.image (fun n => (f⁻¹).val n)
  obtain ⟨H,hH⟩ := ram D E r hr
  let j : Emb M H univ := Emb.incl M (subset_univ _)
  choose ext hext using fun e : Emb M D H => hom D (j.comp e)
  obtain ⟨b,i,hi⟩ := hH (fun e => color (ext e))
  obtain ⟨g,hg⟩ := hom E (j.comp b)
  refine ⟨g,i,?_⟩
  intro f hf
  have h : ∀ x : D, (f⁻¹).val x ∈ E := fun x =>
    Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_image.mpr ⟨x,x.property,rfl⟩⟩
  let e := restrictAut D E (f⁻¹) h
  refine ⟨ext (b.comp e), hi e, fun x => ?_⟩
  exact (hext (b.comp e) x).trans (hg (e.map x)).symm

theorem approxFixed (M : Str a) (hom : Homogeneous M) (ram : Ramsey M)
    {K : Type v} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MulAction (Aut M) K] [ContinuousSMul (Aut M) K]
    (z : K) (F : Finset (Aut M)) (h1 : 1 ∈ F)
    (W : Set (K × K)) (hw : IsOpen W) (hd : ∀ x, (x,x) ∈ W) :
    ∃ y ∈ MulAction.orbit (Aut M) z, ∀ f ∈ F, (y, f • y) ∈ W := by
  classical
  obtain ⟨D,T,P,O,hP,hO,hm⟩ := cover M W hw hd
  choose idx hidx using hP
  letI : Nonempty ↥T := ⟨idx z⟩
  let enc := Fintype.equivFin ↥T
  obtain ⟨g,i,hi⟩ := mono hom ram D F Fintype.card_pos
    (fun k => enc (idx (k⁻¹ • z)))
  have common (f : Aut M) (hf : f ∈ F) : f • (g⁻¹ • z) ∈ O (enc.symm i) := by
    obtain ⟨k,hk,he⟩ := hi f hf
    let q := g * f⁻¹
    have fixD (x : D) : (q⁻¹ * k).val x = x := by
      change q.val.symm (k.val x) = x
      rw [he]
      exact q.val.symm_apply_apply _
    have hp : k⁻¹ • z ∈ P (enc.symm i) := by
      rw [← hk, enc.symm_apply_apply]
      exact hidx _
    have ht := hm (enc.symm i) _ fixD _ hp
    simpa [q, mul_smul] using ht
  refine ⟨g⁻¹ • z, ⟨g⁻¹,rfl⟩, fun f hf => hO (enc.symm i) ⟨?_,common f hf⟩⟩
  simpa using common 1 h1

end PC2D1.FND06.ApproxFixed

