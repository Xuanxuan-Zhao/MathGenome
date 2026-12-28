import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTimeFlow
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Differential
open SmoothManifolds TangentBundleData EvolutionData Set Filter Topology
noncomputable section
universe u v
variable {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N]

private theorem changeFamily {a' b' : ModelKind} {S : Manifold m a M}
    {S' : Manifold m a' M} {T : Manifold n b N} {T' : Manifold n b' N}
    (hs : IsSmooth S' S id) (ht : IsSmooth T T' id)
    {H : unitInterval × M → N} (h : IsSmoothPathFamily S T H) :
    IsSmoothPathFamily S' T' H := by
  refine ⟨h.1,?_⟩
  intro z c hc d hd hx hy
  obtain ⟨e,he,hx'⟩ := S.smoothStructure.property.1.1 z.2
  obtain ⟨f,hf,hy'⟩ := T.smoothStructure.property.1.1 (H z)
  obtain ⟨U,hu,hu₀,A,ha,ea⟩ := (hs z.2).2 c hc e he hx hx'
  obtain ⟨V,hv,hv₀,B,hb,eb⟩ := h.2 z e he f hf hx' hy'
  obtain ⟨W,hw,hw₀,C,hc',ec⟩ := (ht (H z)).2 f hf d hd hy' hy
  let L := fun p : ℝ × Euclidean m => (p.1,A p.2)
  have hl : ContDiffOn ℝ (⊤ : ℕ∞) L (Prod.snd ⁻¹' U) :=
    contDiffOn_fst.prodMk (ha.comp contDiffOn_snd (fun _ h => h))
  let D := (Prod.snd ⁻¹' U) ∩ L ⁻¹' (V ∩ B ⁻¹' W)
  have ho : IsOpen D := hl.continuousOn.isOpen_inter_preimage
    (hu.preimage continuous_snd) (hb.continuousOn.isOpen_inter_preimage hv hw)
  have hld := hl.mono (show D ⊆ Prod.snd ⁻¹' U from inter_subset_left)
  refine ⟨D,ho,⟨hu₀,?_⟩,C ∘ B ∘ L,
    hc'.comp (hb.comp hld (fun _ h => h.2.1)) (fun _ h => h.2.2),?_⟩
  · change (z.1.val,A (c z.2).val) ∈ V ∩ B ⁻¹' W
    rw [ea.eq_of_nhds]
    exact ⟨hv₀,show B (z.1.val,(e z.2).val) ∈ W by rw [eb.eq_of_nhds]; exact hw₀⟩
  · filter_upwards [ea.comp_tendsto (continuousAt_snd (p := z)), eb,
      ec.comp_tendsto (h.1.continuousAt (x := z))] with p hp hq hr
    exact (congrArg (fun y => C (B (p.1.val,y))) hp).trans ((congrArg C hq).trans hr)

private theorem changeEmbedding {S : Manifold m a M} {T : Manifold n b N}
    {E : Manifold n .euclidean N} (ht : IsSmooth T E id) (he : IsSmooth E T id)
    {f : M → N} (h : IsSmoothEmbedding S T f) : IsSmoothEmbedding S E f := by
  have hf : IsSmooth S E f := (DCoordinates.chain S T E f id h.1 ht).1
  refine ⟨hf,h.2.1,?_,h.2.2.2⟩
  intro x
  obtain ⟨h₁,F,G,L,hl,hi⟩ := h.2.2.1 x
  obtain ⟨P⟩ := (DCoordinates.differential E T id he (f x)).1
  let := F.group
  let := F.module
  let := G.group
  let := G.module
  let := P.group
  let := P.module
  obtain ⟨A,ha,_⟩ := (DCoordinates.differential S E f hf x).2 F P
  obtain ⟨B,hb,_⟩ := (DCoordinates.differential E T id he (f x)).2 P G
  have eq := ((DCoordinates.differential S T f h.1 x).2 F G).unique
    ⟨h₁,hl⟩ ((DCoordinates.chain S E T f id hf he).2 x F P G A B ha hb)
  refine ⟨ha.1,F,P,A,ha.2,fun y z hy => hi ?_⟩
  rw [eq]
  exact congrArg B hy

open private Reg Rep realize from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTimeFlow

private theorem flowPath (E : Manifold n .euclidean N)
    (F : EvolutionFamily (univ : Set (ℝ × N))) (s t : ℝ → ℝ)
    (hs : ContDiff ℝ (⊤ : ℕ∞) s) (ht : ContDiff ℝ (⊤ : ℕ∞) t)
    (h : ∀ r : unitInterval, ∀ y, EvolutionSmoothAt E F (t r,s r,y)) :
    IsSmoothPathFamily E E (fun p => evolution F (t p.1,s p.1,p.2)) := by
  let i := fun p : unitInterval × N => (t p.1,s p.1,p.2)
  have hi : Continuous i :=
    (ht.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      ((hs.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  refine ⟨continuous_iff_continuousAt.mpr (fun p =>
    (h p.1 p.2).1.comp (f := i) (hi.continuousAt (x := p))),?_⟩
  intro z e he d hd hx hy
  obtain ⟨U,hu,hu₀,G,hg,eq⟩ := (h z.1 z.2).2 e he d hd hx hy
  let A := fun p : ℝ × Euclidean n => (t p.1,s p.1,p.2)
  have ha : ContDiff ℝ (⊤ : ℕ∞) A :=
    (ht.comp contDiff_fst).prodMk ((hs.comp contDiff_fst).prodMk contDiff_snd)
  exact ⟨A ⁻¹' U,hu.preimage ha.continuous,hu₀,G ∘ A,
    hg.comp ha.contDiffOn (fun _ h => h),eq.comp_tendsto (hi.tendsto z)⟩

set_option maxHeartbeats 1200000 in
theorem isotopyExtension : Contracts.isotopyExtensionType.{u,v} := by
  intro m n a b M N _ _ S T H hS hT h W hw hi
  obtain ⟨E,hte,het⟩ := exists_boundaryless_euclidean_smoothManifold T hT
  have hE : IsEmbeddingIsotopy S E H :=
    ⟨changeFamily (manifoldContDiff_id ⊤ _ S.smoothStructure.property.1) hte h.1,
      fun t => changeEmbedding hte het (h.2 t)⟩
  obtain ⟨C,X,hx,hc,hs,hm⟩ := extendVelocity S E H hS (intrinsicBoundary_euclidean E)
    hE W hw hi
  obtain ⟨B⟩ := TangentBundle.exists_bundle E
  have eqC : B.fiberCoordinates = C := by
    suffices B.fiberCoordinates.equiv = C.equiv by
      generalize B.fiberCoordinates = D at *
      cases D
      cases C
      congr
    funext d hd y hy
    exact TangentBundle.chartCoordinates_unique
      (B.fiberCoordinates.isCoordinates d hd y hy) (C.isCoordinates d hd y hy)
  subst C
  have reg : Reg B X := by
    intro p d hd hp
    obtain ⟨G,hg,he⟩ := hx p d hd hp
    obtain ⟨U,hu,ho,hu₀⟩ := mem_nhds_iff.mp hg
    exact ⟨U,ho,hu₀,G,fun y hy => (show ContDiffAt ℝ (⊤ : ℕ∞) G y from hu hy).contDiffWithinAt,
      he.mono fun q hq hq' => (hq hq').symm⟩
  obtain ⟨Y,hy⟩ := realize reg
  let K := Prod.snd '' closure {p | X p ≠ 0}
  have hk : IsCompact K := hc.image continuous_snd
  have hkw : K ⊆ W := image_subset_iff.mpr hs
  have hz : ∀ t : ℝ, ∀ y ∉ K, ∃ h : (t,y) ∈ (univ : Set (ℝ × N)),
      Y.val ⟨(t,y),h⟩ = 0 := by
    intro t y hny
    refine ⟨mem_univ _,?_⟩
    rw [hy]
    exact Classical.byContradiction fun hn => hny ⟨(t,y),subset_closure hn,rfl⟩
  obtain ⟨F,hf,_,_,hsm,hr,_⟩ := Evolution.evolution_exists E B univ isOpen_univ
    ordConnected_univ univ isOpen_univ (fun _ _ => mem_univ _) Y
  let init := fun (s : unitInterval) (y : N) =>
    (⟨(s.val,y),mem_univ _⟩ : (univ : Set (ℝ × N)))
  have full (s t : unitInterval) (y : N) : t.val ∈ (F.interval (init s y)).carrier :=
    (TimeFlow.support isOpen_univ Y F hf (init s y) (Icc 0 1) ordConnected_Icc
      s.property).2 isCompact_Icc K hk (subset_univ _) (fun r _ => hz r) t.property
  have smooth (s t : unitInterval) (y : N) : EvolutionSmoothAt E F (t.val,s.val,y) :=
    hsm _ ⟨mem_univ _,full s t y⟩
  have ev (s t : unitInterval) (y : N) :
      evolution F (t.val,s.val,y) = F.curve (init s y) t.val := by
    simp [evolution,init]
  have inv (s t : unitInterval) (y : N) :
      evolution F (s.val,t.val,evolution F (t.val,s.val,y)) = y := by
    obtain ⟨_,_,_,hback⟩ := hr (init s y) t.val (full s t y)
    rw [ev s t y,ev t s]
    exact (hback s.val (hf (init s y)).1).trans (hf (init s y)).2.1
  let Φ := fun p : unitInterval × N => evolution F (p.1.val,0,p.2)
  let Ψ := fun p : unitInterval × N => evolution F (0,p.1.val,p.2)
  have hp : IsSmoothPathFamily T T Φ := changeFamily hte het
    (flowPath E F (fun _ => 0) id contDiff_const contDiff_id (smooth 0))
  have hq : IsSmoothPathFamily T T Ψ := changeFamily hte het
    (flowPath E F id (fun _ => 0) contDiff_id contDiff_const (fun t => smooth t 0))
  refine ⟨Φ,⟨hp,fun t => ⟨(DCoordinates.time.2 T T Φ hp).1 t,fun x => Ψ (t,x),
    (DCoordinates.time.2 T T Ψ hq).1 t,inv 0 t,inv t 0⟩,
    fun y => (ev 0 0 y).trans (hf (init 0 y)).2.1⟩,?_,K,hk,hkw,?_⟩
  · intro t x
    let γ := fun r : ℝ => H (projIcc 0 1 zero_le_one r,x)
    have sol : TimeFlow.Solves Y (Icc 0 1) γ := by
      refine ⟨(h.1.1.comp (continuous_projIcc.prodMk continuous_const)).continuousOn,?_⟩
      intro r hr'
      refine ⟨mem_univ _,?_⟩
      have heq : γ r = H (⟨r,hr'⟩,x) := by simp [γ,projIcc_of_mem zero_le_one hr']
      intro d hd
      rw [hy]
      change ∀ hd' : γ r ∈ d.source, HasDerivWithinAt (fun u => (d (γ u)).val)
        (B.fiberCoordinates.equiv d hd (γ r) hd' (X (r,γ r))) (Icc 0 1) r
      rw [heq]
      exact hm (⟨r,hr'⟩,x) d hd
    have hg (s : unitInterval) : γ s.val = H (s,x) := by
      simp [γ,projIcc_of_mem zero_le_one s.property]
    exact (ev 0 t _).trans (((TimeFlow.restriction isOpen_univ Y F hf (init 0 (H (0,x)))
      (Icc 0 1) ordConnected_Icc (0 : unitInterval).property γ sol (hg 0)).2 t.property).trans (hg t))
  · intro t y hny
    exact (ev 0 t y).trans (((TimeFlow.support isOpen_univ Y F hf (init 0 y)
      (Icc 0 1) ordConnected_Icc (0 : unitInterval).property).1
      (fun r _ => hz r y hny)).2 t.val t.property)

end
end JointTopology.Differential
