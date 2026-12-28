import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Transverse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

namespace JointTopology.Differential
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.ProductData SmoothManifolds.TransverseHomotopyData
  SmoothManifolds.TransverseHomotopy Filter Topology Set
open private pull pullLocal
  affineTime from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
open private viaMap from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_5
noncomputable section
universe u
local notation "J" => unitInterval
local notation "σ" => Real.smoothTransition
variable {m n k : ℕ} {a b c : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold n b N}

private def step (x : ℝ) : J :=
  ⟨σ x, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
private theorem step_zero {x : ℝ} (h : x ≤ 0) : step x = 0 :=
  Subtype.ext (Real.smoothTransition.zero_of_nonpos h)
private theorem step_one {x : ℝ} (h : 1 ≤ x) : step x = 1 :=
  Subtype.ext (Real.smoothTransition.one_of_one_le h)

private theorem retime {H : J × M → N} (h : IsSmoothPathFamily S T H)
    (r : J → J) (A : ℝ → ℝ) (ha : ContDiff ℝ (⊤ : ℕ∞) A)
    (eq : ∀ t : J, A t.val = (r t).val) :
    IsSmoothPathFamily S T (fun z => H (r z.1,z.2)) := by
  have hr : Continuous r := continuous_induced_rng.mpr (show Continuous (fun t => (r t).val) by
    simp_rw [← eq]
    exact ha.continuous.comp continuous_subtype_val)
  have hc := (hr.comp (continuous_fst (Y := M))).prodMk continuous_snd
  refine ⟨h.1.comp hc,?_⟩
  intro z d hd e he hx hy
  exact pull (h := fun y : J × M => (r y.1,y.2)) (y := z)
    (h.2 (r z.1,z.2) d hd e he hx hy) hc.continuousAt
    (fun y => (y.1.val,(d y.2).val)) (fun w : ℝ × ModelData.Euclidean m => (A w.1,w.2))
    ((ha.comp contDiff_fst).prodMk contDiff_snd) (fun y => Prod.ext (eq y.1) rfl)

set_option maxHeartbeats 900000

private theorem pathLocal {H : J × M → N}
    (h : ∀ z, ∃ G, IsSmoothPathFamily S T G ∧ H =ᶠ[𝓝 z] G) :
    IsSmoothPathFamily S T H := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨G,hg,e⟩ := h z
    exact hg.1.continuousAt.congr e.symm
  intro z d hd e he hx hy
  obtain ⟨G,hg,eq⟩ := h z
  rw [eq.eq_of_nhds] at hy
  obtain ⟨U,ho,hu,F,hF,ef⟩ := hg.2 z d hd e he hx hy
  refine ⟨U,ho,hu,F,hF,?_⟩
  filter_upwards [ef,eq] with y h₁ h₂
  exact h₁.trans (congrArg (fun v => (e v).val) h₂.symm)

private theorem joinRel {f g l : M → N} {A B : J × M → N}
    (ha : IsSmoothHomotopy S T f g A) (hb : IsSmoothHomotopy S T g l B)
    (D : Set M) (ea : ∀ u x, x ∈ D → A (u,x) = f x)
    (eb : ∀ u x, x ∈ D → B (u,x) = f x) :
    ∃ K, IsSmoothHomotopy S T f l K ∧ ∀ u x, x ∈ D → K (u,x) = f x := by
  let L := fun z : J × M => A (step (3*z.1.val),z.2)
  let R := fun z : J × M => B (step (3*z.1.val-2),z.2)
  let K := fun z : J × M => if z.1.val ≤ 1/2 then L z else R z
  have hl : IsSmoothPathFamily S T L :=
    retime ha.1 (fun t => step (3*t.val)) (fun t => σ (3*t)) (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id)) (fun _ => rfl)
  have hr : IsSmoothPathFamily S T R :=
    retime hb.1 (fun t => step (3*t.val-2)) (fun t => σ (3*t-2)) (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)) (fun _ => rfl)
  have eq (z : J × M) (h : 1 ≤ 3*z.1.val) (h' : 3*z.1.val-2 ≤ 0) : L z = R z := by
    dsimp only [L,R]
    rw [step_one h,step_zero h',ha.2.2,hb.2.1]
  refine ⟨K,⟨pathLocal ?_,?_,?_⟩,?_⟩
  · intro z
    have hc : Continuous (fun y : J × M => y.1.val) :=
      continuous_subtype_val.comp continuous_fst
    by_cases h : z.1.val ≤ 1/2
    · refine ⟨L,hl,?_⟩
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
        (show z.1.val < 2/3 by linarith))] with y hy
      change y.1.val < 2/3 at hy
      dsimp only [K]
      split
      · rfl
      · exact (eq y (by linarith) (by linarith)).symm
    · refine ⟨R,hr,?_⟩
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds
        (show 1/3 < z.1.val by linarith))] with y hy
      change 1/3 < y.1.val at hy
      dsimp only [K]
      split
      · exact eq y (by linarith) (by linarith)
      · rfl
  · intro x
    change (if (0 : ℝ) ≤ 1/2 then A (step (3*0),x) else _) = _
    rw [ite_eq_left (by norm_num),step_zero (by norm_num),ha.2.1]
  · intro x
    change (if (1 : ℝ) ≤ 1/2 then _ else B (step (3*1-2),x)) = _
    rw [ite_eq_right (by norm_num),step_one (by norm_num),hb.2.2]
  · intro u x hx
    dsimp only [K]
    split
    · exact ea _ _ hx
    · exact eb _ _ hx

private def flat (t : J) := step (2*t.val-1/2)
private def blend (u t : J) : J :=
  ⟨(1-u.val)*t.val + u.val*(flat t).val,
    add_nonneg (mul_nonneg (sub_nonneg.mpr u.property.2) t.property.1)
      (mul_nonneg u.property.1 (flat t).property.1),
    by nlinarith [mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr u.property.2),
      mul_le_mul_of_nonneg_left (flat t).property.2 u.property.1]⟩

private def mix (u t : ℝ) := (1-u)*t + u*σ (2*t-1/2)
private theorem mixSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => mix p.1 p.2) := by
  unfold mix
  exact ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
    (contDiff_fst.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_snd).sub contDiff_const)))

private theorem interpolate {Q : Manifold (1+m) .halfSpace (J × M)}
    {I : Manifold 1 .halfSpace J}
    (hi : I.smoothStructure.val = AtlasData.maximalExtension (⊤ : ℕ∞) intervalAtlas)
    (hp : IsSmooth Q I Prod.fst) (hq : IsSmooth Q S Prod.snd)
    {H : J × M → N} (h : IsSmoothPathFamily S T H) :
    IsSmoothPathFamily Q T (fun z => H (blend z.1 z.2.1,z.2.2)) := by
  let g := fun z : J × J × M => (blend z.1 z.2.1,z.2.2)
  have hg : Continuous g := by
    refine Continuous.prodMk (continuous_induced_rng.mpr ?_) continuous_snd.snd
    exact mixSmooth.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd.fst))
  refine ⟨h.1.comp hg,?_⟩
  intro z d hd e he hx hy
  obtain ⟨p,hp',ht,_,B,_,hB,_,eb⟩ := affineTime z.2.1
  obtain ⟨q,hq',hw⟩ := S.smoothStructure.property.1.1 z.2.2
  obtain ⟨U,ho,hu,F,hF,ef⟩ := (hp z.2).2 d hd p (intervalAtlas_subset I hi hp') hx ht
  obtain ⟨V,hv,hz,G,hG,eg⟩ := (hq z.2).2 d hd q hq' hx hw
  let D : Set (ℝ × ModelData.Euclidean (1+m)) := Prod.snd ⁻¹' (U ∩ V)
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × ModelData.Euclidean (1+m) => B (F w.2)) D :=
    hB.comp_contDiffOn (hF.comp contDiffOn_snd (fun _ h => h.1))
  refine pullLocal (h := g) (y := z) (h.2 (g z) q hq' e he hw hy) hg.continuousAt
    (fun y => (y.1.val,(d y.2).val))
    (fun w : ℝ × ModelData.Euclidean (1+m) => (mix w.1 (B (F w.2)),G w.2))
    D ((ho.inter hv).preimage continuous_snd) ⟨hu,hz⟩
    ((mixSmooth.comp_contDiffOn (contDiffOn_fst.prodMk hf)).prodMk
      (hG.comp contDiffOn_snd (fun _ h => h.2))) ?_
  filter_upwards [ef.comp_tendsto (continuous_snd.continuousAt (x := z)),
    eg.comp_tendsto (continuous_snd.continuousAt (x := z))] with y ey ey'
  change F (d y.2).val = (p y.2.1).val at ey
  exact Prod.ext (congrArg (mix y.1.val) ((congrArg B ey).trans (eb _))) ey'

private theorem flat_left (t : J) (h : t.val ≤ 1/4) : flat t = 0 :=
  step_zero (by linarith)
private theorem flat_right (t : J) (h : 1-1/4 ≤ t.val) : flat t = 1 :=
  step_one (by linarith)

private theorem edge (u t : J) (h : t = 0 ∨ t = 1) : blend u t = t := by
  apply Subtype.ext
  change (1-u.val)*t.val + u.val*(flat t).val = t.val
  rcases h with rfl | rfl
  · rw [flat_left 0 (by norm_num)]
    ring
  · rw [flat_right 1 (by norm_num)]
    ring

private theorem fiberBoundary {Q : Manifold (1+m) .halfSpace (J × M)}
    (bd : JointTopology.boundary Q = ({0,1} : Set J) ×ˢ univ)
    {s : Set N} {R : Manifold k c s}
    (ht : IsBoundaryless T) (hs : IsClosed s) (hr : IsBoundaryless R)
    (hi : IsSmoothEmbedding R T Subtype.val) [CompactSpace M]
    {G : J × M → N} (hg : IsSmooth Q T G) (tr : IsTransverse Q T R G)
    (bt : IsBoundaryTransverse Q T R G) {f₀ f₁ : M → N}
    (e₀ : ∀ x, G (0,x) = f₀ x) (e₁ : ∀ x, G (1,x) = f₁ x)
    (ne : (G ⁻¹' s).Nonempty) :
    k ≤ n ∧ n - k ≤ 1 + m ∧ IsCompact (G ⁻¹' s) ∧
      ∃ P : Manifold (1 + m - (n - k)) .halfSpace (G ⁻¹' s),
        IsSmoothEmbedding P Q Subtype.val ∧
        JointTopology.boundary P = Subtype.val ⁻¹' (({0} ×ˢ (f₀ ⁻¹' s)) ∪ ({1} ×ˢ (f₁ ⁻¹' s))) := by
  obtain ⟨_,_,P,he,hb,hd,_⟩ := Transverse.preimage Q T R G ht hr hi hg tr bt
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun z => (hg z).1
  refine ⟨(hd ne).1,(hd ne).2.1,(hs.preimage hc).isCompact,P,he,?_⟩
  rw [hb,bd]
  ext ⟨⟨t,x⟩,hx⟩
  change G (t,x) ∈ s at hx
  change ((t = 0 ∨ t = 1) ∧ (x ∈ (univ : Set M))) ↔
    (t = 0 ∧ f₀ x ∈ s) ∨ (t = 1 ∧ f₁ x ∈ s)
  constructor
  · rintro ⟨rfl | rfl,_⟩
    · exact Or.inl ⟨rfl,by rwa [← e₀]⟩
    · exact Or.inr ⟨rfl,by rwa [← e₁]⟩
  · rintro (⟨h,_⟩|⟨h,_⟩)
    · exact ⟨Or.inl h,mem_univ _⟩
    · exact ⟨Or.inr h,mem_univ _⟩

/- TOP02-1.7. Use the closed collars given by the constant parts of the time change. -/
set_option maxHeartbeats 2000000 in
theorem fixedEndpointTransversality : fixedEndpointTransversalityType.{u} := by
  intro m n k a b c M N _ _ S T s R hM hS hT hs hR hi f₀ f₁ H hH h₀ h₁
  obtain ⟨E,I,C,Q,_,se,es,hI,hQ,_⟩ := cylinder_structures_exist S hS
  refine ⟨E,I,C,Q,se,es,hI,hQ,?_⟩
  have bd := cylinder_boundary E I C Q hI hQ
  obtain ⟨hp,hq,hprod,_⟩ := DCoordinates.product.{0,u,u} I E C Q hQ
  have ps : IsSmooth Q S Prod.snd := (DCoordinates.chain Q E S Prod.snd id hq es).1
  have bridge (F : J × M → N) : IsSmooth Q T F ↔ IsSmoothPathFamily S T F := by
    rw [hprod T F,DCoordinates.intervalFamily I hI S T F]
    exact ⟨fun h => DCoordinates.restriction I E T S F id h se,
      fun h => DCoordinates.restriction I S T E F id h es⟩
  let F := fun z : J × M => H (flat z.1,z.2)
  have smoothF : IsSmooth Q T F := (bridge F).mpr
    (retime hH.1 flat (fun t => σ (2*t-1/2)) (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)) (fun _ => rfl))
  have left (t : J) (h : t.val ≤ 1/4) (x : M) : F (t,x) = f₀ x := by
    dsimp only [F]
    rw [flat_left t h,hH.2.1]
  have right (t : J) (h : 1-1/4 ≤ t.val) (x : M) : F (t,x) = f₁ x := by
    dsimp only [F]
    rw [flat_right t h,hH.2.2]
  let D := {z : J × M | z.1.val ≤ 1/4 ∨ 1-1/4 ≤ z.1.val}
  have closed : IsClosed D := by
    have hc : Continuous (fun z : J × M => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact (isClosed_le hc continuous_const).union (isClosed_le continuous_const hc)
  have tr (t : J) (ht : t.val ≤ 1/4 ∨ 1-1/4 ≤ t.val) :
      IsTransverse S T R (fun x => F (t,x)) := by
    rcases ht with h | h
    · rw [funext (left t h)]
      exact h₀
    · rw [funext (right t h)]
      exact h₁
  have slice := cylinder_slice_smooth S E I C Q se hI hQ
  have full : IsTransverseOn Q T R F D := by
    rintro ⟨t,x⟩ ht
    exact viaMap hi (slice t) smoothF x (tr t ht x)
  have face : IsBoundaryTransverseOn Q T R F D := by
    rintro ⟨t,x⟩ ht hx B hB
    have hb (y : M) : (t,y) ∈ SmoothManifolds.intrinsicBoundary Q := by
      change (t,x) ∈ SmoothManifolds.intrinsicBoundary Q at hx
      rw [bd] at hx ⊢
      exact ⟨hx.1,mem_univ _⟩
    have hl := boundary_lift_smooth Q B S hB (fun y => (t,y)) (slice t) hb
    have hf : IsSmooth B T (fun p => F p.val) :=
      (DCoordinates.chain B Q T Subtype.val F hB.1 smoothF).1
    exact viaMap hi hl hf x (tr t ht x)
  obtain ⟨G,_,tg,bg,V,_,sub,eq,B,hB,fixed,_⟩ :=
    relativeTransversality Q T R inferInstance hT hs hR hi F smoothF D closed full face
      univ Filter.univ_mem
  have collars (t : J) (x : M) :
      (t.val ≤ 1/4 → G.val (t,x) = f₀ x) ∧
      (1-1/4 ≤ t.val → G.val (t,x) = f₁ x) :=
    ⟨fun h => (eq (sub (show (t,x) ∈ D from Or.inl h))).trans (left t h x),
     fun h => (eq (sub (show (t,x) ∈ D from Or.inr h))).trans (right t h x)⟩
  have e₀ (x : M) := (collars 0 x).1 (by norm_num)
  have e₁ (x : M) := (collars 1 x).2 (by norm_num)
  refine ⟨G.val,⟨(bridge _).mp G.property,e₀,e₁⟩,⟨1/4,by norm_num,collars⟩,
    G.property,tg,bg,?_,fiberBoundary bd hT hs hR hi G.property tg bg e₀ e₁⟩
  let A := fun z : J × J × M => H (blend z.1 z.2.1,z.2.2)
  have ha : IsSmoothHomotopy Q T H F A := by
    refine ⟨interpolate hI hp ps hH.1,?_,?_⟩
    · rintro ⟨t,x⟩
      have ez : blend 0 t = t := Subtype.ext (by simp [blend])
      exact congrArg (fun r => H (r,x)) ez
    · rintro ⟨t,x⟩
      have ez : blend 1 t = flat t := Subtype.ext (by simp [blend])
      exact congrArg (fun r => H (r,x)) ez
  let Z := {z : J × M | z.1 = 0 ∨ z.1 = 1}
  have ea (u : J) (z : J × M) (hz : z ∈ Z) : A (u,z) = H z :=
    congrArg (fun r => H (r,z.2)) (edge u z.1 hz)
  have eb (u : J) (z : J × M) (hz : z ∈ Z) : B (u,z) = H z := by
    have hd : z ∈ D := by
      rcases hz with h|h
      · exact Or.inl (by rw [h]; norm_num)
      · exact Or.inr (by rw [h]; norm_num)
    exact (fixed u z (sub hd)).trans ((ha.2.2 z).symm.trans (ea 1 z hz))
  obtain ⟨K,hk,ek⟩ := joinRel ha hB Z ea eb
  exact ⟨K,hk,fun u x => ⟨(ek u (0,x) (Or.inl rfl)).trans (hH.2.1 x),
    (ek u (1,x) (Or.inr rfl)).trans (hH.2.2 x)⟩⟩

end
end JointTopology.Differential
