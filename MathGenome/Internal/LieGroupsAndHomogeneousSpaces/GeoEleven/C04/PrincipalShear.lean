import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.PrincipalShear
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.BundleCharts
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.RegularFiber

open Set Filter MulOpposite
open scoped ContDiff Manifold Topology

namespace GeoEleven

open Specs.GeoEleven.PrincipalShear

section Charts

variable {EB EP EH B P H : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace P] [ChartedSpace EP P]
  [TopologicalSpace H] [ChartedSpace EH H]
  [Group H] [MulAction Hᵐᵒᵖ P]

local notation "IB" => 𝓘(ℝ, EB)
local notation "IP" => 𝓘(ℝ, EP)
local notation "IH" => 𝓘(ℝ, EH)

variable {π : P → B}
variable (d : PrincipalBundleChart (EB := EB) (EP := EP) (EH := EH) H π)

private theorem chart_mem_of_sameFiber {p q : P} (hpq : π p = π q)
    (hp : p ∈ d.chart.source) : q ∈ d.chart.source := by
  rw [d.source_eq] at hp ⊢
  exact show π q ∈ d.baseSet from hpq ▸ hp

private theorem chart_normalizes_action (hover : RightActionOver H π)
    {p q : P} (hpq : π p = π q) (hp : p ∈ d.chart.source) (h : H) :
    op h • p = q ↔ h = (d.chart p).2⁻¹ * (d.chart q).2 := by
  have hq := chart_mem_of_sameFiber d hpq hp
  have hh := chart_mem_of_sameFiber d (hover p h).symm hp
  have hfirst : (d.chart p).1 = (d.chart q).1 :=
    (d.over_base _ hp).trans (hpq.trans (d.over_base _ hq).symm)
  constructor
  · intro he
    have he' := congrArg Prod.snd (d.equivariant p hp h)
    rw [he] at he'
    rw [he']
    simp
  · intro he
    apply d.chart.injOn hh hq
    rw [d.equivariant p hp h, he]
    exact Prod.ext hfirst (by simp)

private theorem principalBundle_unique_smul
    (hπ : SmoothPrincipalBundle (EB := EB) (EP := EP) (EH := EH) H π)
    {p q : P} (hpq : π p = π q) : ∃! h : H, op h • p = q := by
  obtain ⟨d, hd⟩ := hπ.2.2.2.2 (π p)
  have hp : p ∈ d.chart.source := by rw [d.source_eq]; exact hd
  let a := (d.chart p).2⁻¹ * (d.chart q).2
  exact ⟨a, (chart_normalizes_action d hπ.2.2.2.1 hpq hp a).2 rfl,
    fun h hh => (chart_normalizes_action d hπ.2.2.2.1 hpq hp h).1 hh⟩

end Charts

theorem principalBundleSubmersion : principalBundleSubmersionType := by
  intro EB EP EH _ _ _ _ _ _ _ _ _ B P H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π hπ
  refine ⟨hπ.2.1, hπ.1, ?_⟩
  intro p
  obtain ⟨d, hd⟩ := hπ.2.2.2.2 (π p)
  have hp : p ∈ d.chart.source := by rw [d.source_eq]; exact hd
  let t : B → B × H := fun b => (b, (d.chart p).2)
  let s : B → P := d.chart.symm ∘ t
  have ht : MapsTo t d.baseSet d.chart.target := by
    intro b hb
    rw [d.target_eq]
    exact ⟨hb, mem_univ _⟩
  have htp : t (π p) = d.chart p := Prod.ext (d.over_base _ hp).symm rfl
  have hsp : s (π p) = p := by
    change d.chart.symm (t (π p)) = p
    rw [htp, d.chart.left_inv hp]
  have hs : ContMDiffAt 𝓘(ℝ, EB) 𝓘(ℝ, EP) ∞ s (π p) := by
    have htSmooth : ContMDiff 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, EH)) ∞ t :=
      contMDiff_id.prodMk contMDiff_const
    exact ((d.smooth_invFun.comp htSmooth.contMDiffOn ht) _ hd).contMDiffAt
      (d.baseSet.isOpen.mem_nhds hd)
  have hid : π ∘ s =ᶠ[𝓝 (π p)] id := by
    filter_upwards [d.baseSet.isOpen.mem_nhds hd] with b hb
    have htarget := ht hb
    have hsource := d.chart.map_target htarget
    exact (d.over_base (s b) hsource).symm.trans
      (congrArg Prod.fst (d.chart.right_inv htarget))
  have hcomp := mfderiv_comp_of_eq (x := π p) (y := p)
    (hπ.1.contMDiffAt.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)) hsp
  rw [hid.mfderiv_eq, mfderiv_id] at hcomp
  intro v
  refine ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EP) s (π p) v, ?_⟩
  have he := (DFunLike.congr_fun hcomp v).symm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at he
  change (mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EB) π p) _ = (v : EB)
  change mfderiv 𝓘(ℝ, EP) 𝓘(ℝ, EB) π (s (π p)) _ = (v : EB) at he
  rwa [mfderiv_congr_point hsp] at he

section Smooth

variable {EB EP EH : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
  {B P H : Type*}
  [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [ChartedSpace EB B]
  [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [ChartedSpace EP P]
  [TopologicalSpace H] [T2Space H] [SecondCountableTopology H] [ChartedSpace EH H]
  [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EP) ∞ P]
  [Group H] [LieGroup 𝓘(ℝ, EH) ∞ H] [MulAction Hᵐᵒᵖ P]

local notation "IB" => 𝓘(ℝ, EB)
local notation "IP" => 𝓘(ℝ, EP)
local notation "IH" => 𝓘(ℝ, EH)

variable {π : P → B}

omit [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EP] [FiniteDimensional ℝ EH]
  [T2Space B] [SecondCountableTopology B] [T2Space P] [SecondCountableTopology P]
  [T2Space H] [SecondCountableTopology H] [IsManifold 𝓘(ℝ, EB) ∞ B]
  [IsManifold 𝓘(ℝ, EP) ∞ P] in
private theorem smooth_division_formula {X EX : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace X] [ChartedSpace EX X]
    {f g : X → P} {x : X}
    (hf : ContMDiffAt 𝓘(ℝ, EX) IP ∞ f x) (hg : ContMDiffAt 𝓘(ℝ, EX) IP ∞ g x)
    (d : PrincipalBundleChart (EB := EB) (EP := EP) (EH := EH) H π)
    (hfx : f x ∈ d.chart.source) (hgx : g x ∈ d.chart.source) :
    ContMDiffAt 𝓘(ℝ, EX) IH ∞
      (fun y => (d.chart (f y)).2⁻¹ * (d.chart (g y)).2) x := by
  have hAt (p : P) (hp : p ∈ d.chart.source) :
      ContMDiffAt IP ((IB).prod IH) ∞ d.chart p :=
    (d.smooth_toFun p hp).contMDiffAt (d.chart.open_source.mem_nhds hp)
  exact ((hAt _ hfx).comp x hf).snd.inv.mul (((hAt _ hgx).comp x hg).snd)

theorem principalBundleShear : principalBundleShearType := by
  intro EB EP EH _ _ _ _ _ _ _ _ _ B P H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π hπ
  unfold Specs.GeoEleven.PrincipalShear.principalBundleShear
  let S : Set (P × P) := {z | π z.1 = π z.2}
  let : ChartedSpace (EP × EP) (P × P) := prodChartedSpace EP P EP P
  have : IsManifold 𝓘(ℝ, EP × EP) ∞ (P × P) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod P P
  obtain ⟨c, hslice, hm, hemb, _⟩ :=
    submersionFiberProduct π hπ.1 (principalBundleSubmersion π hπ).2.2
  let : ChartedSpace (PairModel EP EB) S := c
  have : IsManifold 𝓘(ℝ, PairModel EP EB) ∞ S := hm
  let shear : P × H → S := fun z =>
    ⟨(z.1, op z.2 • z.1), (hπ.2.2.2.1 z.1 z.2).symm⟩
  have huniq (z : S) : ∃! h : H, op h • z.val.1 = z.val.2 :=
    principalBundle_unique_smul hπ z.property
  let δ : S → H := fun z => (huniq z).exists.choose
  have hδ (z : S) : op (δ z) • z.val.1 = z.val.2 := (huniq z).exists.choose_spec
  have hδchart (d : PrincipalBundleChart (EB := EB) (EP := EP) (EH := EH) H π)
      (z : S) (hz : z.val.1 ∈ d.chart.source) :
      δ z = (d.chart z.val.1).2⁻¹ * (d.chart z.val.2).2 :=
    (chart_normalizes_action d hπ.2.2.2.1 z.property hz _).1 (hδ z)
  have hinc : ContMDiff 𝓘(ℝ, PairModel EP EB) (𝓘(ℝ, EP).prod 𝓘(ℝ, EP)) ∞ (Subtype.val : S → P × P) := by
    rw [← modelWithCornersSelf_prod]
    exact hemb.1.1
  have hsmooth : ContMDiff 𝓘(ℝ, PairModel EP EB) 𝓘(ℝ, EH) ∞ δ := by
    intro z
    obtain ⟨d, hd⟩ := hπ.2.2.2.2 (π z.val.1)
    have hz : z.val.1 ∈ d.chart.source := by rw [d.source_eq]; exact hd
    have hq := chart_mem_of_sameFiber d z.property hz
    apply (smooth_division_formula (hinc.fst z) (hinc.snd z) d hz hq).congr_of_eventuallyEq
    filter_upwards [(hinc.fst.continuous.continuousAt.preimage_mem_nhds
      (d.chart.open_source.mem_nhds hz))] with w hw
    exact hδchart d w hw
  have hs : ContMDiff (𝓘(ℝ, EP).prod 𝓘(ℝ, EH)) 𝓘(ℝ, PairModel EP EB) ∞ shear := by
    intro z
    rw [← modelWithCornersSelf_prod]
    let : ChartedSpace (EP × EH) (P × H) := prodChartedSpace EP P EH H
    have : IsManifold 𝓘(ℝ, EP × EH) ∞ (P × H) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod P H
    apply embeddedSliceFactor (F := EP × EH) hslice shear z
    simp only [modelWithCornersSelf_prod]
    exact (contMDiff_fst.prodMk hπ.2.2.1).contMDiffAt
  let e : (P × H) ≃ₘ⟮𝓘(ℝ, EP).prod 𝓘(ℝ, EH), 𝓘(ℝ, PairModel EP EB)⟯ S :=
    { toFun := shear
      invFun := fun z => (z.val.1, δ z)
      left_inv := by
        intro z
        exact Prod.ext (show (shear z).val.1 = z.1 from rfl)
          ((huniq (shear z)).unique (hδ (shear z)) rfl)
      right_inv := by
        intro z
        exact Subtype.ext (Prod.ext rfl (hδ z))
      contMDiff_toFun := hs
      contMDiff_invFun := hinc.fst.prodMk hsmooth }
  exact ⟨c, hslice, hm, hemb, e, fun _ => rfl, hsmooth, huniq, hδ, hδchart⟩

theorem principalBundleFiber : principalBundleFiberType := by
  intro EB EP EH _ _ _ _ _ _ _ _ _ B P H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π hπ b
  unfold Specs.GeoEleven.PrincipalShear.principalBundleFiber
  let S := π ⁻¹' {b}
  obtain ⟨p₀, hp₀⟩ := hπ.2.1 b
  obtain ⟨c, hslice, hm, hemb, _⟩ :=
    regularFiber π b hπ.1 (fun p => (principalBundleSubmersion π hπ).2.2 p.val)
  let : ChartedSpace (FiberModel EP EB) S := c
  have : IsManifold 𝓘(ℝ, FiberModel EP EB) ∞ S := hm
  have huniq (p q : S) : ∃! h : H, op h • p.val = q.val :=
    principalBundle_unique_smul hπ (p.property.trans q.property.symm)
  let act : S × H → S := fun z =>
    ⟨op z.2 • z.1.val, (hπ.2.2.2.1 _ _).trans z.1.property⟩
  have hact : ContMDiff (𝓘(ℝ, FiberModel EP EB).prod 𝓘(ℝ, EH)) 𝓘(ℝ, FiberModel EP EB) ∞ act := by
    intro z
    rw [← modelWithCornersSelf_prod]
    let : ChartedSpace (FiberModel EP EB × EH) (S × H) :=
      prodChartedSpace (FiberModel EP EB) S EH H
    have : IsManifold 𝓘(ℝ, FiberModel EP EB × EH) ∞ (S × H) := by
      rw [modelWithCornersSelf_prod]
      exact IsManifold.prod S H
    apply embeddedSliceFactor (F := FiberModel EP EB × EH) hslice act z
    rw [modelWithCornersSelf_prod]
    exact (hπ.2.2.1.comp ((hemb.1.1.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt
  refine ⟨⟨⟨p₀, hp₀⟩⟩, c, hslice, hm, hemb, hact, huniq, ?_⟩
  intro p
  obtain ⟨d, hd⟩ := hπ.2.2.2.2 b
  have hmem (q : S) : q.val ∈ d.chart.source := by
    rw [d.source_eq]
    exact show π q.val ∈ d.baseSet from (show π q.val = b from q.property).symm ▸ hd
  let δ : S → H := fun q => (d.chart p.val).2⁻¹ * (d.chart q.val).2
  have hδ (q : S) : op (δ q) • p.val = q.val :=
    (chart_normalizes_action d hπ.2.2.2.1 (p.property.trans q.property.symm) (hmem p) _).2 rfl
  let e : H ≃ₘ⟮𝓘(ℝ, EH), 𝓘(ℝ, FiberModel EP EB)⟯ S :=
    { toFun := fun h => act (p, h)
      invFun := δ
      left_inv := fun h => (huniq p (act (p, h))).unique (hδ _) rfl
      right_inv := fun q => Subtype.ext (hδ q)
      contMDiff_toFun := hact.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := fun q =>
        smooth_division_formula contMDiffAt_const (hemb.1.1 q) d (hmem p) (hmem q) }
  refine ⟨e, fun _ => rfl, ?_, ?_⟩
  · intro h k
    exact (op_smul_op_smul p.val h k).symm
  · intro f hf q
    have hp : p.val ∈ f.chart.source := by
      rw [f.source_eq]
      exact show π p.val ∈ f.baseSet from (show π p.val = b from p.property).symm ▸ hf
    exact (chart_normalizes_action f hπ.2.2.2.1 (p.property.trans q.property.symm) hp _).1 (hδ q)

end Smooth
end GeoEleven
