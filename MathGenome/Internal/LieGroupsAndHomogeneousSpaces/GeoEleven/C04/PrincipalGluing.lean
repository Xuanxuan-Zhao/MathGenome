import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.PrincipalGluing
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.BundleGluing

open Set Topology TopologicalSpace MulOpposite
open scoped ContDiff Manifold

namespace GeoEleven.PrincipalGluing

open Specs.GeoEleven.BundleGluing Specs.GeoEleven.BundleCharts
open Specs.GeoEleven.PrincipalGluing GeoEleven.BundleGluing

variable {B H ι : Type*} [TopologicalSpace B] [Group H] {U : ι → Opens B}
  (g : ∀ i j, (U i ⊓ U j : Opens B) → H)
  (hId : ∀ i (b : U i), g i i ⟨b, b.property, b.property⟩ = 1)
  (hComp : ∀ i j k {b : B} (hi : b ∈ U i) (hj : b ∈ U j) (hk : b ∈ U k),
    g i j ⟨b, hi, hj⟩ * g j k ⟨b, hj, hk⟩ = g i k ⟨b, hi, hk⟩)

local notation "Dg" => leftMultiplicationCocycle g hId hComp

private def rightMul (k : H) : TotalSpace Dg → TotalSpace Dg :=
  Quotient.lift (fun x : LocalProducts U H => includeProduct Dg x.1 (x.2.1, x.2.2 * k))
    (by
      rintro ⟨i, b, h⟩ ⟨j, c, l⟩ ⟨hj, hb, he⟩
      apply Quotient.sound
      refine ⟨hj, hb, ?_⟩
      change g j i ⟨b, hj, b.property⟩ * h = l at he
      change g j i ⟨b, hj, b.property⟩ * (h * k) = l * k
      exact (mul_assoc _ _ _).symm.trans (congrArg (· * k) he))

@[instance_reducible]
private def rightAction : MulAction Hᵐᵒᵖ (TotalSpace Dg) where
  smul k := rightMul g hId hComp k.unop
  one_smul q := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change includeProduct Dg x.1 (x.2.1, x.2.2 * 1) = includeProduct Dg x.1 x.2
      rw [mul_one]
  mul_smul a b q := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change includeProduct Dg x.1 (x.2.1, x.2.2 * (b.unop * a.unop)) =
        includeProduct Dg x.1 (x.2.1, x.2.2 * b.unop * a.unop)
      rw [mul_assoc]

private theorem transition_smooth
    {EB EH : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH] [TopologicalSpace H]
    [ChartedSpace EB B] [ChartedSpace EH H] [LieGroup 𝓘(ℝ, EH) ∞ H]
    (hg : ∀ i j, ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EH) ∞ (g i j)) (i j : ι) :
    ContMDiffOn (𝓘(ℝ, EB).prod 𝓘(ℝ, EH)) (𝓘(ℝ, EB).prod 𝓘(ℝ, EH)) ∞
      (transition Dg i j) (Prod.fst ⁻¹' ((U i : Set B) ∩ U j)) := by
  classical
  let f (b : B) := if h : b ∈ U i ⊓ U j then g i j ⟨b, h⟩ else 1
  have hf (b : (U i ⊓ U j : Opens B)) : f b = g i j b := dite_eq_left b.property
  have hfOn : ContMDiffOn 𝓘(ℝ, EB) 𝓘(ℝ, EH) ∞ f ((U i : Set B) ∩ U j) := by
    intro b hb
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (U := U i ⊓ U j) (x := ⟨b, hb⟩)).mp
    simpa only [hf] using (hg i j ⟨b, hb⟩)
  refine (contMDiff_fst.contMDiffOn.prodMk
    ((hfOn.comp contMDiff_fst.contMDiffOn (fun _ hp => hp)).mul
      contMDiff_snd.contMDiffOn)).congr ?_
  intro p hp
  rw [transition_apply Dg i j p hp]
  change (p.1, g i j ⟨p.1, hp⟩ * p.2) = (p.1, f p.1 * p.2)
  rw [hf ⟨p.1, hp⟩]

theorem principalGluing : principalGluingType := by
  intro B H ι EB EH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U cover g hId hComp hg
  let D := leftMultiplicationCocycle g hId hComp
  let P := TotalSpace D
  let π : P → B := projection D
  obtain ⟨hT2, hSC, C, hM, hπ, hBundle, c, hcBase, hcInv, hcTrans⟩ :=
    smoothGluing D cover (transition_smooth g hId hComp hg)
  let _ : ChartedSpace (EB × EH) P := C
  let _ : MulAction Hᵐᵒᵖ P := rightAction g hId hComp
  have hAct (i : ι) (b : U i) (h k : H) :
      op k • includeProduct D i (b, h) = includeProduct D i (b, h * k) := rfl
  have hOver : RightActionOverValue H π := by
    intro q k
    induction q using Quotient.inductionOn with
    | _ x => rfl
  have hTarget (i : ι) (b : U i) (h : H) : (b.val, h) ∈ (c i).chart.target := by
    rw [(c i).target_eq, hcBase]
    exact ⟨b.property, mem_univ _⟩
  have hForward (i : ι) (b : U i) (h : H) :
      (c i).chart (includeProduct D i (b, h)) = (b.val, h) := by
    rw [← hcInv i (b, h)]
    exact (c i).chart.right_inv (hTarget i b h)
  have hRep (i : ι) {q : P} (hq : q ∈ (c i).chart.source) :
      ∃ b : U i, q = includeProduct D i (b, (c i).chart q |>.2) := by
    have ht := (c i).chart.map_source hq
    rw [(c i).target_eq, hcBase] at ht
    let b : U i := ⟨((c i).chart q).1, ht.1⟩
    refine ⟨b, ?_⟩
    rw [← hcInv i (b, ((c i).chart q).2)]
    exact ((c i).chart.left_inv hq).symm
  have hEquiv (i : ι) (q : P) (hq : q ∈ (c i).chart.source) (k : H) :
      (c i).chart (op k • q) = (((c i).chart q).1, ((c i).chart q).2 * k) := by
    obtain ⟨b, hb⟩ := hRep i hq
    conv_lhs => rw [hb, hAct, hForward]
    have hBase : b.val = ((c i).chart q).1 :=
      congrArg Prod.fst ((hForward i b ((c i).chart q).2).symm.trans
        (congrArg (c i).chart hb.symm))
    exact Prod.ext hBase rfl
  let cP (i : ι) : PrincipalBundleChart (EB := EB) (EP := EB × EH) (EH := EH) H π :=
    { toBundleChart := c i, equivariant := hEquiv i }
  have hSource (i : ι) {q : P} (hi : π q ∈ U i) : q ∈ (c i).chart.source := by
    rw [(c i).source_eq, hcBase]
    exact hi
  have hSmoothAct : Specs.GeoEleven.SmoothActions.SmoothRightActionValue
      (E := EH) (G := H) (M := P) 𝓘(ℝ, EB × EH) := by
    intro x
    obtain ⟨i, hi⟩ := cover (π x.1)
    let S : Set (P × H) := Prod.fst ⁻¹' (c i).chart.source
    have hOpen : IsOpen S := (c i).chart.open_source.preimage continuous_fst
    have hx : x ∈ S := hSource i hi
    let I := 𝓘(ℝ, EB × EH).prod 𝓘(ℝ, EH)
    let J := 𝓘(ℝ, EB).prod 𝓘(ℝ, EH)
    have hFst : ContMDiffAt I 𝓘(ℝ, EB × EH) ∞ Prod.fst x :=
      contMDiff_fst.contMDiffAt
    have hSnd : ContMDiffAt I 𝓘(ℝ, EH) ∞ Prod.snd x :=
      contMDiff_snd.contMDiffAt
    have hcAt : ContMDiffAt I J ∞ (fun y : P × H => (c i).chart y.1) x :=
      ((c i).smooth_toFun.contMDiffAt
        ((c i).chart.open_source.mem_nhds (hSource i hi))).comp x hFst
    have hCoord : ContMDiffAt I J ∞
        (fun y : P × H => (((c i).chart y.1).1, ((c i).chart y.1).2 * y.2)) x :=
      (contMDiff_fst.contMDiffAt.comp x hcAt).prodMk
        ((contMDiff_snd.contMDiffAt.comp x hcAt).mul hSnd)
    have ht : (((c i).chart x.1).1, ((c i).chart x.1).2 * x.2) ∈ (c i).chart.target := by
      have hm := (c i).chart.map_source (hSource i hi)
      rw [(c i).target_eq] at hm ⊢
      exact ⟨hm.1, mem_univ _⟩
    refine ((c i).smooth_invFun.contMDiffAt ((c i).chart.open_target.mem_nhds ht)
      |>.comp x hCoord).congr_of_eventuallyEq ?_
    filter_upwards [hOpen.mem_nhds hx] with y hy
    change op y.2 • y.1 = (c i).chart.symm
      (((c i).chart y.1).1, ((c i).chart y.1).2 * y.2)
    rw [← hEquiv i y.1 hy y.2, (c i).chart.left_inv]
    rw [(c i).source_eq]
    change π (op y.2 • y.1) ∈ (c i).baseSet
    rw [hOver y.1 y.2]
    change y.1 ∈ (c i).chart.source at hy
    rw [(c i).source_eq] at hy
    exact hy
  refine ⟨hT2, hSC, C, hM, inferInstance, hAct, ?_, ?_, ?_, ?_⟩
  · refine ⟨hπ, (hBundle ⟨1⟩).2.1, hSmoothAct, hOver, fun b => ?_⟩
    obtain ⟨i, hi⟩ := cover b
    exact ⟨cP i, hcBase i ▸ hi⟩
  · refine ⟨cP, hcBase, fun i b h => hcInv i (b, h), fun i j b h => ?_⟩
    exact (hcTrans i j (b.val, h) b.property).trans (transition_apply D i j _ b.property)
  · intro i
    refine ⟨?_, fun _ => rfl⟩
    have hMap : ContMDiff 𝓘(ℝ, EB) (𝓘(ℝ, EB).prod 𝓘(ℝ, EH)) ∞
        (fun b : U i => (b.val, (1 : H))) :=
      contMDiff_subtype_val.prodMk contMDiff_const
    intro b
    refine ((c i).smooth_invFun.contMDiffAt ((c i).chart.open_target.mem_nhds
      (hTarget i b 1)) |>.comp b hMap.contMDiffAt).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun z => (hcInv i (z, 1)).symm
  · intro i j b h
    change includeProduct D j (⟨b, b.property.2⟩, 1) =
      op h • includeProduct D i (⟨b, b.property.1⟩, 1) ↔ h = g i j b
    rw [hAct, one_mul]
    have he := include_change D i j b (1 : H)
    change includeProduct D j (⟨b, b.property.2⟩, 1) =
      includeProduct D i (⟨b, b.property.1⟩, g i j b * 1) at he
    rw [mul_one] at he
    rw [he]
    constructor
    · intro hh
      have eq := congrArg (c i).chart hh
      rw [hForward, hForward] at eq
      exact (congrArg Prod.snd eq).symm
    · rintro rfl
      rfl

end GeoEleven.PrincipalGluing
