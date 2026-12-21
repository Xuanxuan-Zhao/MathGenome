import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricConverse
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.TransvectionAction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.TransitiveOrbit
import Batteries.Tactic.OpenPrivate

open Set Filter
open scoped ContDiff Manifold Topology

namespace GeoEleven.SymmetricConverse

open Specs.GeoEleven.SymmetricConverse
open Specs.GeoEleven.ComponentGeneration Specs.GeoEleven.GlobalSymmetryDefs
open Specs.GeoEleven.IsometryFrames Specs.GeoEleven.RiemannianDefs

open private symmetryJet from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.SymmetricComplete
open private differential differential_trans from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.TransvectionJets

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IM" => 𝓘(ℝ, E)
local notation "Metric" => RiemannianMetricData (M := M) IM

private theorem commute_of_fixes {g : Metric} [Group (isometryGroupValue g)]
    (hmul : ∀ f k : isometryGroupValue g, (f * k).val = k.val.trans f.val)
    {o : M} {s k : isometryGroupValue g}
    (hs : IsPointSymmetryValue g o s) (hk : k.val o = o) : s * k = k * s := by
  obtain ⟨hso, hds⟩ := symmetryJet hs
  apply IsometryRigidity.eqOfFirstJet g _ _ o
  · rw [hmul, hmul]
    change s.val (k.val o) = k.val (s.val o)
    rw [hk, hso, hk]
  · rw [hmul, hmul]
    change differential (E := E) (k.val.trans s.val) o =
      differential (E := E) (s.val.trans k.val) o
    rw [differential_trans, differential_trans, hk, hso]
    change differential (E := E) s.val o = -ContinuousLinearMap.id ℝ E at hds
    rw [hds]
    ext v
    simp

omit [SecondCountableTopology M] [ConnectedSpace M] in
/-- A connected component containing an isolated fixed point has constant
image under any continuous map into the fixed set. -/
private theorem fixed_on_component {X : Type*} [TopologicalSpace X] {f : X → M}
    {s : M → M} {o : M} {x₀ : X} (hf : Continuous f) (h₀ : f x₀ = o)
    (hfix : ∀ x, s (f x) = f x) (hiso : ∀ᶠ y in 𝓝 o, s y = y → y = o) :
    ∀ x ∈ connectedComponent x₀, f x = o := by
  let V := f ⁻¹' ({o} : Set M)
  have hV : IsClopen V := by
    refine ⟨isClosed_singleton.preimage hf, isOpen_iff_mem_nhds.mpr ?_⟩
    intro x hx
    change f x = o at hx
    have hn : Tendsto f (𝓝 x) (𝓝 o) := hx ▸ hf.continuousAt
    filter_upwards [hn.eventually hiso] with y hy
    exact hy (hfix y)
  intro x hx
  exact hV.connectedComponent_subset (show x₀ ∈ V from h₀) hx

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] in
private theorem pullbackMetric_invariant {B Q : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace Q] [ChartedSpace B Q] [IsManifold 𝓘(ℝ, B) ∞ Q]
    {g : Metric} {b : RiemannianMetricData (M := Q) 𝓘(ℝ, B)}
    (e : Diffeomorph 𝓘(ℝ, B) IM Q M ∞) (hb : b.inner = pullbackTangentFormValue e g.inner)
    (f : Diffeomorph IM IM M M ∞) (hf : pullbackTangentFormValue f g.inner = g.inner)
    (a : Q → Q) (hequiv : ∀ q, e (a q) = f (e q)) :
    pullbackTangentFormValue (I := 𝓘(ℝ, B)) (J := 𝓘(ℝ, B)) a b.inner = b.inner := by
  have hef : (⇑e ∘ a) = ⇑f ∘ ⇑e := funext (hequiv)
  have ha : a = ⇑e.symm ∘ (⇑f ∘ ⇑e) := by
    funext q
    change a q = e.symm (f (e q))
    rw [← hequiv q, e.symm_apply_apply]
  have haDiff : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ a := by
    rw [ha]
    exact e.symm.contMDiff.comp (f.contMDiff.comp e.contMDiff)
  funext q
  ext u v
  have hchain : (show B →L[ℝ] E from (mfderiv 𝓘(ℝ, B) IM e (a q)).comp
      (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) a q)) =
    (mfderiv IM IM f (e q)).comp (mfderiv 𝓘(ℝ, B) IM e q) := by
    calc
      _ = (show B →L[ℝ] E from mfderiv 𝓘(ℝ, B) IM (⇑e ∘ a) q) :=
        (mfderiv_comp q (e.mdifferentiable (by simp) (a q))
          (haDiff.mdifferentiable (by simp) q)).symm
      _ = _ := by
        rw [hef]
        exact mfderiv_comp q (f.mdifferentiable (by simp) (e q)) (e.mdifferentiable (by simp) q)
  rw [hb]
  change g.inner (e (a q)) ((mfderiv 𝓘(ℝ, B) IM e (a q)).comp
    (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) a q) u) ((mfderiv 𝓘(ℝ, B) IM e (a q)).comp
    (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) a q) v) =
    g.inner (e q) (mfderiv 𝓘(ℝ, B) IM e q u) (mfderiv 𝓘(ℝ, B) IM e q v)
  -- Tangent vectors have the same underlying model before and after rewriting the base.
  let L : B →L[ℝ] E := (mfderiv 𝓘(ℝ, B) IM e (a q)).comp (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, B) a q)
  change g.inner (e (a q)) (L u) (L v) = _
  change L = (mfderiv IM IM f (e q)).comp (mfderiv 𝓘(ℝ, B) IM e q) at hchain
  rw [hchain, show e (a q) = f (e q) from hequiv q]
  exact congrArg (fun T => T (e q) (mfderiv 𝓘(ℝ, B) IM e q u)
    (mfderiv 𝓘(ℝ, B) IM e q v)) hf

set_option maxHeartbeats 600000 in
theorem symmetricConverse : symmetricConverseType := by
  intro E M _ _ _ _ _ _ _ _ _ g hsymmetric
  refine ⟨SymmetricComplete.complete hsymmetric, ?_⟩
  let Iso := isometryGroupValue g
  letI : TopologicalSpace Iso := isometryCompactOpenTopologyValue g
  obtain ⟨A, charts, ops, hLie, ho, hA, hM, hT, hSc, hGLie, hone, hmul, hinv,
    heval, hGeval, htrans, hfamily⟩ := TransvectionAction.transvectionAction g hsymmetric
  letI := charts
  letI := ops
  let := hLie
  let := hA
  let := hM
  let := hT
  let := hSc
  let G := component A Iso
  let U : TopologicalSpace.Opens Iso := ⟨G, ho⟩
  letI : ChartedSpace A G := U.instChartedSpace
  let := hGLie
  let : SecondCountableTopology G := TopologicalSpace.Subtype.secondCountableTopology (G : Set Iso)
  obtain ⟨⟨hGManifold, _⟩, hsub⟩ := identityComponent_openLieGroup (E := A) (G := Iso) ho
  let := hGManifold
  letI : MulAction G M :=
    { smul := fun k p => k.val.val p
      one_smul := fun p => by
        change (1 : Iso).val p = p
        rw [hone]
        rfl
      mul_smul := fun k l p => by
        change (k.val * l.val).val p = k.val.val (l.val.val p)
        rw [hmul]
        rfl }
  have hact : ContMDiffSMul 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ G M := ⟨hGeval⟩
  let : MulAction.IsPretransitive G M := ⟨htrans⟩
  refine ⟨A, charts, ops, hLie, ho, hA, hM, hT, hSc, hGLie, hone, hmul, hinv, heval,
    hfamily, inferInstance, fun _ _ => rfl, hact, inferInstance, ?_⟩
  intro o
  let H := MulAction.stabilizer G o
  let Q := G ⧸ H
  let orbit : G → M := fun k => k • o
  have hcOrbit : Continuous orbit := (hGeval.comp (contMDiff_id.prodMk contMDiff_const)).continuous
  refine ⟨isClosed_singleton.preimage hcOrbit, ?_, ?_⟩
  · intro s hs
    have hso : s.val o = o := (symmetryJet hs).1
    have hsInv := SymmetricComplete.pointSymmetry_involutive hs
    have hsq : s * s = 1 := by
      apply Subtype.ext
      rw [hmul, hone]
      ext p
      exact hsInv p
    have hinvS : s⁻¹ = s := inv_eq_of_mul_eq_one_right hsq
    have hnormal := identityComponent_normal (E := A) (G := Iso)
    let conj (k : G) : G :=
      ⟨s * k.val * s, by
        simpa only [hinvS] using hnormal.conj_mem k.val k.property s⟩
    have hconj : Function.Involutive conj := by
      intro k
      apply Subtype.ext
      change s * (s * k.val * s) * s = k.val
      calc
        _ = (s * s) * k.val * (s * s) := by simp only [mul_assoc]
        _ = _ := by simp [hsq]
    let σ : MulAut G :=
      { toFun := conj
        invFun := conj
        left_inv := hconj
        right_inv := hconj
        map_mul' := fun k l => by
          apply Subtype.ext
          change s * (k.val * l.val) * s = s * k.val * s * (s * l.val * s)
          calc
            _ = s * k.val * (s * s) * l.val * s := by simp [hsq, mul_assoc]
            _ = _ := by simp only [mul_assoc] }
    have hsmooth : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ σ :=
      (ContMDiff.subtypeVal_comp_iff U conj).mp ((contMDiff_const.mul hsub).mul contMDiff_const)
    refine ⟨σ, hconj, hsmooth, fun _ => rfl, ?_, ?_⟩
    · let K := σ.toMonoidHom.eqLocus (MonoidHom.id G)
      have hOne : (1 : G) ∈ K := K.one_mem
      have hOrbitFixed (k : K) : s.val (orbit k.val) = orbit k.val := by
        have he : s * k.val.val * s = k.val.val := congrArg Subtype.val
          (show σ k.val = k.val from k.property)
        have happ := congrArg (fun f : Iso => f.val o) he
        rw [hmul, hmul] at happ
        change s.val (k.val.val.val (s.val o)) = k.val.val.val o at happ
        rwa [hso] at happ
      have h₀ : orbit (1 : K).val = o := one_smul G o
      have hall := fixed_on_component (hcOrbit.comp continuous_subtype_val) h₀ hOrbitFixed
        (SymmetricComplete.pointSymmetry_isolated hs)
      rw [connectedComponentIn_eq_image hOne]
      rintro k ⟨l, hl, rfl⟩
      exact hall l hl
    · intro k hk
      have hcomm := commute_of_fixes hmul hs (show k.val.val o = o from hk)
      change σ k = k
      apply Subtype.ext
      change s * k.val * s = k.val
      rw [hcomm, mul_assoc, hsq, mul_one]
  · obtain ⟨_, hQT, hQSc, _, B, _, _, c, hc, hπ, e, he, hequiv⟩ :=
      GeoEleven.transitiveOrbit hact o
    letI := c
    let := hc
    have hImm : SmoothImmersion 𝓘(ℝ, B) 𝓘(ℝ, E) e :=
      ⟨e.contMDiff, fun q => (e.mfderivToContinuousLinearEquiv (by simp) q).injective⟩
    obtain ⟨b, hb⟩ := GeoEleven.exists_riemannianMetric_pullback hImm g
    refine ⟨hQT, hQSc, B, c, hc, hπ, b, ⟨e, hb.symm⟩, he, hequiv, ?_⟩
    intro k
    let a : Q → Q := fun q => k • q
    let f := k.val.val
    exact pullbackMetric_invariant e hb f k.val.property a (hequiv k)

theorem symmetricConverse_boundaryPresentation : symmetricConverse_boundaryPresentationType := by
  intro n _ M t _ _ _ c _ g hs
  obtain ⟨d, hd, h, e, he, hh, _⟩ := SymmetricComplete.complete_boundarylessPresentation hs
  letI := d
  letI := hd
  exact ⟨d, hd, h, e, he, hh, symmetricConverse h hh⟩

end
end GeoEleven.SymmetricConverse
