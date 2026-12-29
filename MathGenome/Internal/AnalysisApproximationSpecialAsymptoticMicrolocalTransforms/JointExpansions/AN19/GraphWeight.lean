import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GraphWeight
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.GraphPatchExtension
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.GraphMatchData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.GraphMatchLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.GraphMatchRemainder
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.GraphL2
/-! # Local Sobolev estimates for a canonical graph

The estimate is transferred from weighted Fourier coordinates by testing
the transpose. In each phase patch we insert proper weights of orders
`-s` and `s-m`, apply the order-zero bound, and undo the weights modulo
smooth kernels. The two diagonal compositions preserve the critical
relation near essential support. The patch extension and matching
theorems identify each composition modulo a smooth kernel. Only the
order-zero estimate remains conditional.
-/

noncomputable section
open TopologicalSpace MeasureTheory Filter Topology
namespace JointExpansions.AN19.GraphWeight
open FioLimits hiding pair_ext
open private pairCLM pair_apply pair_ext stage_space from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
open private existsCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open P102.U4 (FixedSupport stageInclusion)
variable {n r : ℕ} {X Y : Opens (E n)}
set_option maxHeartbeats 800000

theorem covers_exists (F : Bolker.Family Y X r) : ∃ ψ, Covers F ψ := by
  choose D K hD hY hK hX hs using fun j => (F.P j).properSupport
  obtain ⟨ψ,hψ⟩ := ProperAction.compact_cutoff (isCompact_iUnion hK) (Set.iUnion_subset hX)
  exact ⟨ψ, fun j q hq => hψ _ (Set.mem_iUnion.mpr ⟨j,(hs j hq).1.2⟩)⟩

/-- On each fixed support stage the transpose has closed graph,
since all its test pairings are represented by the forward action. -/
private theorem transpose_continuous (R : FioLimits.Op X Y) (T : FioLimits.Op Y X)
    (support : ∃ D : Set (E n), IsCompact D ∧ D ⊆ X ∧ ∀ v, tsupport (R v) ⊆ D)
    (adj : ∀ v u, pair (R v) u = pair v (T u)) : Continuous R := by
  obtain ⟨D,hD,hX,hs⟩ := support
  apply (TestFunction.continuous_iff_continuous_comp R).mpr
  intro K hY
  let L : Compacts (E n) := ⟨D,hD⟩
  let i := stageInclusion ℂ hY
  let j := stageInclusion ℂ (K := L) hX
  let B : FixedSupport n ℂ K →ₗ[ℂ] FixedSupport n ℂ L :=
    { toFun := fun f => ⟨R (i f),(R (i f)).contDiff, fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun he => hx (hs _ he))⟩
      map_add' := by
        intro f g
        ext x
        change R (i (f+g)) x = R (i f) x + R (i g) x
        rw [map_add,map_add]; rfl
      map_smul' := by
        intro c f
        ext x
        change R (i (c • f)) x = c • R (i f) x
        rw [map_smul,map_smul]; rfl }
  have eq (f) : j (B f) = R (i f) := by ext; rfl
  have identity (f) (u : TestSpace X) : pairCLM u (j (B f)) = pairCLM (T u) (i f) := by
    rw [eq,pair_apply,pair_apply]
    exact adj _ _
  have cont : Continuous B := by
    apply ExpandedFA.P1.FspaceOpenGraph.closed_graph ℂ _ _ (stage_space K) (stage_space L)
    have graph : {p : FixedSupport n ℂ K × FixedSupport n ℂ L | p.2 = B p.1} =
        ⋂ u : TestSpace X, {p | pairCLM u (j p.2) = pairCLM (T u) (i p.1)} := by
      ext p
      simp only [Set.mem_ofPred_eq,Set.mem_iInter]
      constructor
      · intro he u
        rw [he,identity]
      · intro he
        have e : j p.2 = j (B p.1) := pair_ext fun u => by rw [identity,he]
        exact ContDiffMapSupportedIn.ext fun x => DFunLike.congr_fun e x
    rw [graph]
    exact isClosed_iInter fun u => isClosed_eq
      ((pairCLM u).continuous.comp (j.continuous.comp continuous_snd))
      ((pairCLM (T u)).continuous.comp (i.continuous.comp continuous_fst))
  exact (j.continuous.comp cont).congr (fun f => eq f)

private theorem transpose_patch {N : ℕ} (P : Patch Y X N) :
    ∃ S : TestSpace Y →L[ℂ] TestSpace X, ∀ v u, pair (S v) u = phaseAction P.K u v := by
  obtain ⟨χ,hχ⟩ := existsCut N
  obtain ⟨T,R,h⟩ := limits.1 P
  obtain ⟨_,_,hr⟩ := h χ hχ
  obtain ⟨D,hD,hX,hs⟩ := hr.backward.support
  have hc := transpose_continuous R T ⟨D,hD,hX,fun v => (hs v).1⟩
    (fun v u => (hr.transpose v u).trans (hr.action v u).symm)
  exact ⟨⟨R,hc⟩,hr.transpose⟩

theorem dual_exists (F : Bolker.Family Y X r) : ∃ A, DualAction F A := by
  choose S h using fun j => transpose_patch (F.P j)
  let R := ∑ j, S j
  refine ⟨R.precomp ℂ,R,?_,fun _ _ => rfl⟩
  intro v u
  change testPairing (R v) u = _
  rw [← pair_apply]
  simp only [R,sum_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => (pair_apply _ _).trans (h j v u)

/-- Bilinear test pairings determine the transpose and hence the action
on every distribution, including those outside the Sobolev domain. -/
theorem DualAction.unique {F : Bolker.Family Y X r}
    {A B : DistributionSpace X →L[ℂ] DistributionSpace Y}
    (ha : DualAction F A) (hb : DualAction F B) : A = B := by
  obtain ⟨S,hS,ea⟩ := ha
  obtain ⟨R,hR,eb⟩ := hb
  have eq (v : TestSpace Y) : S v = R v := by
    apply pair_ext
    intro u
    rw [pair_apply,pair_apply]
    exact (hS v u).trans (hR v u).symm
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [ea,eb,eq]

open GraphPatchExtension (whole)
open private cutTest extension transferTest norm_rep coord_add from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.LocalMapping
open private coord norm_eq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open SobolevCore
open P102.U4 (testToSchwartz)
open P102.Specs.U3.TemperedFourier (Induces)

abbrev GlobalTest (n : ℕ) := TestSpace (⊤ : Opens (E n))

/-- A spatial cutoff which is one on the input projection is invisible even
before passage to the oscillatory limit. -/
theorem insert (F : Bolker.Family Y X r) {ψ : TestSpace X} (hψ : Covers F ψ)
    (u : TestSpace X) (v : TestSpace Y) (j : Fin r) :
    phaseAction (F.P j).K (cutTest ψ (whole u)) v = phaseAction (F.P j).K u v := by
  let P := F.P j
  obtain ⟨τ,hτ⟩ := existsCut (F.N j)
  apply tendsto_nhds_unique (P.rep.2.2.2.2 τ hτ (productTest v (cutTest ψ (whole u))))
  apply (P.rep.2.2.2.2 τ hτ (productTest v u)).congr'
  filter_upwards with ε
  apply integral_congr_ae
  filter_upwards with z
  by_cases e : ψ z.2 = 1
  · change cut P τ ε z * (v z.1 * u z.2) = cut P τ ε z * (v z.1 * (u z.2 * ψ z.2))
    rw [e,mul_one]
  · have hz (t : E (F.N j)) : P.a (z,t) = 0 := by
      by_contra ht
      exact e (hψ j (z,t) (subset_tsupport _ ht)).self_of_nhds
    simp only [phaseCutoffKernel,hz,zero_mul,mul_zero,integral_zero]

private theorem transpose_cut {F : Bolker.Family Y X r} {ψ : TestSpace X}
    (hψ : Covers F ψ) {S : TestSpace Y →L[ℂ] TestSpace X}
    (hs : ∀ v u, pair (S v) u = ∑ j, phaseAction (F.P j).K u v) (v : TestSpace Y) :
    cutTest ψ (whole (S v)) = S v := by
  apply pair_ext
  intro u
  rw [pair_apply,pair_apply]
  calc
    _ = pair (S v) (cutTest ψ (whole u)) := by
      apply integral_congr_ae
      filter_upwards with x
      change S v x * ψ x * u x = S v x * (u x * ψ x)
      ring
    _ = pair (S v) u := by
      rw [hs,hs]
      exact Finset.sum_congr rfl fun j _ => insert F hψ u v j

/-- The global test identity required after conjugating by the normalized
Fourier coordinates for the two Sobolev indices. -/
def Conjugates (F : Bolker.Family Y X r) (χ : TestSpace Y) (ψ : TestSpace X)
    (s t : ℝ) (B : Hilbert n →L[ℂ] Hilbert n) : Prop :=
  ∀ (φ : GlobalTest n) (z : SobolevSpace n s),
    (∀ f, z.val f = testPairing φ f) → ∀ v : GlobalTest n,
    (coord t (B ((coord s).symm z))).val (testToSchwartz n ℂ v) =
      ∑ j, phaseAction (F.P j).K (cutTest ψ φ) (cutTest χ v)

private theorem induced_unique {t : Tempered n} {f g : E n → ℂ}
    (hf : Induces t f) (hg : Induces t g) : f =ᵐ[volume] g := by
  have loc {a : E n → ℂ} (ha : Induces t a) : LocallyIntegrable a volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    obtain ⟨b,hb⟩ := ProperAction.compact_cutoff (U := ⊤) hK (Set.subset_univ _)
    apply (ha (testToSchwartz n ℂ b)).1.integrableOn.congr_fun _ hK.measurableSet
    intro x hx
    change a x * b x = a x
    rw [(hb x hx).self_of_nhds,mul_one]
  apply ae_eq_of_integral_contDiff_smul_eq (loc hf) (loc hg)
  intro b h c
  let v : SchwartzTests n := (c.comp_left (show Complex.ofReal 0 = 0 by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp h)
  have e := (hf v).2.symm.trans (hg v).2
  change (∫ x, f x * (b x : ℂ)) = ∫ x, g x * (b x : ℂ) at e
  simpa only [Complex.real_smul,mul_comm] using e

theorem of_conjugates {F : Bolker.Family Y X r}
    {A : DistributionSpace X →L[ℂ] DistributionSpace Y} (ha : DualAction F A)
    {χ : TestSpace Y} {ψ : TestSpace X} (hψ : Covers F ψ)
    {s t : ℝ} {B : Hilbert n →L[ℂ] Hilbert n} (hb : Conjugates F χ ψ s t B)
    (u : DistributionSpace X)
    (hu : MemLp (sobolevWeight s (localizedFourier u ψ)) 2 (euclideanVolume n)) :
    MemLp (sobolevWeight t (localizedFourier (A u) χ)) 2 (euclideanVolume n) ∧
    localSobolevSeminorm t χ (A u) ≤ ‖B‖ * localSobolevSeminorm s ψ u := by
  obtain ⟨S,hs,hA⟩ := ha
  obtain ⟨p,hp,hf⟩ := extension u ψ
  obtain ⟨q,hq,hg⟩ := extension (A u) χ
  have hr : isSobolevRepresentative s p (localizedFourier u ψ) := ⟨hu,hf⟩
  let z : SobolevSpace n s := ⟨p,_,hr⟩
  let T : SobolevSpace n s → SobolevSpace n t := fun y => coord t (B ((coord s).symm y))
  have add (a b c : SobolevSpace n s) (e : c.val = a.val + b.val) :
      (T c).val = (T a).val + (T b).val := by
    have ec : (coord s).symm c = (coord s).symm a + (coord s).symm b := by
      apply (coord s).injective
      apply Subtype.ext
      rw [coord_add]
      simpa only [Equiv.apply_symm_apply] using e
    unfold T
    rw [ec,map_add,coord_add]
  have bound (y) : sobolevNorm (T y) ≤ ‖B‖ * sobolevNorm y := by
    rw [norm_eq,norm_eq]
    simpa only [T,Equiv.symm_apply_apply] using B.le_opNorm ((coord s).symm y)
  have eq : (T z).val = q := by
    apply ContinuousLinearMap.ext
    intro f
    refine congrFun ?_ f
    apply (P102.U4.testToSchwartz_denseRange n ℂ).equalizer (T z).val.continuous q.continuous
    funext v
    let w := whole (S (cutTest χ v))
    have hw : cutTest ψ w = S (cutTest χ v) := transpose_cut hψ hs _
    simp only [Function.comp_apply,hq,hA,← hw,← hp]
    apply transferTest T add (norm_nonneg _) bound v w _ z
    intro φ y hy
    rw [hy]
    refine (hb φ y hy v).trans ?_
    rw [← hs]
    apply integral_congr_ae
    filter_upwards with x
    change S (cutTest χ v) x * (φ x * ψ x) = φ x * S (cutTest χ v) x
    have he : S (cutTest χ v) x * ψ x = S (cutTest χ v) x := DFunLike.congr_fun hw x
    linear_combination φ x * he
  rw [← eq] at hg
  obtain ⟨f,hf'⟩ := (T z).property
  have he := induced_unique (f := f) hf'.2 hg
  have hm : MemLp (sobolevWeight t (localizedFourier (A u) χ)) 2 (euclideanVolume n) := by
    apply MemLp.ae_eq _ hf'.1
    filter_upwards [he] with x hx
    simp only [sobolevWeight,hx]
  refine ⟨hm,?_⟩
  unfold localSobolevSeminorm
  rw [← norm_rep (T z) ⟨hm,hg⟩,← norm_rep z hr]
  exact bound z

open private formula pos from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore

private theorem multiplier (χ : TestSpace X) :
    ∃ M : Hilbert n →L[ℂ] Hilbert n, ∀ g : Hilbert n,
      ⇑(M g) =ᵐ[volume] fun x => g x * χ x := by
  obtain ⟨C,hC⟩ := χ.continuous.bounded_above_of_compact_support χ.hasCompactSupport
  have bound (g : Hilbert n) (x : E n) : ‖g x * χ x‖ ≤ C * ‖g x‖ := by
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  have mem (g : Hilbert n) : MemLp (fun x => g x * χ x) 2 volume :=
    (Lp.memLp g).of_le_mul (c := C)
      ((Lp.aestronglyMeasurable g).mul χ.continuous.aestronglyMeasurable) (Eventually.of_forall (bound g))
  let M : Hilbert n →ₗ[ℂ] Hilbert n :=
    { toFun := fun g => (mem g).toLp _
      map_add' := by
        intro g h
        apply Lp.ext
        filter_upwards [(mem (g+h)).coeFn_toLp,Lp.coeFn_add g h,
          Lp.coeFn_add ((mem g).toLp _) ((mem h).toLp _),
          (mem g).coeFn_toLp,(mem h).coeFn_toLp] with x a b c d e
        exact a.trans (by rw [b,Pi.add_apply,add_mul,← d,← e]; exact c.symm)
      map_smul' := by
        intro c g
        apply Lp.ext
        filter_upwards [(mem (c • g)).coeFn_toLp,Lp.coeFn_smul c g,
          Lp.coeFn_smul c ((mem g).toLp _),(mem g).coeFn_toLp] with x a b d e
        exact a.trans (by rw [b,Pi.smul_apply,smul_mul_assoc,← e]; exact d.symm) }
  have eq (g) : ⇑(M g) =ᵐ[volume] fun x => g x * χ x := (mem g).coeFn_toLp
  refine ⟨M.mkContinuous C ?_,eq⟩
  intro g
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [eq g] with x hx
  rw [hx]
  exact bound g x

/-- At exponent zero the Sobolev coordinates are the normalized
angular-frequency Plancherel transform, including in dimension zero. -/
private theorem physical :
    ∃ D : Hilbert n ≃L[ℂ] Hilbert n,
      ∀ (φ : GlobalTest n) (z : SobolevSpace n 0),
      (∀ f, z.val f = testPairing φ f) →
      ⇑(D ((coord 0).symm z)) =ᵐ[volume] ⇑φ := by
  obtain ⟨P,hP,_⟩ := FourierScale.plancherel n
  let c : ℂ := factor n
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (pos n).ne'
  let U : Hilbert n ≃L[ℂ] Hilbert n :=
    P.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))
  refine ⟨U.symm,?_⟩
  intro φ z hz
  let v := testToSchwartz n ℂ φ
  have hm : MemLp (⇑φ) 2 volume := v.memLp 2 volume
  obtain ⟨t,ht,hr⟩ := SobolevDensity.inclusion n 0 v
  have e : t = z.val := ContinuousLinearMap.ext fun f => (ht f).trans (hz f).symm
  rw [e] at hr
  have eq : (coord 0).symm z = U (hm.toLp _) := by
    apply Lp.ext
    change ⇑((coord 0).symm z) =ᵐ[volume] ⇑(c • P (hm.toLp _))
    filter_upwards [formula z _ hr, Lp.coeFn_smul c (P (hm.toLp _)),
      (hP φ hm v.integrable).1] with x a b d
    rw [a,b,Pi.smul_apply,d,TemperedTransform.forward_apply]
    simp only [sobolevWeight,Real.rpow_zero,one_smul,c,Complex.coe_smul]
    rfl
  rw [eq,ContinuousLinearEquiv.symm_apply_apply]
  exact hm.coeFn_toLp

private theorem physical_output (D : Hilbert n ≃L[ℂ] Hilbert n)
    (hd : ∀ (φ : GlobalTest n) (z : SobolevSpace n 0),
      (∀ f, z.val f = testPairing φ f) → ⇑(D ((coord 0).symm z)) =ᵐ[volume] ⇑φ)
    (φ : GlobalTest n) (g : Hilbert n) (hg : ⇑g =ᵐ[volume] ⇑φ) :
    ∀ f, (coord 0 (D.symm g)).val f = testPairing φ f := by
  obtain ⟨t,ht,hr⟩ := SobolevDensity.inclusion n 0 (testToSchwartz n ℂ φ)
  let z : SobolevSpace n 0 := ⟨t,_,hr⟩
  have e : g = D ((coord 0).symm z) := Lp.ext (hg.trans (hd φ z ht).symm)
  rw [e,ContinuousLinearEquiv.symm_apply_apply,Equiv.apply_symm_apply]
  exact ht

theorem zero_conjugates (hL : GraphL2.Expected.bounded)
    (F : Bolker.Family Y X r) (C : Set (Bolker.Rel n n)) (h : Bolker.Hyp F C 0)
    (χ : TestSpace Y) (ψ : TestSpace X) :
    ∃ B, Conjugates F χ ψ 0 0 B := by
  obtain ⟨T,L,hL⟩ := hL F C h
  obtain ⟨D,hd⟩ := physical (n := n)
  obtain ⟨M,hm⟩ := multiplier ψ
  obtain ⟨N,hn⟩ := multiplier χ
  refine ⟨D.symm.toContinuousLinearMap.comp
    (N.comp (L.comp (M.comp D.toContinuousLinearMap))),?_⟩
  intro φ z hz v
  let g := D ((coord 0).symm z)
  let u := cutTest ψ φ
  have hu : ⇑(M g) =ᵐ[volume] ⇑u := by
    filter_upwards [hm g,hd φ z hz] with x hx he
    exact hx.trans (congrArg (· * ψ x) he)
  let w := cutTest χ (whole (T u))
  have hw : ⇑(N (L (M g))) =ᵐ[volume] ⇑(whole w) := by
    filter_upwards [hn (L (M g)),(hL u).2 _ hu] with x hx he
    exact hx.trans (congrArg (· * χ x) he)
  refine (physical_output D hd _ _ hw _).trans ?_
  rw [← (hL u).1 (cutTest χ v)]
  apply integral_congr_ae
  filter_upwards with x
  change T u x * χ x * v x = v x * χ x * T u x
  ring

/-- The exact symbol of a spatially localized weight or remainder. -/
def CompactSymbol (m : ℝ) (a : Sym n) : Prop :=
  IsSymbol Set.univ m a ∧ ∃ K : Set (E n), IsCompact K ∧ ∀ x ∉ K, ∀ ξ, a (x,ξ) = 0

open private synth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore

private theorem coord_smul (s : ℝ) (c : ℂ) (g : Hilbert n) :
    (coord s (c • g)).val = c • (coord s g).val := by
  change synth s ((factor n)⁻¹ • c • g) = c • synth s ((factor n)⁻¹ • g)
  rw [smul_comm]
  unfold synth
  rw [map_smul]
  rfl

private theorem weight_map {a : Sym n} {s t : ℝ} (ha : CompactSymbol (s-t) a) :
    ∃ B : Hilbert n →L[ℂ] Hilbert n,
      ∀ (φ : GlobalTest n) (z : SobolevSpace n s), (∀ f, z.val f = testPairing φ f) →
      ∀ f, (coord t (B ((coord s).symm z))).val f =
        testPairing (JointExpansions.AN19.Op a φ) f := by
  obtain ⟨ha,K,hK,hs⟩ := ha
  obtain ⟨N,C,hC,H⟩ := WeightedMapping.mapping n s (s-t) K hK
  rw [sub_sub_cancel] at H
  obtain ⟨T,add,smul,bd,act⟩ := H 0 a ha (by
    simpa only [sub_zero] using (show ∀ x ξ, x ∉ K → a (x,ξ) = 0 from fun x ξ hx => hs x hx ξ))
  obtain ⟨M,hM,hm⟩ := C01_02.finite_bounds (ha.2.2 K (Set.subset_univ _) hK) N
  have hb := bd M hM (by simpa only [sub_zero] using hm)
  let B : Hilbert n →ₗ[ℂ] Hilbert n :=
    { toFun := fun g => (coord t).symm (T (coord s g))
      map_add' := by
        intro g h
        apply (coord t).injective
        apply Subtype.ext
        rw [coord_add]
        simp only [Equiv.apply_symm_apply]
        exact add _ _ _ (coord_add s g h)
      map_smul' := by
        intro c g
        apply (coord t).injective
        apply Subtype.ext
        rw [coord_smul]
        simp only [Equiv.apply_symm_apply,RingHom.id_apply]
        exact smul c _ _ (coord_smul s c g) }
  have bound (g) : ‖B g‖ ≤ C * M * ‖g‖ := by
    change ‖(coord t).symm (T (coord s g))‖ ≤ _
    simpa only [norm_eq,Equiv.symm_apply_apply] using hb (coord s g)
  refine ⟨B.mkContinuous (C*M) bound,?_⟩
  intro φ z hz f
  change (coord t ((coord t).symm (T (coord s ((coord s).symm z))))).val f = _
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact (act φ z hz f).2

/-- Test identity after inserting the parametrices. G represents the
order-zero composition. The symbol e collects the localized smooth errors.
Only its order s-t is needed for this estimate. -/
def Factorization (F : Bolker.Family Y X r) (χ : TestSpace Y) (ψ : TestSpace X)
    (s t : ℝ) : Prop :=
  ∃ (k : ℕ) (G : Bolker.Family (n := n) (l := n) ⊤ ⊤ k) (D : Set (Bolker.Rel n n))
    (p q e : Sym n), Bolker.Hyp G D 0 ∧ CompactSymbol (s-0) p ∧
    CompactSymbol (0-t) q ∧ CompactSymbol (s-t) e ∧
    ∀ φ : GlobalTest n, ∃ u : GlobalTest n, ⇑u = JointExpansions.AN19.Op p φ ∧
      ∀ w : GlobalTest n, (∀ v, pair v w = ∑ j, phaseAction (G.P j).K u v) →
      ∀ v : GlobalTest n,
        testPairing (JointExpansions.AN19.Op q w) v + testPairing (JointExpansions.AN19.Op e φ) v =
        ∑ j, phaseAction (F.P j).K (cutTest ψ φ) (cutTest χ v)

theorem conjugates_of_factorization (hL : GraphL2.Expected.bounded)
    {F : Bolker.Family Y X r} {χ : TestSpace Y} {ψ : TestSpace X} {s t : ℝ}
    (h : Factorization F χ ψ s t) : ∃ B, Conjugates F χ ψ s t B := by
  obtain ⟨k,G,D,p,q,e,hG,hp,hq,he,hi⟩ := h
  obtain ⟨P,hP⟩ := weight_map hp
  obtain ⟨Q,hQ⟩ := weight_map hq
  obtain ⟨R,hR⟩ := weight_map he
  obtain ⟨T,L,hT⟩ := hL G D hG
  obtain ⟨U,hU⟩ := physical (n := n)
  let B := Q.comp (U.symm.toContinuousLinearMap.comp (L.comp (U.toContinuousLinearMap.comp P)))
  refine ⟨B + R,?_⟩
  intro φ z hz v
  obtain ⟨u,hu,act⟩ := hi φ
  let g := (coord s).symm z
  have input : ⇑(U (P g)) =ᵐ[volume] ⇑u := by
    have hh := hU u (coord 0 (P g)) (by rw [hu]; exact hP φ z hz)
    rwa [Equiv.symm_apply_apply] at hh
  have output := physical_output U hU (T u) _ ((hT u).2 _ input)
  have step := hQ (T u) _ output (testToSchwartz n ℂ v)
  rw [Equiv.symm_apply_apply] at step
  rw [add_apply,coord_add,add_apply,hR φ z hz]
  exact (congrArg (· + testPairing (JointExpansions.AN19.Op e φ) v) step).trans
    (act (T u) (hT u).1 v)

theorem weighted_of_factorizations (hL : GraphL2.Expected.bounded)
    (hf : ∀ {d k : ℕ} {V W : Opens (E d)} (F : Bolker.Family W V k)
      (C : Set (Bolker.Rel d d)) (m : ℝ), Bolker.Hyp F C m →
      ∀ (χ : TestSpace W) (ψ : TestSpace V), Covers F ψ →
      ∀ s : ℝ, Factorization F χ ψ s (s-m)) : GraphWeight.Expected.weighted := by
  intro d k V W F C m h
  refine ⟨covers_exists F,dual_exists F,?_⟩
  intro A ha χ ψ hψ s
  obtain ⟨B,hB⟩ := conjugates_of_factorization hL (hf F C m h χ ψ hψ s)
  exact ⟨‖B‖,norm_nonneg _,of_conjugates ha hψ hB⟩

theorem zero_estimate (hL : GraphL2.Expected.bounded)
    (F : Bolker.Family Y X r) (C : Set (Bolker.Rel n n)) (h : Bolker.Hyp F C 0)
    {A : DistributionSpace X →L[ℂ] DistributionSpace Y} (ha : DualAction F A)
    (χ : TestSpace Y) (ψ : TestSpace X) (hψ : Covers F ψ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u : DistributionSpace X,
      MemLp (sobolevWeight 0 (localizedFourier u ψ)) 2 (euclideanVolume n) →
      MemLp (sobolevWeight 0 (localizedFourier (A u) χ)) 2 (euclideanVolume n) ∧
      localSobolevSeminorm 0 χ (A u) ≤ L * localSobolevSeminorm 0 ψ u := by
  obtain ⟨B,hB⟩ := zero_conjugates hL F C h χ ψ
  exact ⟨‖B‖,norm_nonneg _,of_conjugates ha hψ hB⟩

theorem localized_symbol {K : AN19.Kernel X} {m : ℝ} (h : IsPsi m K)
    (α β : TestSpace X) :
    ∃ a : Sym n, CompactSymbol m a ∧ ∀ u v : GlobalTest n,
      testPairing (JointExpansions.AN19.Op a u) v =
        AN19.kernelAction K (cutTest β u) (cutTest α v) := by
  obtain ⟨p,L,hp,hL,eq⟩ := ProperAction.local_rectangle h α β
  obtain ⟨a,ha,hs,act⟩ := ProperAction.localized_amplitude hp hL α β
  exact ⟨a,⟨ha,_,α.hasCompactSupport,hs⟩,fun u v => (act u v).symm.trans (eq u v).1.symm⟩

open scoped ContDiff in
theorem remainder_symbol {g : E n × E n → ℂ} (hg : ContDiff ℝ ∞ g)
    (α β : GlobalTest n) (m : ℝ) :
    ∃ e : Sym n, CompactSymbol m e ∧ ∀ u v : GlobalTest n,
      testPairing (JointExpansions.AN19.Op e u) v =
        kernelPairing g (kernelTensor (cutTest α v) (cutTest β u)) := by
  obtain ⟨p,hp,he⟩ := ProperAction.smooth_amplitude hg ⊤ m
  obtain ⟨K,hK,_⟩ := KernelLimit.distributionLimit hp
  obtain ⟨e,ha,hs,act⟩ := ProperAction.localized_amplitude hp hK α β
  exact ⟨e,⟨ha,_,α.hasCompactSupport,hs⟩,fun u v => (act u v).symm.trans (he K hK _)⟩

private theorem weight_test {a : Sym n} {s : ℝ} (ha : CompactSymbol s a)
    (φ : GlobalTest n) : ∃ u : GlobalTest n, ⇑u = JointExpansions.AN19.Op a φ := by
  obtain ⟨h,K,hK,hs⟩ := ha
  have sub : tsupport (JointExpansions.AN19.Op a φ) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra e
    apply hx
    simp [JointExpansions.AN19.Op,inverseFourier,hs x e]
  exact ⟨⟨_,ProperAction.smooth_op h φ,hK.of_isClosed_subset (isClosed_tsupport _) sub,
    Set.subset_univ _⟩,rfl⟩

/- The error need only be given as a smooth kernel in coordinates.
The inner cutoffs α and β localize the two sides adjacent to G. -/
open scoped ContDiff in
theorem factorization_of_kernels {F : Bolker.Family Y X r} {χ : TestSpace Y}
    {ψ : TestSpace X} {s t : ℝ} {k : ℕ}
    (G : Bolker.Family (n := n) (l := n) ⊤ ⊤ k) (D : Set (Bolker.Rel n n))
    (hG : Bolker.Hyp G D 0) (P : AN19.Kernel X) (Q : AN19.Kernel Y)
    (hP : IsPsi (s-0) P) (hQ : IsPsi (0-t) Q)
    (α : TestSpace X) (β : TestSpace Y) (g : E n × E n → ℂ) (hg : ContDiff ℝ ∞ g)
    (id : ∀ φ u : GlobalTest n,
      (∀ v : GlobalTest n, testPairing u v = AN19.kernelAction P (cutTest ψ φ) (cutTest α v)) →
      ∀ w : GlobalTest n, (∀ v, pair v w = ∑ j, phaseAction (G.P j).K u v) →
      ∀ v : GlobalTest n, AN19.kernelAction Q (cutTest β w) (cutTest χ v) +
        kernelPairing g (kernelTensor (cutTest (whole χ) v) (cutTest (whole ψ) φ)) =
        ∑ j, phaseAction (F.P j).K (cutTest ψ φ) (cutTest χ v)) :
    Factorization F χ ψ s t := by
  obtain ⟨p,hp,ep⟩ := localized_symbol hP α ψ
  obtain ⟨q,hq,eq⟩ := localized_symbol hQ χ β
  obtain ⟨e,he,ee⟩ := remainder_symbol hg (whole χ) (whole ψ) (s-t)
  refine ⟨k,G,D,p,q,e,hG,hp,hq,he,?_⟩
  intro φ
  obtain ⟨u,hu⟩ := weight_test hp φ
  refine ⟨u,hu,?_⟩
  intro w hw v
  rw [eq,ee]
  exact id φ u (by rw [hu]; exact ep φ) w hw v

namespace Weights
open scoped ContDiff
open KernelLimit ProperCalculus CompactComposition
open private cutoffSymbol cutoff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
open private transfer from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01
open private coord_len from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SummationTail

/-- A smooth Japanese bracket modified so that it is exactly homogeneous
outside the ball of radius two. Opposite powers cancel even at zero. -/
def radius (ξ : E n) : ℝ :=
  let b : ContDiffBump (0 : E n) := ⟨1,2,zero_lt_one,one_lt_two⟩
  Real.sqrt (b ξ + ‖ξ‖ ^ 2)

lemma positive (ξ : E n) : 0 < radius ξ := by
  let b : ContDiffBump (0 : E n) := ⟨1,2,zero_lt_one,one_lt_two⟩
  change 0 < Real.sqrt (b ξ + ‖ξ‖ ^ 2)
  apply Real.sqrt_pos.mpr
  by_cases hz : ξ = 0
  · subst ξ
    have h : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    simp [h]
  · exact add_pos_of_nonneg_of_pos b.nonneg (pow_pos (norm_pos_iff.mpr hz) _)

lemma radius_smooth : ContDiff ℝ ∞ (@radius n) := by
  let b : ContDiffBump (0 : E n) := ⟨1,2,zero_lt_one,one_lt_two⟩
  exact (b.contDiff.add (contDiff_id.norm_sq ℝ)).sqrt
    (fun ξ => (Real.sqrt_pos.mp (positive ξ)).ne')

lemma radius_tail {ξ : E n} (h : 2 ≤ ‖ξ‖) : radius ξ = ‖ξ‖ := by
  let b : ContDiffBump (0 : E n) := ⟨1,2,zero_lt_one,one_lt_two⟩
  change Real.sqrt (b ξ + ‖ξ‖ ^ 2) = _
  rw [b.zero_of_le_dist (by simpa [b] using h),zero_add,Real.sqrt_sq (norm_nonneg _)]

def power (s : ℝ) : Sym n := fun z => (radius z.2 ^ s : ℝ)

lemma power_smooth (s : ℝ) : ContDiff ℝ ∞ (@power n s) :=
  Complex.ofRealCLM.contDiff.comp
    ((radius_smooth.comp contDiff_snd).rpow_const_of_ne (p := s) (fun x => (positive x.2).ne'))

lemma cancel (s : ℝ) : (@power n s) * power (-s) = 1 := by
  funext z
  simp only [Pi.mul_apply, power, ← Complex.ofReal_mul, ← Real.rpow_add (positive _),
    add_neg_cancel,Real.rpow_zero,Complex.ofReal_one,Pi.one_apply]

theorem classical_power (X : Opens (E n)) (s : ℝ) : ClassicalSymbol (X : Set (E n)) s (power s) := by
  let p : Sym n := fun z => (‖z.2‖ ^ s : ℝ)
  have hom : HomogeneousOn (X : Set (E n)) s p := by
    intro x hx ξ hξ r hr
    simp only [p,norm_smul,Real.norm_of_nonneg hr.le,Real.mul_rpow hr.le (norm_nonneg _),
      Complex.ofReal_mul,Complex.real_smul]
  have sm : ContDiffOn ℝ ∞ p ((X : Set _) ×ˢ {ξ | ξ ≠ 0}) := by
    intro z hz
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((contDiffAt_snd.norm ℝ hz.2).rpow_const_of_ne (p := s)
        (norm_ne_zero_iff.mpr hz.2))).contDiffWithinAt
  obtain ⟨χ,hχ,_,hχ'⟩ := cutoff n
  have cut := cutoffSymbol X.isOpen hom sm hχ
  have tail (z : E n × E n) (h : 2 < ‖z.2‖) : power s z = χ z.2 * p z := by
    simp [power,radius_tail h.le,p,hχ' _ h.le]
  have ha : IsSymbol (X : Set (E n)) s (power s) :=
    transfer X.isOpen (power_smooth s).contDiffOn cut.2.2 2 tail
  let b : ℕ → Sym n := fun j => if j = 0 then p else 0
  refine ⟨χ,b,ha,hχ,?_,?_⟩
  · intro j
    by_cases hj : j = 0
    · simpa [b,hj] using And.intro hom sm
    · simp only [b,ite_eq_right hj]
      exact ⟨by simp [HomogeneousOn],contDiffOn_const⟩
  intro N hN
  have eq : remainderSym (power s) χ b N = power s - (fun z => χ z.2 * p z) := by
    funext z
    unfold remainderSym
    rw [Finset.sum_eq_single 0]
    · simp [b]
    · intro j _ hj
      simp [b,hj]
    · simp [hN]
  rw [eq]
  refine transfer X.isOpen (ha.2.1.sub cut.2.1)
    (Composition.symbol_zero (U := X) (m := s-N)).2.2 2 ?_
  intro z hz
  simp only [Pi.sub_apply,tail z hz,sub_self,Pi.zero_apply]

lemma no_base_derivative (s : ℝ) (α : MI n) (hα : α ≠ 0) :
    AN19.mixed α 0 (power s) = 0 := by
  let f : E n → ℂ := fun ξ => (radius ξ ^ s : ℝ)
  have hf : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (radius_smooth.rpow_const_of_ne (p := s)
      (fun ξ => (positive ξ).ne'))
  have ne : coords α ≠ [] := by
    intro h
    have eq := coord_len α
    rw [h,List.length_nil] at eq
    apply hα
    funext i
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := α)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans eq.ge)
  let L := ContinuousLinearMap.snd ℝ (E n) (E n)
  funext z
  simp only [AN19.mixed,show coords (0 : MI n) = [] by simp [coords],List.map_nil,List.append_nil]
  change partials _ (f ∘ L) z = 0
  rw [pull_partials isOpen_univ hf.contDiffOn L _ z trivial]
  refine congrFun (partials_zero_dir _ f ?_) (L z)
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ ne
  exact List.mem_map.mpr ⟨(v,0),List.mem_map.mpr ⟨v,hv,rfl⟩,rfl⟩

theorem expansion_cancel (s : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    expansion (@power n s) (power (-s)) N = 1 := by
  rw [Composition.expansion_eq,Finset.sum_eq_single (0 : MI n)]
  · rw [← cancel s]
    funext z
    have hz : coords (0 : MI n) = [] := by simp [coords]
    simp [Composition.term,Composition.factor,Bookkeeping.degree,AN19.mixed,hz,partials]
  · intro α _ hα
    funext z
    simp [Composition.term,no_base_derivative _ α hα]
  · intro h
    exact (h (index_mem.mpr (by simpa [Bookkeeping.degree] using Nat.lt_of_succ_le hN))).elim

structure Weight (s : ℝ) (K : AN19.Kernel X) : Prop where
  proper : IsProperPsi s K
  symbol : HasLeftSymbol s K (power s)

theorem exists_weight (X : Opens (E n)) (s : ℝ) :
    ∃ K : AN19.Kernel X, Weight s K := by
  obtain ⟨χ,f,h⟩ := classical_power X s
  obtain ⟨b,hb⟩ := ProperAction.cutoff X
  obtain ⟨K,_,hk,hs⟩ := ProperAction.quantize (U := X) h.1 b hb
  exact ⟨K,hk,hs⟩

variable {K L M : AN19.Kernel X} {s : ℝ}

lemma Weight.localSymbol (h : Weight s K) : HasLocalLeftSymbol X s K (power s) :=
  ⟨K,⟨le_rfl,fun _ => rfl⟩,h.symbol⟩

lemma Weight.isClassical (h : Weight s K) : IsClassicalPsi s K :=
  ⟨h.proper.1,fun _ hx => ⟨X,hx,power s,h.localSymbol,classical_power X s⟩⟩

/-- Any proper realizations of the two reciprocal multipliers have
product equal to the identity modulo a globally smooth kernel on X × X. -/
theorem smooth_error (hK : Weight s K) (hL : Weight (-s) L)
    (hM : ProductKernel K L M) :
    ∃ R : AN19.Kernel X, IsSmoothingKernel R ∧ ∀ u v : TestSpace X,
      AN19.kernelAction M u v = testPairing u v + AN19.kernelAction R u v := by
  obtain ⟨c,hc,hcM⟩ := Composition.global_product_symbol hK.proper hL.proper hM
  have localC : HasLocalLeftSymbol X (s + -s) M c :=
    ⟨M,⟨le_rfl,fun _ => rfl⟩,hc,M,hcM,0,contDiffOn_const,by simp [kernelPairing]⟩
  have dec : Smoothing (X : Set (E n)) (c - 1) := by
    intro l
    obtain ⟨d,hd⟩ := exists_nat_gt (-l)
    have H := Composition.product_expansion ProperCalculus.uniqueSymbol
      hK.proper hL.proper hM hK.localSymbol hL.localSymbol localC (d+1)
    rw [expansion_cancel s (Nat.succ_pos _)] at H
    exact Composition.lower_order H (by push_cast; linarith)
  have hone : IsSymbol (X : Set (E n)) (s + -s) 1 := by
    rw [← cancel s]
    exact (C01_02.symbol_rules hK.symbol.1).2.1 hL.symbol.1
  obtain ⟨I,hI,_⟩ := distributionLimit (U := X) (leftAmplitude hone)
  have hR : IsAmplitudeKernel (left (c - 1)) (M-I) :=
    AmplitudeReduction.kernel_sub (leftAmplitude hc) (leftAmplitude hone) hcM hI
  have smooth : IsSmoothingKernel (M-I) := by
    apply ProperCalculus.smoothing.mp
    intro l
    have hp := leftAmplitude (U := X) (dec l)
    obtain ⟨f,hf,eq,_⟩ := regular hp hR
    exact ⟨⟨f,hf,eq⟩,fun x hx => ⟨X,hx,M-I,⟨le_rfl,fun _ => rfl⟩,_,hp,hR⟩⟩
  refine ⟨M-I,smooth,?_⟩
  intro u v
  have he : JointExpansions.AN19.Op (1 : Sym n) u = ⇑u := by
    funext x
    simp only [JointExpansions.AN19.Op,Pi.one_apply,one_mul]
    exact
      congrFun (FourierScale.schwartz (testToSchwartz n ℂ (whole u))).2.2.1 x
  have hi := agreement hone hI u v
  rw [he] at hi
  rw [← hi]
  unfold AN19.kernelAction
  rw [sub_apply,add_sub_cancel]

theorem parametrices (X : Opens (E n)) (s : ℝ) :
    ∃ P Q : AN19.Kernel X, Weight s P ∧ Weight (-s) Q ∧
      ∀ A B : AN19.Kernel X, (A = P ∧ B = Q ∨ A = Q ∧ B = P) →
        ∃ M R : AN19.Kernel X, ProductKernel A B M ∧ IsSmoothingKernel R ∧
          ∀ u v : TestSpace X, AN19.kernelAction M u v = testPairing u v + AN19.kernelAction R u v := by
  obtain ⟨P,hP⟩ := exists_weight X s
  obtain ⟨Q,hQ⟩ := exists_weight X (-s)
  refine ⟨P,Q,hP,hQ,?_⟩
  rintro A B (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · obtain ⟨M,hM,_⟩ := Composition.proper_product hP.proper hQ.proper
    obtain ⟨R,hR,e⟩ := smooth_error hP hQ hM
    exact ⟨M,R,hM,hR,e⟩
  · obtain ⟨M,hM,_⟩ := Composition.proper_product hQ.proper hP.proper
    obtain ⟨R,hR,e⟩ := smooth_error hQ (by rwa [neg_neg]) hM
    exact ⟨M,R,hM,hR,e⟩

end Weights

namespace Transport
open ProperCalculus ProperCalculus.Families Weights
open private extend_action pair_comm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
open scoped ContDiff

abbrev EndTest (n : ℕ) := GlobalTest n →L[ℂ] GlobalTest n
abbrev Form (n : ℕ) := GlobalTest n → GlobalTest n → ℂ
abbrev GlobalKernel (n : ℕ) := AN19.Kernel (⊤ : Opens (E n))

/-- Continuous forward and transpose actions which preserve fixed support
bounds. Both actions are needed when moving smooth kernels through a graph. -/
structure Action (n : ℕ) where
  fwd : EndTest n
  rev : EndTest n
  bd : Composition.Controlled fwd
  bd' : Composition.Controlled rev
  adj : ∀ u v, pairCLM v (fwd u) = pairCLM (rev v) u

def Action.flip (A : Action n) : Action n :=
  ⟨A.rev,A.fwd,A.bd',A.bd,fun u v => by rw [pair_comm,← A.adj v u,pair_comm]⟩

def Action.form (A : Action n) : Form n := fun u v => pairCLM v (A.fwd u)

theorem of_psi {m : ℝ} {K : GlobalKernel n} (h : IsProperPsi m K) :
    ∃ A : Action n, ∀ u v, A.form u v = AN19.kernelAction K u v := by
  obtain ⟨_,_,T,S,hT,hS,_⟩ := ProperAction.actions h
  have adj (u v) : pairCLM v (T u) = pairCLM (S v) u := by
    rw [pair_apply,pair_comm u (S v),pair_apply,← hT.1,← hS.1]
    rfl
  exact ⟨⟨T,S,hT.2.2,hS.2.2,adj⟩,fun u v => (pair_apply v (T u)).trans (hT.1 u v).symm⟩

def SmoothForm (B : Form n) : Prop :=
  ∃ g : E n × E n → ℂ, Smooth ⊤ g ∧
    ∀ u v, B u v = AN19.kernelAction (smoothKernel ⊤ g) u v

variable {B D : Form n}

lemma SmoothForm.sub (h : SmoothForm B) (k : SmoothForm D) :
    SmoothForm (fun u v => B u v - D u v) := by
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨g,hg,eg⟩ := k
  obtain ⟨r,hr,er⟩ := smoothing_sub
    (show IsSmoothingKernel (smoothKernel ⊤ f) from ⟨f,hf,smoothKernel_apply hf⟩)
    (show IsSmoothingKernel (smoothKernel ⊤ g) from ⟨g,hg,smoothKernel_apply hg⟩)
  refine ⟨r,hr,fun u v => ?_⟩
  dsimp only
  rw [ef,eg,AN19.kernelAction,AN19.kernelAction,AN19.kernelAction,smoothKernel_apply hr,← er,sub_apply]

lemma SmoothForm.swap (h : SmoothForm B) : SmoothForm (fun u v => B v u) := by
  obtain ⟨g,hg,e⟩ := h
  exact ⟨_,smooth_swap hg,fun u v => (e v u).trans (action_swap hg u v).symm⟩

lemma SmoothForm.right (h : SmoothForm B) (A : Action n) :
    SmoothForm (fun u v => B u (A.rev v)) := by
  obtain ⟨g,hg,e⟩ := h
  obtain ⟨P,_,hP⟩ := extend_action A.fwd A.rev A.bd' A.adj
  exact ⟨_,field_smooth P hg [],fun u v =>
    (e u (A.rev v)).trans (action_field hg P A.rev hP u v).symm⟩

lemma SmoothForm.left (h : SmoothForm B) (A : Action n) :
    SmoothForm (fun u v => B (A.fwd u) v) :=
  (h.swap.right A.flip).swap

lemma error_form {s : ℝ} {K L : GlobalKernel n} (hk : Weight s K) (hl : Weight (-s) L)
    {A Z : Action n} (ha : ∀ u v, A.form u v = AN19.kernelAction K u v)
    (hz : ∀ u v, Z.form u v = AN19.kernelAction L u v) :
    SmoothForm (fun u v => A.form (Z.fwd u) v - pairCLM v u) := by
  obtain ⟨M,hM,_⟩ := Composition.proper_product hk.proper hl.proper
  obtain ⟨R,⟨g,hg,hg'⟩,er⟩ := smooth_error hk hl hM
  obtain ⟨_,T,hT,ht⟩ := hM
  refine ⟨g,hg,fun u v => ?_⟩
  have eq : Z.fwd u = T u := pair_ext fun w =>
    (hz u w).trans ((hT.1 u w).trans (pair_apply w (T u)).symm)
  dsimp only
  rw [eq,ha,← ht,er,pair_apply,add_sub_cancel_left,AN19.kernelAction,AN19.kernelAction,hg',
    smoothKernel_apply hg]

/-- If the weighted graph agrees with G modulo a smooth kernel, undo
the weights. All three resulting errors have smooth kernels. -/
lemma undo (T I O P Q : Action n) (G : Form n)
    (hin : SmoothForm (fun u v => I.form (P.fwd u) v - pairCLM v u))
    (hout : SmoothForm (fun u v => Q.form (O.fwd u) v - pairCLM v u))
    (hG : SmoothForm (fun u v => T.form (I.fwd u) (O.rev v) - G u v)) :
    SmoothForm (fun u v => T.form u v - G (P.fwd u) (Q.rev v)) := by
  have h := (((hG.left P).right Q).sub (((hin.right T).right O).right Q)).sub (hout.left T)
  convert h using 1
  funext u v
  simp only [Action.form,Q.adj,O.adj,T.adj]
  abel

def localized (F : Bolker.Family Y X r) (χ : TestSpace Y) (ψ : TestSpace X) : Form n :=
  fun u v => ∑ j, phaseAction (F.P j).K (cutTest ψ u) (cutTest χ v)

private def restrictTest (χ : TestSpace X) : GlobalTest n →ₗ[ℂ] TestSpace X where
  toFun := cutTest χ
  map_add' := by
    intro f g
    ext x
    exact add_mul (f x) (g x) (χ x)
  map_smul' := by
    intro a f
    ext x
    exact mul_assoc a (f x) (χ x)

private def extendTest (χ : TestSpace X) : TestSpace X →ₗ[ℂ] GlobalTest n where
  toFun u := whole (cutTest χ (whole u))
  map_add' := by
    intro f g
    ext x
    exact add_mul (f x) (g x) (χ x)
  map_smul' := by
    intro a f
    ext x
    exact mul_assoc a (f x) (χ x)

private lemma ext_supp (χ : TestSpace X) (u : TestSpace X) :
    tsupport (extendTest χ u) ⊆ tsupport χ :=
  tsupport_mul_subset_right (f := ⇑u)

private lemma ext_pair (χ : TestSpace X) (u : TestSpace X) (v : GlobalTest n) :
    pairCLM v (extendTest χ u) = pair (cutTest χ v) u := by
  rw [pair_apply]
  apply integral_congr_ae
  filter_upwards with x
  change u x * χ x * v x = v x * χ x * u x
  ring

theorem localized_action (F : Bolker.Family Y X r) (χ : TestSpace Y) (ψ : TestSpace X) :
    ∃ T : Action n, T.form = localized F χ ψ := by
  have ex (j : Fin r) : ∃ A : FioLimits.Op Y X, ∀ u v, pair v (A u) =
      phaseAction (F.P j).K u v := by
    obtain ⟨τ,hτ⟩ := existsCut (F.N j)
    obtain ⟨A,_,h⟩ := limits.1 (F.P j)
    obtain ⟨_,_,hr⟩ := h τ hτ
    exact ⟨A,fun u v => hr.action v u⟩
  choose A hA using ex
  obtain ⟨_,S,hS,_⟩ := dual_exists F
  let T := (extendTest χ).comp ((∑ j, A j).comp (restrictTest ψ))
  let R := (extendTest ψ).comp (S.toLinearMap.comp (restrictTest χ))
  have ht (u v) : pairCLM v (T u) = localized F χ ψ u v := by
    rw [show T u = extendTest χ ((∑ j, A j) (cutTest ψ u)) from rfl,ext_pair]
    change testPairing (cutTest χ v) _ = _
    rw [← pair_apply,pair_comm]
    simp only [LinearMap.sum_apply,map_sum,localized]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pair_comm,pair_apply]
    exact hA j _ _
  have hr (u v) : pairCLM u (R v) = localized F χ ψ u v := by
    rw [show R v = extendTest ψ (S (cutTest χ v)) from rfl,ext_pair]
    exact (integral_congr_ae (.of_forall fun x => mul_comm _ _)).trans (hS _ _)
  have adj (u v) : pairCLM v (T u) = pairCLM (R v) u :=
    (ht u v).trans ((hr u v).symm.trans (pair_comm _ _))
  have hp (u) : tsupport (T u) ⊆ tsupport χ := ext_supp χ _
  have hq (v) : tsupport (R v) ⊆ tsupport ψ := ext_supp ψ _
  have ct := transpose_continuous T R ⟨_,χ.hasCompactSupport,Set.subset_univ _,hp⟩
    (fun u v => (pair_apply _ _).symm.trans ((adj u v).trans (pair_apply _ _)))
  have cr := transpose_continuous R T ⟨_,ψ.hasCompactSupport,Set.subset_univ _,hq⟩
    (fun v u => (pair_apply _ _).symm.trans (((hr u v).trans (ht u v).symm).trans
      ((pair_comm _ _).trans (pair_apply _ _))))
  exact ⟨⟨⟨T,ct⟩,⟨R,cr⟩,fun _ _ _ => ⟨_,Set.subset_univ _,χ.hasCompactSupport,fun u _ => hp u⟩,
    fun _ _ _ => ⟨_,Set.subset_univ _,ψ.hasCompactSupport,fun v _ => hq v⟩,adj⟩,
      funext fun u => funext (ht u)⟩

/-- A single cutoff suffices on every image of a fixed support stage. -/
private lemma insert_stage (P : EndTest n) (hp : Composition.Controlled P)
    (η : GlobalTest n) :
    ∃ α : GlobalTest n, ∀ φ : GlobalTest n, cutTest α (P (cutTest η φ)) = P (cutTest η φ) := by
  obtain ⟨K,hK,hc,h⟩ := hp _ η.tsupport_subset η.hasCompactSupport
  obtain ⟨α,ha⟩ := ProperAction.compact_cutoff (U := ⊤) hc hK
  refine ⟨α,fun φ => ?_⟩
  have sub : tsupport (P (cutTest η φ)) ⊆ K :=
    h _ (tsupport_mul_subset_right (f := ⇑φ) (g := ⇑η))
  ext x
  change P (cutTest η φ) x * α x = _
  by_cases hx : x ∈ tsupport (P (cutTest η φ))
  · rw [(ha x (sub hx)).self_of_nhds,mul_one]
  · simp [image_eq_zero_of_notMem_tsupport hx]

lemma cut_move (u v χ : GlobalTest n) :
    pairCLM (cutTest χ v) u = pairCLM v (cutTest χ u) := by
  rw [pair_apply,pair_apply]
  apply integral_congr_ae
  filter_upwards with x
  change u x * (v x * χ x) = u x * χ x * v x
  ring

private lemma outside (χ : TestSpace X) :
    ∃ η : GlobalTest n, ∀ u : GlobalTest n, cutTest χ (cutTest η u) = cutTest χ u := by
  obtain ⟨η,hη⟩ := ProperAction.compact_cutoff (U := ⊤) χ.hasCompactSupport (Set.subset_univ _)
  refine ⟨η,fun u => ?_⟩
  ext x
  change u x * η x * χ x = u x * χ x
  by_cases hx : x ∈ tsupport χ
  · rw [(hη x hx).self_of_nhds,mul_one]
  · simp [image_eq_zero_of_notMem_tsupport hx]

abbrev FullFamily (n k : ℕ) := Bolker.Family (n := n) (l := n) ⊤ ⊤ k

def graph {k : ℕ} (G : FullFamily n k) : Form n :=
  fun u v => ∑ j, phaseAction (G.P j).K u v

theorem recover {s t : ℝ} (F : Bolker.Family Y X r) (χ : TestSpace Y) (ψ : TestSpace X)
    {k : ℕ} (G : FullFamily n k) (D : Set (Bolker.Rel n n)) (hG : Bolker.Hyp G D 0)
    {K L : GlobalKernel n} (hK : Weight s K) (hL : Weight (-t) L)
    (P Q : Action n) (hP : ∀ u v, P.form u v = AN19.kernelAction K u v)
    (hQ : ∀ u v, Q.form u v = AN19.kernelAction L u v)
    (h : SmoothForm (fun u v => localized F χ ψ u v - graph G (P.fwd u) (Q.rev v))) :
    Factorization F χ ψ s t := by
  obtain ⟨η,hη⟩ := outside ψ
  obtain ⟨δ,hδ⟩ := outside χ
  obtain ⟨α,hα⟩ := insert_stage P.fwd P.bd η
  obtain ⟨β,hβ⟩ := insert_stage Q.rev Q.bd' δ
  obtain ⟨p,hp,ep⟩ := localized_symbol hK.proper.1 α η
  obtain ⟨q,hq,eq⟩ := localized_symbol hL.proper.1 δ β
  obtain ⟨g,hg,eg⟩ := h
  have smooth : ContDiff ℝ ∞ g := contDiffOn_univ.mp
    (hg.mono (fun _ _ => ⟨trivial,trivial⟩))
  obtain ⟨e,he,ee⟩ := remainder_symbol smooth δ η (s-t)
  refine ⟨k,G,D,p,q,e,hG,by simpa using hp,by simpa using hq,he,?_⟩
  intro φ
  let u := P.fwd (cutTest η φ)
  have hu : ⇑u = JointExpansions.AN19.Op p φ := by
    obtain ⟨a,ha⟩ := weight_test hp φ
    have ea : a = u := by
      apply pair_ext
      intro v
      rw [pair_apply,ha,ep,← hP,Action.form,cut_move,hα]
    rw [← ea,ha]
  refine ⟨u,hu,?_⟩
  intro w hw v
  have out : testPairing (JointExpansions.AN19.Op q w) v = graph G u (Q.rev (cutTest δ v)) := by
    rw [eq,← hQ,Action.form,Q.adj,pair_comm,cut_move,hβ,pair_comm,pair_apply]
    exact (integral_congr_ae (.of_forall fun x => mul_comm _ _)).trans (hw _)
  have er := eg (cutTest η φ) (cutTest δ v)
  dsimp only at er
  rw [localized,hη,hδ,AN19.kernelAction,smoothKernel_apply hg] at er
  rw [out,ee,← er]
  exact add_sub_cancel _ _

/-- Closure under composition with both proper weights, modulo a smooth
kernel. The single-patch variant below allows different output families
for the different middle phases. -/
def GraphComposition : Prop :=
  ∀ {n r : ℕ} {X Y : Opens (E n)} (F : Bolker.Family Y X r)
    (C : Set (Bolker.Rel n n)) (m : ℝ), Bolker.Hyp F C m →
    ∀ (χ : TestSpace Y) (ψ : TestSpace X), Covers F ψ →
    ∀ s : ℝ, ∃ (K L : GlobalKernel n) (I O : Action n), Weight (-s) K ∧ Weight (s-m) L ∧
      (∀ u v, I.form u v = AN19.kernelAction K u v) ∧
      (∀ u v, O.form u v = AN19.kernelAction L u v) ∧
      ∃ (k : ℕ) (G : FullFamily n k) (D : Set (Bolker.Rel n n)), Bolker.Hyp G D 0 ∧
        SmoothForm (fun u v => localized F χ ψ (I.fwd u) (O.rev v) - graph G u v)

theorem weighted_of_composition (hL : GraphL2.Expected.bounded)
    (hc : GraphComposition) : GraphWeight.Expected.weighted := by
  apply weighted_of_factorizations hL
  intro n r X Y F C m hF χ ψ hψ s
  obtain ⟨T,hT⟩ := localized_action F χ ψ
  obtain ⟨K,L,I,O,hK,hL',hI,hO,k,G,D,hG,e⟩ := hc F C m hF χ ψ hψ s
  obtain ⟨A,hA⟩ := exists_weight (⊤ : Opens (E n)) s
  obtain ⟨B,hB⟩ := exists_weight (⊤ : Opens (E n)) (-(s-m))
  obtain ⟨P,hP⟩ := of_psi hA.proper
  obtain ⟨Q,hQ⟩ := of_psi hB.proper
  have hi := error_form hK (L := A) (by rwa [neg_neg]) hI hP
  have ho := error_form hB (L := L) (by rwa [neg_neg]) hQ hO
  apply recover F χ ψ G D hG hA hB P Q hP hQ
  rw [← hT] at e ⊢
  exact undo T I O P Q _ hi ho e

namespace DiagonalWeight
abbrev Base (n : ℕ) := E n × E n
abbrev Point (n : ℕ) := Base n × E n
def cone (n : ℕ) : Set (Point n) := {p | p.2 ≠ 0}

lemma phase_partial (j : Fin n) (p : Point n) :
    phasePartial diagonalPhase j p = inner ℝ (EuclideanSpace.single j 1) (p.1.1 - p.1.2) := by
  let L : Point n →L[ℝ] E n :=
    (ContinuousLinearMap.fst ℝ (E n) (E n) - ContinuousLinearMap.snd ℝ (E n) (E n)).comp
      (ContinuousLinearMap.fst ℝ (Base n) (E n))
  let M := ContinuousLinearMap.snd ℝ (Base n) (E n)
  change fderiv ℝ (fun q => inner ℝ (L q) (M q)) p (0,EuclideanSpace.single j 1) = _
  rw [fderiv_inner_apply ℝ L.differentiableAt M.differentiableAt]
  rw [M.hasFDerivAt.fderiv,L.hasFDerivAt.fderiv]
  change inner ℝ (p.1.1-p.1.2) (EuclideanSpace.single j 1) +
    inner ℝ (0-0 : E n) p.2 = _
  rw [sub_zero,inner_zero_left,add_zero,real_inner_comm]

lemma dpartial (j : Fin n) (p h : Point n) :
    fderiv ℝ (phasePartial diagonalPhase j) p h =
    inner ℝ (EuclideanSpace.single j 1) (h.1.1-h.1.2) := by
  let A : Point n →L[ℝ] E n :=
    (ContinuousLinearMap.fst ℝ (E n) (E n) - ContinuousLinearMap.snd ℝ (E n) (E n)).comp
      (ContinuousLinearMap.fst ℝ (Base n) (E n))
  let B := (innerSL ℝ (EuclideanSpace.single j 1)).comp A
  rw [show phasePartial diagonalPhase j = ⇑B from funext (phase_partial j),
    B.hasFDerivAt.fderiv]
  rfl

lemma phase_legs (p : Point n) (hp : p ∈ cone n) :
    fderiv ℝ (fun x => diagonalPhase ((x,p.1.2),p.2)) p.1.1 ≠ 0 ∧
    fderiv ℝ (fun y => diagonalPhase ((p.1.1,y),p.2)) p.1.2 ≠ 0 := by
  change p.2 ≠ 0 at hp
  constructor
  · intro h
    have e := DFunLike.congr_fun h p.2
    unfold diagonalPhase dot at e
    erw [fderiv_inner_apply ℝ (f := fun x => x - p.1.2) (g := fun _ => p.2) (by fun_prop) (by fun_prop)] at e
    erw [((hasFDerivAt_id (𝕜 := ℝ) p.1.1).sub_const p.1.2).fderiv] at e
    simp [hp] at e
  · intro h
    have e := DFunLike.congr_fun h p.2
    unfold diagonalPhase dot at e
    erw [fderiv_inner_apply ℝ (f := fun x => p.1.1 - x) (g := fun _ => p.2) (by fun_prop) (by fun_prop)] at e
    erw [((hasFDerivAt_id (𝕜 := ℝ) p.1.2).const_sub p.1.1).fderiv] at e
    simp [hp] at e

theorem nondegenerate (n : ℕ) : NondegeneratePhase (cone n) diagonalPhase := by
  refine ⟨⟨⟨isOpen_ne_fun continuous_snd continuous_const,?_⟩,?_,?_⟩,?_⟩
  · intro q hq
    exact ⟨hq,fun r hr => smul_ne_zero hr.ne' hq⟩
  · exact (((contDiff_fst.fst).sub contDiff_fst.snd).inner ℝ contDiff_snd).contDiffOn
  · intro q _ r _
    exact real_inner_smul_right _ _ _
  intro q hq
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have e := DFunLike.congr_fun hc ((EuclideanSpace.single j 1,0),0)
    simp only [sum_apply,smul_apply,dpartial,
      sub_zero,EuclideanSpace.inner_single_left,PiLp.single_apply,
      zero_apply] at e
    simpa using e
  · intro h
    apply (phase_legs q hq.1).1
    have d : DifferentiableAt ℝ (fun z : Base n => diagonalPhase (z,q.2)) q.1 :=
      (differentiableAt_fst.sub differentiableAt_snd).inner ℝ (differentiableAt_const _)
    have a := d.hasFDerivAt.comp q.1.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1.1 q.1.2)
    change fderiv ℝ (fun z : Base n => diagonalPhase (z,q.2)) q.1 = 0 at h
    rw [h] at a
    exact a.fderiv

open Matching (Jet dilate)
variable {b : Base n → ℂ}

def amplitude (b : Base n → ℂ) (s : ℝ) (p : Point n) :=
  b p.1 * power s (p.1.1,p.2)

lemma angular (hb : HasCompactSupport b) :
    angularLocalization (cone n) (fun p : Point n => b p.1) := by
  refine ⟨tsupport b ×ˢ Metric.sphere 0 1,hb.isCompact.prod (isCompact_sphere _ _),?_,?_⟩
  · intro p hp
    have hn : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere] using hp.2
    exact norm_pos_iff.mp (hn.symm ▸ one_pos)
  intro p hp h
  have sub : p.1 ∈ tsupport b := (tsupport_comp_subset_preimage b continuous_fst) (a := p) hp
  refine ⟨sub,?_⟩
  simp [norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

open private cutoff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_03
lemma amp_classical (hb : HasCompactSupport b) (hd : ContDiff ℝ ∞ b) (s : ℝ) :
    classicalPhaseAmplitude Set.univ s (amplitude b s) := by
  let f : Point n → ℂ := fun p => b p.1 * (‖p.2‖ ^ s : ℝ)
  have hf (p : Point n) (hp : p ∈ cone n) : ContDiffAt ℝ ∞ f p :=
    (hd.contDiffAt.comp p contDiffAt_fst).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((contDiffAt_snd.norm ℝ hp).rpow_const_of_ne (p := s) (norm_ne_zero_iff.mpr hp)))
  have hom (z : Base n) (u : E n) (r : ℝ) (hr : 0 < r) :
      f (z,r • u) = (r ^ s : ℝ) • f (z,u) := by
    simp only [f,norm_smul,Real.norm_of_nonneg hr.le,Real.mul_rpow hr.le (norm_nonneg _),
      Complex.ofReal_mul,Complex.real_smul]
    ring
  obtain ⟨χ,hχ,_,hχ'⟩ := cutoff n
  let B : ℕ → Point n → ℂ := fun j p => if j = 0 then f p else 0
  refine Matching.classical_of_scaled (B := B)
    ((hd.comp contDiff_fst).mul ((power_smooth s).comp (contDiff_fst.fst.prodMk contDiff_snd)))
    hχ ?_ ?_
  · intro j
    by_cases hj : j = 0
    · subst j
      simp only [B,ite_true,Nat.cast_zero,sub_zero]
      exact ⟨fun p hp => (hf p hp.2).contDiffWithinAt,fun z _ u _ => hom z u⟩
    · simp only [B,ite_eq_right hj,smul_zero]
      exact ⟨contDiffOn_const,by simp⟩
  intro d
  apply Matching.fromJets (nondegenerate n).1.1 (angular hb)
  · apply closure_mono
    intro p hp
    by_contra e
    have ez : b p.1 = 0 := not_not.mp e
    exact hp (by simp [amplitude,B,f,ez])
  intro K hK hc l
  obtain ⟨C,hC,hmin⟩ := hc.exists_forall_le'
    (continuous_snd.norm.continuousOn) (fun p hp => norm_pos_iff.mpr (hK hp))
  have large (r : ℝ) (hr : 1 ≤ r) (hr' : 2/C < r) (p : Point n) (hp : p ∈ K) :
      ∀ᶠ z : Point n in 𝓝 p, 2 ≤ ‖r • z.2‖ := by
    have H : 2 < ‖r • p.2‖ := by
      rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ r)]
      exact ((div_lt_iff₀ hC).mp hr').trans_le
        (mul_le_mul_of_nonneg_left (hmin p hp) (by linarith))
    have hcont : Continuous (fun z : Point n => ‖r • z.2‖) := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds H)] with z hz
    exact (show 2 < ‖r • z.2‖ from hz).le
  by_cases dz : d = 0
  · subst d
    simp only [Nat.cast_zero,sub_zero,Finset.range_zero,Finset.sum_empty]
    refine ⟨_,2/C, Jet.weight hc s l (f := f) (fun p hp => hf p (hK hp)),?_⟩
    intro r hr hr' p hp
    filter_upwards [large r hr hr' p hp] with z hz
    change amplitude b s (z.1,r • z.2) = _
    rw [← hom z.1 z.2 r (by linarith)]
    simp [amplitude,power,radius_tail hz,f]
  · refine ⟨_,2/C,Jet.weight hc (s-d) l (f := fun _ => 0) (fun _ _ => contDiffAt_const),?_⟩
    intro r hr hr' p hp
    filter_upwards [large r hr hr' p hp] with z hz
    simp [Function.comp_apply,Matching.dilate,B,amplitude,power,f,radius_tail hz,
      hχ' _ hz,mul_ite,Nat.pos_of_ne_zero dz]

lemma as_patch (hb : HasCompactSupport b) (hd : ContDiff ℝ ∞ b) (s : ℝ)
    (K : GlobalKernel n) (hk : IsAmplitudeKernel (ProperAction.cut b (power s)) K) :
    ∃ P : Patch (n := n) (m := n) ⊤ ⊤ n, P.order = s ∧ P.φ = diagonalPhase ∧
      P.Ω = cone n ∧ P.a = amplitude b s ∧ ∀ u v, phaseAction P.K u v = AN19.kernelAction K u v := by
  have sub : tsupport (amplitude b s) ⊆ tsupport (fun p : Point n => b p.1) :=
    tsupport_mul_subset_left (g := fun p : Point n => power s (p.1.1,p.2))
  have rep : productPhaseKernel (n := n) (m := n) ⊤ ⊤ (cone n) diagonalPhase s
      (amplitude b s) K := by
    obtain ⟨H,hc,hH,he⟩ := angular hb
    refine ⟨fun _ _ => ⟨⟨trivial,trivial⟩,trivial⟩,nondegenerate n,
      ⟨H,hc,hH,fun p hp => he p (sub hp)⟩,?_,?_⟩
    · rw [Module.finrank_prod,show Module.finrank ℝ (E n) = n by simp [E],
        (C05_01.diagonal_normalization n s).1]
      have eq : (rectangle (n := n) (m := n) ⊤ ⊤ : Set (Base n)) = Set.univ := by
        ext z; exact iff_of_true ⟨trivial,trivial⟩ trivial
      rw [eq]
      exact amp_classical hb hd s
    intro χ hχ v
    have e : (if n = 0 then fun _ => (0 : ℝ) else @diagonalPhase n) = diagonalPhase := by
      split
      · subst n
        funext q
        simp [diagonalPhase,dot,Subsingleton.elim q.2 0]
      · rfl
    rw [e]
    have heq (ε : ℝ) : phaseCutoffKernel diagonalPhase (amplitude b s) χ ε =
        cutoffKernel (ProperAction.cut b (power s)) χ ε :=
      (C05_01.diagonal_normalization n s).2.2 (ProperAction.cut b (power s)) χ ε
    simp_rw [heq]
    exact hk χ hχ v
  have supp : tsupport (amplitude b s) ⊆ ((Prod.fst '' tsupport b) ×ˢ
      (Prod.snd '' tsupport b)) ×ˢ Set.univ := by
    intro z hz
    have h : z.1 ∈ tsupport b :=
      tsupport_comp_subset_preimage b continuous_fst (a := z) (sub hz)
    exact ⟨⟨⟨_,h,rfl⟩,⟨_,h,rfl⟩⟩,trivial⟩
  exact ⟨⟨cone n,diagonalPhase,amplitude b s,s,K,rep,⟨_,_,hb.isCompact.image continuous_fst,Set.subset_univ _,
    hb.isCompact.image continuous_snd,Set.subset_univ _,supp⟩,fun p hp => phase_legs p hp.1.1⟩,
    rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

abbrev DP (n : ℕ) := Patch (n := n) (m := n) ⊤ ⊤ n

def IsWeightPatch (s : ℝ) (P : DP n) : Prop :=
  P.order = s ∧ P.φ = diagonalPhase ∧ P.Ω = cone n ∧
    ∃ b : Base n → ℂ, HasCompactSupport b ∧ ContDiff ℝ ∞ b ∧ P.a = amplitude b s

theorem local_patch {K : GlobalKernel n} {s : ℝ}
    (h : IsAmplitudeKernel (ProperAction.cut b (power s)) K)
    (hb : ContDiff ℝ ∞ b) (χ ψ : GlobalTest n) :
    ∃ P : DP n, IsWeightPatch s P ∧ ∀ u v,
      phaseAction P.K u v = AN19.kernelAction K (cutTest ψ u) (cutTest χ v) := by
  let d := fun z : Base n => χ z.1 * ψ z.2
  have hd : ContDiff ℝ ∞ d := (χ.contDiff.comp contDiff_fst).mul (ψ.contDiff.comp contDiff_snd)
  have hc : HasCompactSupport d := (kernelTensor χ ψ).hasCompactSupport
  obtain ⟨_,_,ha⟩ := classical_power (⊤ : Opens (E n)) s
  have ham := ProperAction.cut_amp (U := ⊤) (hd.mul hb).contDiffOn ha.1
  obtain ⟨L,hL,_⟩ := KernelLimit.distributionLimit (U := ⊤) ham
  obtain ⟨P,hp,ep,ec,ea,act⟩ := as_patch hc.mul_right (hd.mul hb) s L hL
  refine ⟨P,⟨hp,ep,ec,d*b,hc.mul_right,hd.mul hb,ea⟩,?_⟩
  intro u v
  rw [act]
  obtain ⟨τ,hτ⟩ := existsCut n
  apply tendsto_nhds_unique (hL τ hτ (kernelTensor v u))
  apply (h τ hτ (kernelTensor (cutTest χ v) (cutTest ψ u))).congr'
  filter_upwards with ε
  apply integral_congr_ae
  filter_upwards with z
  have eq : cutoffKernel (ProperAction.cut (d*b) (power s)) τ ε z =
      d z * cutoffKernel (ProperAction.cut b (power s)) τ ε z := by
    unfold cutoffKernel inverseFourier
    rw [mul_left_comm (d z),← integral_const_mul (d z)]
    congr 1
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [ProperAction.cut,Pi.mul_apply]
    ring
  erw [eq]
  change _ * (v z.1 * χ z.1 * (u z.2 * ψ z.2)) = χ z.1 * ψ z.2 * _ * (v z.1 * u z.2)
  ring

theorem both (s : ℝ) (ψ : TestSpace X) :
    ∃ (K : GlobalKernel n) (A : Action n) (P Q : DP n), Weight s K ∧
      (∀ u v, A.form u v = AN19.kernelAction K u v) ∧ IsWeightPatch s P ∧ IsWeightPatch s Q ∧
      (∀ (u : GlobalTest n) (v : TestSpace X),
        pair v (cutTest ψ (A.fwd u)) = phaseAction P.K u (whole v)) ∧
      ∀ (u : TestSpace X) (v : GlobalTest n),
        pair (cutTest ψ (A.rev v)) u = phaseAction Q.K (whole u) v := by
  obtain ⟨b,hb⟩ := ProperAction.cutoff (⊤ : Opens (E n))
  obtain ⟨_,_,hs⟩ := classical_power (⊤ : Opens (E n)) s
  obtain ⟨K,hk,hp,hl⟩ := ProperAction.quantize (U := ⊤) hs.1 b hb
  obtain ⟨A,ha⟩ := of_psi hp
  have hd : ContDiff ℝ ∞ b := contDiffOn_univ.mp (hb.1.mono (fun _ _ => ⟨trivial,trivial⟩))
  obtain ⟨θ,_,_,ins⟩ := ProperAction.insert_cutoff hp.2 (whole ψ)
  obtain ⟨P,hP,eP⟩ := local_patch hk hd (whole ψ) θ
  obtain ⟨Q,hQ,eQ⟩ := local_patch hk hd θ (whole ψ)
  refine ⟨K,A,P,Q,⟨hp,hl⟩,ha,hP,hQ,?_,?_⟩
  · intro u v
    rw [eP]
    refine Eq.trans ?_ (ins u (whole v)).1
    rw [← ha,Action.form,pair_apply]
    apply integral_congr_ae
    filter_upwards with x
    change v x * (A.fwd u x * ψ x) = A.fwd u x * (v x * ψ x)
    ring
  · intro u v
    rw [eQ]
    refine Eq.trans ?_ (ins v (whole u)).2
    rw [← ha,Action.form,A.adj,pair_apply]
    apply integral_congr_ae
    filter_upwards with x
    change A.rev v x * ψ x * u x = u x * ψ x * A.rev v x
    ring

/-- Pure phase-composition obligation. The end patches have exactly
diagonal phases and compact spatial amplitudes. The middle operator is
tested on the forward input and the transposed output of those patches. -/
def Triple : Prop :=
  ∀ {n r : ℕ} {X Y : Opens (E n)} (F : Bolker.Family Y X r)
    (C : Set (Bolker.Rel n n)) (m : ℝ), Bolker.Hyp F C m →
    ∀ (s : ℝ) (P Q : DP n), IsWeightPatch (-s) P → IsWeightPatch (s-m) Q →
    ∀ (U : GlobalTest n → TestSpace X) (V : GlobalTest n → TestSpace Y),
      (∀ u v, pair v (U u) = phaseAction P.K u (whole v)) →
      (∀ u v, pair (V v) u = phaseAction Q.K (whole u) v) →
      ∃ (k : ℕ) (G : FullFamily n k) (D : Set (Bolker.Rel n n)), Bolker.Hyp G D 0 ∧
        SmoothForm (fun u v => (∑ j, phaseAction (F.P j).K (U u) (V v)) - graph G u v)

theorem composition_of_triple (h : Triple) : GraphComposition := by
  intro n r X Y F C m hF χ ψ _ s
  obtain ⟨K,I,P,_,hK,hI,hP,_,i,_⟩ := both (-s) ψ
  obtain ⟨L,O,_,Q,hL,hO,_,hQ,_,o'⟩ := both (s-m) χ
  refine ⟨K,L,I,O,hK,hL,hI,hO,?_⟩
  exact h F C m hF s P Q hP hQ (fun u => cutTest ψ (I.fwd u))
    (fun v => cutTest χ (O.rev v)) i o'

end DiagonalWeight

/-- A compact set of frequencies is eventually inside the plateau
of the regularizing cutoff. The kernel is then one fixed smooth cutoff kernel. -/
lemma compact_frequency {N : ℕ} (P : Patch Y X N)
    (h : IsCompact (Prod.snd '' tsupport P.a)) :
    ∃ g : E n × E n → ℂ, ContDiff ℝ ∞ g ∧
      ∀ u v, phaseAction P.K u v = ∫ z, g z * productTest v u z := by
  obtain ⟨τ,hτ⟩ := existsCut N
  obtain ⟨D,hD⟩ := h.isBounded.exists_norm_le
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hτ.2.2
  have small : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖ε‖ * D < δ := by
    have ct : Continuous (fun r : ℝ => ‖r‖ * D) := by fun_prop
    exact (ct.continuousWithinAt (x := 0)).eventually
      (gt_mem_nhds (show ‖(0 : ℝ)‖ * D < δ by simpa using hδ))
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨r,hr,hr'⟩ := (pos.and small).exists
  have eq (ε : ℝ) (hε : ‖ε‖ * D < δ) (z : E n × E n) (t : E N) :
      P.a (z,t) * τ (ε • t) = P.a (z,t) := by
    by_cases e : P.a (z,t) = 0
    · simp [e]
    have ht := hD t ⟨(z,t),subset_tsupport _ e,rfl⟩
    have hτ' : τ (ε • t) = 1 := hball (by
      rw [Metric.mem_ball,dist_zero_right,norm_smul]
      exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_lt hε)
    rw [hτ',mul_one]
  refine ⟨cut P τ r,cut_smooth P hτ hr,?_⟩
  intro u v
  apply tendsto_nhds_unique (P.rep.2.2.2.2 τ hτ (productTest v u))
  apply tendsto_const_nhds.congr'
  filter_upwards [small] with ε he
  simp only [cut,phaseCutoffKernel,eq r hr',eq ε he]

lemma SmoothForm.sum {ι : Type} (s : Finset ι) (B : ι → Form n)
    (h : ∀ j, SmoothForm (B j)) : SmoothForm (fun u v => ∑ j ∈ s, B j u v) := by
  classical
  have hz : SmoothForm (fun _ _ : GlobalTest n => 0) := by
    refine ⟨0,contDiffOn_const,fun u v => ?_⟩
    rw [AN19.kernelAction,smoothKernel_apply (f := 0) contDiffOn_const]
    simp [kernelPairing]
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | @insert j s hj ih =>
    simpa [Finset.sum_insert hj] using (h j).sub (hz.sub ih)

theorem localized_smooth (F : Bolker.Family Y X r)
    (h : ∀ j, IsCompact (Prod.snd '' tsupport (F.P j).a))
    (χ : TestSpace Y) (ψ : TestSpace X) : SmoothForm (localized F χ ψ) := by
  unfold localized
  apply SmoothForm.sum
  intro j
  obtain ⟨g,hg,e⟩ := compact_frequency (F.P j) (h j)
  let k := fun z : E n × E n => g z * (χ z.1 * ψ z.2)
  have hk : Smooth ⊤ k := (hg.mul ((χ.contDiff.comp contDiff_fst).mul
    (ψ.contDiff.comp contDiff_snd))).contDiffOn
  refine ⟨k,hk,fun u v => ?_⟩
  dsimp only
  rw [e,AN19.kernelAction,smoothKernel_apply hk]
  apply integral_congr_ae
  filter_upwards with z
  change g z * (v z.1 * χ z.1 * (u z.2 * ψ z.2)) =
    g z * (χ z.1 * ψ z.2) * (v z.1 * u z.2)
  ring

theorem smooth_conjugates {F : Bolker.Family Y X r} (m s : ℝ)
    {χ : TestSpace Y} {ψ : TestSpace X} (h : SmoothForm (localized F χ ψ)) :
    ∃ B, Conjugates F χ ψ s (s-m) B := by
  obtain ⟨η,hη⟩ := outside ψ
  obtain ⟨δ,hδ⟩ := outside χ
  obtain ⟨g,hg,e⟩ := h
  have smooth : ContDiff ℝ ∞ g := contDiffOn_univ.mp
    (hg.mono (fun _ _ => ⟨trivial,trivial⟩))
  obtain ⟨a,ha',ea⟩ := remainder_symbol smooth δ η (s-(s-m))
  obtain ⟨B,hB⟩ := weight_map ha'
  have hb : Conjugates F χ ψ s (s-m) B := by
    intro φ z hz v
    refine (hB φ z hz (testToSchwartz n ℂ v)).trans ?_
    have er := e (cutTest η φ) (cutTest δ v)
    rw [localized,hη,hδ,AN19.kernelAction,smoothKernel_apply hg] at er
    exact (ea φ v).trans er.symm
  exact ⟨B,hb⟩

theorem estimate_smooth {F : Bolker.Family Y X r} {A : DistributionSpace X →L[ℂ] DistributionSpace Y}
    (ha : DualAction F A) (m : ℝ)
    (h : ∀ χ ψ, SmoothForm (localized F χ ψ)) : Estimate F m A := by
  intro χ ψ hψ s
  obtain ⟨B,hb⟩ := smooth_conjugates m s (h χ ψ)
  exact ⟨‖B‖,norm_nonneg _,of_conjugates ha hψ hb⟩

theorem estimate_zero_variables {F : Bolker.Family Y X r} (h : ∀ j, F.N j = 0)
    {A : DistributionSpace X →L[ℂ] DistributionSpace Y}
    (ha : DualAction F A) (m : ℝ) : Estimate F m A := by
  apply estimate_smooth ha m
  apply localized_smooth
  intro j
  have sub : Subsingleton (E (F.N j)) := by rw [h j]; infer_instance
  exact (Set.Subsingleton.finite (fun _ _ _ _ => Subsingleton.elim _ _)).isCompact

/-- In dimension zero the localized bilinear form is a scalar multiple of
evaluation at the unique point. This case needs no matching frequencies. -/
lemma zero_base_smooth {U V : Opens (E 0)}
    (F : Bolker.Family V U r) (χ : TestSpace V) (ψ : TestSpace U) :
    SmoothForm (localized F χ ψ) := by
  let c := ∑ j, phaseAction (F.P j).K ψ χ
  have hs : Smooth ⊤ (fun _ : E 0 × E 0 => c) := contDiffOn_const
  refine ⟨_,hs,?_⟩
  intro u v
  have eq : productTest (cutTest χ v) (cutTest ψ u) =
      (v 0 * u 0) • productTest χ ψ := by
    ext z
    change v z.1 * χ z.1 * (u z.2 * ψ z.2) = v 0 * u 0 * (χ z.1 * ψ z.2)
    rw [Subsingleton.elim z.1 (0 : E 0), Subsingleton.elim z.2 (0 : E 0)]
    ring
  have h0 : euclideanVolume 0 = Measure.dirac 0 := volume_euclideanSpace_eq_dirac _
  rw [AN19.kernelAction,smoothKernel_apply hs,kernelPairing,h0,Measure.dirac_prod_dirac,
    integral_dirac]
  simp only [localized,phaseAction,eq,map_smul,smul_eq_mul,← Finset.mul_sum]
  exact mul_comm _ c

def single (F : Bolker.Family Y X r) (j : Fin r) : Bolker.Family Y X 1 :=
  ⟨fun _ => F.N j, fun _ => F.P j⟩

open DiagonalWeight

/-- Only one positive-dimensional middle phase needs to be composed.
The output family and its canonical patch can depend on this phase. -/
def SingleComposition : Prop :=
  ∀ {n r : ℕ} {X Y : Opens (E n)} (F : Bolker.Family Y X r)
    (C : Set (Bolker.Rel n n)) (m : ℝ), Bolker.Hyp F C m →
    0 < n → ∀ (j : Fin r), 0 < F.N j → ∀ (s : ℝ) (P Q : DP n),
    IsWeightPatch (-s) P → IsWeightPatch (s-m) Q →
    ∀ (U : GlobalTest n → TestSpace X) (V : GlobalTest n → TestSpace Y),
      (∀ u v, pair v (U u) = phaseAction P.K u (whole v)) →
      (∀ u v, pair (V v) u = phaseAction Q.K (whole u) v) →
      ∃ (k : ℕ) (G : FullFamily n k) (D : Set (Bolker.Rel n n)), Bolker.Hyp G D 0 ∧
        SmoothForm (fun u v => (phaseAction (F.P j).K (U u) (V v)) - graph G u v)

theorem single_conjugates (hL : GraphL2.Expected.bounded) (hc : SingleComposition)
    (F : Bolker.Family Y X r) (C : Set (Bolker.Rel n n)) (m : ℝ) (hF : Bolker.Hyp F C m)
    (χ : TestSpace Y) (ψ : TestSpace X) (s : ℝ) (j : Fin r) :
    ∃ B, Conjugates (single F j) χ ψ s (s-m) B := by
  by_cases hn : n = 0
  · subst n
    exact smooth_conjugates m s (zero_base_smooth _ χ ψ)
  by_cases hz : F.N j = 0
  · apply smooth_conjugates
    apply localized_smooth
    intro i
    have hi : (single F j).N i = 0 := hz
    have sub : Subsingleton (E ((single F j).N i)) := by rw [hi]; infer_instance
    exact (Set.Subsingleton.finite (fun _ _ _ _ => Subsingleton.elim _ _)).isCompact
  obtain ⟨K,I,R,_,hK,hI,hR,_,i,_⟩ := both (-s) ψ
  obtain ⟨L,O,_,S,hL',hO,_,hS,_,o'⟩ := both (s-m) χ
  obtain ⟨k,G,D,hG,e⟩ := hc F C m hF (Nat.pos_of_ne_zero hn) j (Nat.pos_of_ne_zero hz) s R S hR hS
    (fun u => cutTest ψ (I.fwd u)) (fun v => cutTest χ (O.rev v)) i o'
  have ee : SmoothForm (fun u v =>
      localized (single F j) χ ψ (I.fwd u) (O.rev v) - graph G u v) := by
    simpa [localized,single] using e
  obtain ⟨T,hT⟩ := localized_action (single F j) χ ψ
  obtain ⟨A,hA⟩ := exists_weight (⊤ : Opens (E n)) s
  obtain ⟨B,hB⟩ := exists_weight (⊤ : Opens (E n)) (-(s-m))
  obtain ⟨P,hP⟩ := of_psi hA.proper
  obtain ⟨Q,hQ⟩ := of_psi hB.proper
  have hi := error_form hK (L := A) (by rwa [neg_neg]) hI hP
  have ho := error_form hB (L := L) (by rwa [neg_neg]) hQ hO
  apply conjugates_of_factorization hL
  apply recover _ χ ψ G D hG hA hB P Q hP hQ
  rw [← hT] at ee ⊢
  exact undo T I O P Q _ hi ho ee

theorem weighted_of_single (hL : GraphL2.Expected.bounded) (hc : SingleComposition) :
    GraphWeight.Expected.weighted := by
  classical
  intro d k V W F C m h
  refine ⟨covers_exists F,dual_exists F,?_⟩
  intro A ha χ ψ hψ s
  choose B hb using single_conjugates hL hc F C m h χ ψ s
  have ht : Conjugates F χ ψ s (s-m) (∑ j, B j) := by
    intro φ z hz v
    generalize (Finset.univ : Finset (Fin k)) = J
    induction J using Finset.induction_on with
    | empty =>
      have zero := coord_smul (s-m) 0 (0 : Hilbert d)
      simp only [zero_smul] at zero
      rw [Finset.sum_empty, Finset.sum_empty, zero_apply, zero]
      exact zero_mul ((coord (s-m) (0 : Hilbert d)).val (testToSchwartz d ℂ v))
    | @insert j J hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,add_apply,coord_add,add_apply,ih]
      simpa [single] using congrArg (· + ∑ i ∈ J,
        phaseAction (F.P i).K (cutTest ψ φ) (cutTest χ v)) (hb j φ z hz v)
  exact ⟨_,norm_nonneg _,of_conjugates ha hψ ht⟩

namespace Angular
open Bolker
variable {N : ℕ}

def locus (P : Patch Y X N) := criticalSet P.Ω P.φ ∩ phaseEssentialSupport P.a

/-- Extending a patch preserves the critical support and the twisted lift.
A point of the cone guarantees a nonzero frequency dimension. -/
private lemma global_model (P : Patch Y X N) (h : P.Ω.Nonempty) :
    ∃ Q : GraphMatchData.Global n N, Q.Ω = P.Ω ∧ Q.φ = P.φ ∧
      locus P = GraphMatchData.locus Q ∧ lift P = GraphMatchData.lift Q := by
  obtain ⟨q,hq⟩ := h
  have hn : 0 < N := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact (P.rep.2.1.1.1.2 _ hq).1 (Subsingleton.elim _ _)
  obtain ⟨Q,hΩ,hφ,ha,_⟩ := GraphPatchExtension.extendPatch hn P
  refine ⟨Q,hΩ,hφ,?_,?_⟩
  · simp only [locus,GraphMatchData.locus,hΩ,hφ,ha]
  · unfold lift GraphMatchData.lift
    rw [hφ]

lemma lift_eq (P : Patch Y X N) {q} (hq : q ∈ P.Ω) :
    lift P q = GraphMatchData.twist (phaseLift P.φ q) := by
  obtain ⟨Q,hΩ,hφ,_,e⟩ := global_model P ⟨q,hq⟩
  rw [e,← hφ]
  exact GraphMatchData.lift_eq Q (hΩ.symm ▸ hq)

/-- The slice with unit input covector norm is compact. Scaling it by
the desired norm and fixing the input covector gives a compact fiber. -/
theorem compact_fiber (P : Patch Y X N) (w : Axis n) (hw : w.2 ≠ 0) :
    IsCompact {c ∈ lift P '' locus P | c.2 = w} := by
  by_cases h : P.Ω.Nonempty
  · obtain ⟨Q,_,_,hl,he⟩ := global_model P h
    rw [hl,he]
    obtain ⟨K,hk,hs,ha⟩ := GraphMatchData.middle_slice Q true
    let scale := fun p : Matching.Leg n n N => (p.1,‖w.2‖ • p.2)
    have hi : scale '' K ⊆ GraphMatchData.locus Q := by
      rintro _ ⟨p,hp,rfl⟩
      exact GraphMatchData.scale_locus Q (hs hp) (norm_pos_iff.mpr hw)
    have eq : {c ∈ GraphMatchData.lift Q '' GraphMatchData.locus Q | c.2 = w} =
        (GraphMatchData.lift Q '' (scale '' K)) ∩ Prod.snd ⁻¹' {w} := by
      ext c
      constructor
      · rintro ⟨⟨q,hq,rfl⟩,e⟩
        refine ⟨⟨q,⟨_,ha q hq,?_⟩,rfl⟩,e⟩
        change (q.1,‖w.2‖ • ‖(GraphMatchData.lift Q q).2.2‖⁻¹ • q.2) = q
        rw [e,smul_inv_smul₀ (norm_ne_zero_iff.mpr hw)]
      · exact fun hc => ⟨Set.image_mono hi hc.1,hc.2⟩
    rw [eq]
    have hc : Continuous scale := by unfold scale; fun_prop
    have hlift := (GraphMatchData.lift_cont Q).mono
      (show scale '' K ⊆ Q.Ω from fun _ hp => (hi hp).1.1)
    exact ((hk.image hc).image_of_continuousOn hlift).inter_right
      (isClosed_singleton.preimage continuous_snd)
  · have empty : locus P = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun q hq => h ⟨q,hq.1.1⟩
    simp [empty]

theorem family_compact (F : Bolker.Family Y X r) (z : E n × E n) (hz : z.2 ≠ 0) :
    IsCompact {c ∈ relevant F | c.2 = object z} := by
  have hw : (object z).2 ≠ 0 := by
    change InnerProductSpace.toDual ℝ (E n) z.2 ≠ 0
    exact (map_ne_zero_iff _ (InnerProductSpace.toDual ℝ (E n)).injective).mpr hz
  convert isCompact_iUnion (fun j => compact_fiber (F.P j) (object z) hw) using 1
  ext c
  simp [relevant,active,locus,exists_and_right]
end Angular

namespace Binary
open Angular Bolker
variable {M N : ℕ} {X' Y' : Opens (E n)}

/-- The critical map of a diagonal composition. It need only preserve
the relation as a germ near the active critical points. -/
structure Refines (P : Patch Y X N) (G : Patch Y' X' M) : Prop where
  branch : ∀ q ∈ locus G, ∃ p ∈ locus P,
    lift G q = lift P p ∧ (Immersion P.φ p → Immersion G.φ q) ∧
    ∀ C : Set (Rel n n),
      (∀ᶠ t in 𝓝[criticalSet P.Ω P.φ] p, lift P t ∈ C) →
        ∀ᶠ t in 𝓝[criticalSet G.Ω G.φ] q, lift G t ∈ C

lemma Refines.trans {P : Patch Y X N} {G : Patch Y' X' M}
    {Y'' X'' : Opens (E n)} {k : ℕ} {H : Patch Y'' X'' k}
    (a : Refines P G) (b : Refines G H) : Refines P H := by
  constructor
  intro q hq
  obtain ⟨t,ht,e,i,g⟩ := b.branch q hq
  obtain ⟨p,hp,e',i',g'⟩ := a.branch t ht
  exact ⟨p,hp,e.trans e',i ∘ i',fun C => g C ∘ g' C⟩

lemma refines_of_map {P : Patch Y X N} {G : Patch Y' X' M}
    (f : ((E n × E n) × E M) → (E n × E n) × E N)
    (activeMap : Set.MapsTo f (locus G) (locus P))
    (cont : ∀ q ∈ locus G, ContinuousAt f q)
    (germ : ∀ q ∈ locus G, ∀ᶠ t in 𝓝[criticalSet G.Ω G.φ] q,
      f t ∈ criticalSet P.Ω P.φ ∧ lift G t = lift P (f t))
    (imm : ∀ q ∈ locus G, Immersion P.φ (f q) → Immersion G.φ q) : Refines P G := by
  constructor
  intro q hq
  have hg := germ q hq
  refine ⟨f q,activeMap hq,(hg.self_of_nhdsWithin hq.1).2,imm q hq,?_⟩
  intro C hc
  have ht : Tendsto f (𝓝[criticalSet G.Ω G.φ] q) (𝓝[criticalSet P.Ω P.φ] (f q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(cont q hq).continuousWithinAt,hg.mono fun _ h => h.1⟩
  filter_upwards [ht.eventually hc,hg] with t h e
  exact e.2.symm ▸ h

def singleton (P : Patch Y X N) : Family Y X 1 := ⟨fun _ => N,fun _ => P⟩

theorem refined_hyp {F : Family Y X r} {C : Set (Rel n n)} {m : ℝ}
    (h : Hyp F C m) {j : Fin r} {G : Patch Y' X' M} (e : Refines (F.P j) G) :
    Hyp (singleton G) C G.order := by
  have sub : relevant (singleton G) ⊆ relevant F := by
    intro c hc
    obtain ⟨i,q,hq,rfl⟩ := Set.mem_iUnion.mp hc
    obtain ⟨p,hp,eq,_⟩ := e.branch q hq
    exact Set.mem_iUnion.mpr ⟨j,p,hp,eq.symm⟩
  refine ⟨fun _ => rfl,h.inj.mono sub,?_,?_,fun c hc => h.embedded c (sub hc),
    family_compact _⟩
  · intro i q hq
    obtain ⟨p,hp,_,hi,_⟩ := e.branch q hq
    exact hi (h.immersed j p hp)
  · intro i q hq
    obtain ⟨p,hp,_,_,hg⟩ := e.branch q hq
    exact hg C (h.germs j p hp)

abbrev GlobalPatch := GraphMatchData.Global

theorem global_action (P : GlobalPatch n N) :
    ∃ A : Action n, ∀ u v, pair (A.rev v) u = phaseAction P.K u v := by
  obtain ⟨χ,hχ⟩ := existsCut N
  obtain ⟨T,R,h⟩ := limits.1 P
  obtain ⟨_,_,hr⟩ := h χ hχ
  obtain ⟨D,hD,hX,hs⟩ := hr.backward.support
  obtain ⟨E',hE,hY,ht⟩ := hr.forward.support
  have eq (u v) := (hr.transpose v u).trans (hr.action v u).symm
  have cr := transpose_continuous R T ⟨D,hD,hX,fun v => (hs v).1⟩ (fun v u => eq u v)
  have ct := transpose_continuous T R ⟨E',hE,hY,fun u => (ht u).1⟩ (by
    intro u v
    exact (integral_congr_ae (.of_forall fun x => mul_comm _ _)).trans
      ((eq u v).symm.trans (integral_congr_ae (.of_forall fun x => mul_comm _ _))))
  refine ⟨⟨⟨T,ct⟩,⟨R,cr⟩,fun _ _ _ => ⟨_,hY,hE,fun u _ => (ht u).1⟩,
    fun _ _ _ => ⟨_,hX,hD,fun v _ => (hs v).1⟩,?_⟩,fun u v => hr.transpose v u⟩
  intro u v
  change pairCLM v (T u) = pairCLM (R v) u
  rw [pair_comm,pair_apply,pair_comm u (R v),pair_apply]
  exact (eq u v).symm

/-- Right multiplication. The test output is extended by zero into
the whole coordinate space before the second multiplication. -/
def InputComposition : Prop :=
  ∀ {n N : ℕ} {X Y : Opens (E n)}, 0 < n → ∀ (P : Patch Y X N), 0 < N →
    ∀ (s : ℝ) (D : DP n), IsWeightPatch s D →
    ∀ (U : GlobalTest n → TestSpace X), (∀ u v, pair v (U u) = phaseAction D.K u (whole v)) →
    ∀ (T : FioLimits.Op Y X), (∀ u v, pair v (T u) = phaseAction P.K u v) →
      ∃ (M : ℕ) (G : GlobalPatch n M), 0 < M ∧ G.order = P.order + s ∧ Refines P G ∧
        SmoothForm (fun u v => pair v (whole (T (U u))) - phaseAction G.K u v)

/-- Left multiplication, with the weight acting by its transpose on tests. -/
def OutputComposition : Prop :=
  ∀ {n N : ℕ}, 0 < n → ∀ (P : GlobalPatch n N), 0 < N →
    ∀ (s : ℝ) (D : DP n), IsWeightPatch s D →
    ∀ (V : Action n), (∀ u v, pair (V.rev v) u = phaseAction D.K u v) →
      ∃ (M : ℕ) (G : GlobalPatch n M), G.order = s + P.order ∧ Refines P G ∧
        SmoothForm (fun u v => phaseAction P.K u (V.rev v) - phaseAction G.K u v)

lemma SmoothChain {f g h : Form n} (a : SmoothForm (fun u v => f u v - g u v))
    (b : SmoothForm (fun u v => g u v - h u v)) : SmoothForm (fun u v => f u v - h u v) := by
  have hz := a.sub a
  simpa only [sub_self,zero_sub,sub_neg_eq_add,sub_add_sub_cancel] using a.sub (hz.sub b)

theorem single_of_binary (hi : InputComposition) (ho : OutputComposition) :
    SingleComposition := by
  intro d k U W F C m h hdpos j hj s D E' hd he I O i o'
  obtain ⟨τ,hτ⟩ := existsCut (F.N j)
  obtain ⟨T,_,hT⟩ := limits.1 (F.P j)
  obtain ⟨_,_,ht⟩ := hT τ hτ
  obtain ⟨M,P,hm,hp,hr,a⟩ := hi hdpos (F.P j) hj _ D hd I i T (fun u v => ht.action v u)
  obtain ⟨V,hv⟩ := global_action E'
  obtain ⟨L,G,hg,hr',b⟩ := ho hdpos P hm _ E' he V hv
  have hG := refined_hyp h (hr.trans hr')
  have ez : G.order = 0 := by rw [hg,hp,h.order j]; ring
  rw [ez] at hG
  refine ⟨1,singleton G,C,hG,?_⟩
  have eq (u v) : pair (V.rev v) (whole (T (I u))) = phaseAction (F.P j).K (I u) (O v) :=
    (hv _ _).trans ((o' _ _).symm.trans (ht.action _ _))
  have hc := SmoothChain (f := fun u v => pair (V.rev v) (whole (T (I u))))
    (g := fun u v => phaseAction P.K u (V.rev v)) (h := fun u v => phaseAction G.K u v)
    (a.right V) b
  simpa [eq,graph,singleton] using hc

theorem weighted_of_binary (hL : GraphL2.Expected.bounded)
    (hi : InputComposition) (ho : OutputComposition) : GraphWeight.Expected.weighted :=
  weighted_of_single hL (single_of_binary hi ho)

namespace Match
open Matching
open private Data Data.mk crit legSmooth lift decode_scale from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
open private baseEq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry

lemma diagD (p : (E n × E n) × E n) (v : (E n × E n) × E n) :
    fderiv ℝ diagonalPhase p v =
      inner ℝ (p.1.1-p.1.2) v.2 + inner ℝ (v.1.1-v.1.2) p.2 := by
  let L := (ContinuousLinearMap.fst ℝ (E n) (E n) - ContinuousLinearMap.snd ℝ (E n) (E n)).comp
    (ContinuousLinearMap.fst ℝ (E n × E n) (E n))
  let R := ContinuousLinearMap.snd ℝ (E n × E n) (E n)
  change fderiv ℝ (fun p => inner ℝ (L p) (R p)) p v = _
  rw [fderiv_inner_apply ℝ L.differentiableAt R.differentiableAt,
    L.hasFDerivAt.fderiv,R.hasFDerivAt.fderiv]
  rfl

variable {k : ℕ} (L : Coordinates N k n) (b : E n)
  {f : Leg n n N → ℝ} {g : Leg n n k → ℝ}
  {A : Set (Leg n n N)} {B : Set (Leg n n k)} {S : Set (Matching.Point n n N k n)}

structure Region (L : Coordinates N k n) (b : E n)
    (A : Set (Leg n n N)) (B : Set (Leg n n k)) (S : Set (Matching.Point n n N k n)) : Prop where
  cone : PhaseCone S
  legs : ∀ q ∈ S, Matching.left L b q ∈ A ∧ Matching.right L b q ∈ B

variable {L b} (d : Region L b A B S) (hf : NondegeneratePhase A f)
    (hg : NondegeneratePhase B g)
include d hf hg

private lemma data : Data L b f g S :=
  Data.mk d.cone.1 (fun q h => (hf.1.1.2 _ (d.legs q h).1).1)
    (fun q h => hf.1.2.1.contDiffAt (hf.1.1.1.mem_nhds (d.legs q h).1))
    (fun q h => hg.1.2.1.contDiffAt (hg.1.1.1.mem_nhds (d.legs q h).2))

lemma equations_at {q} (hq : q ∈ criticalSet S (combined L b f g)) :
    ∀ h, equations L b f g q h = 0 := by
  rw [crit (data d hf hg)] at hq
  exact hq.2

lemma both_critical {q} (hq : q ∈ criticalSet S (combined L b f g)) :
    Matching.left L b q ∈ criticalSet A f ∧ Matching.right L b q ∈ criticalSet B g := by
  have eq := equations_at d hf hg hq
  refine ⟨⟨(d.legs q hq.1).1,fun j => ?_⟩,⟨(d.legs q hq.1).2,fun j => ?_⟩⟩
  · have e := eq (EuclideanSpace.single j 1,0,0)
    change phasePartial f j _ + fderiv ℝ g (Matching.right L b q) 0 = 0 at e
    simpa using e
  · have e := eq (0,EuclideanSpace.single j 1,0)
    change fderiv ℝ f (Matching.left L b q) 0 + phasePartial g j _ = 0 at e
    simpa using e

lemma outer_eq {q} (hq : q ∈ S) :
    phaseLift (combined L b f g) q = outer L b f g q :=
  lift (data d hf hg) hq

omit d hf hg
lemma diag_base {p : (E n × E n) × E n} (h : p ∈ criticalSet (cone n) diagonalPhase) :
    p.1.1 = p.1.2 := by
  have e := (phaseGeometry (nondegenerate n)).2.1
  rw [e] at h
  have he := DFunLike.congr_fun h.2 (p.1.1-p.1.2)
  change fderiv ℝ diagonalPhase p (0,p.1.1-p.1.2) = 0 at he
  rw [diagD] at he
  simpa [sub_eq_zero] using he

lemma input_lift {L : Coordinates N n n} {S : Set (Matching.Point n n N n n)}
    (D : Region L b A (cone n) S) (h : NondegeneratePhase A f)
    {q} (hq : q ∈ criticalSet S (combined L b f diagonalPhase)) :
    phaseLift (combined L b f diagonalPhase) q = phaseLift f (Matching.left L b q) := by
  have hc := both_critical D h (nondegenerate n) hq
  have e := diag_base hc.2
  rw [outer_eq D h (nondegenerate n) hq.1]
  refine Prod.ext (Prod.ext rfl e.symm) ?_
  change (outer L b f diagonalPhase q).2 = (phaseLift f (Matching.left L b q)).2
  unfold outer
  dsimp only
  rw [baseEq h.1 hc.1.1,baseEq (nondegenerate n).1 hc.2.1]
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  let p := Matching.left L b q
  let t := Matching.right L b q
  have eq := equations_at D h (nondegenerate n) hq (0,0,v)
  change fderiv ℝ f p ((0,v),0) + fderiv ℝ diagonalPhase t ((v,0),0) = 0 at eq
  change fderiv ℝ f p ((u,0),0) + fderiv ℝ diagonalPhase t ((0,v),0) =
    fderiv ℝ f p ((u,v),0)
  rw [diagD] at eq ⊢
  have add := map_add (fderiv ℝ f p) (((u,0),0) : Leg n n N) ((0,v),0)
  simp only [Prod.mk_add_mk,add_zero,zero_add] at add
  simp only [inner_zero_right,zero_add,sub_zero,zero_sub,inner_neg_left] at eq ⊢
  rw [add]
  linarith

lemma output_lift {L : Coordinates n k n} {S : Set (Matching.Point n n n k n)}
    (D : Region L b (cone n) B S) (h : NondegeneratePhase B g)
    {q} (hq : q ∈ criticalSet S (combined L b diagonalPhase g)) :
    phaseLift (combined L b diagonalPhase g) q = phaseLift g (Matching.right L b q) := by
  have hc := both_critical D (nondegenerate n) h hq
  have e := diag_base hc.1
  rw [outer_eq D (nondegenerate n) h hq.1]
  refine Prod.ext (Prod.ext e rfl) ?_
  change (outer L b diagonalPhase g q).2 = (phaseLift g (Matching.right L b q)).2
  unfold outer
  dsimp only
  rw [baseEq (nondegenerate n).1 hc.1.1,baseEq h.1 hc.2.1]
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  let p := Matching.left L b q
  let t := Matching.right L b q
  have eq := equations_at D (nondegenerate n) h hq (0,0,u)
  change fderiv ℝ diagonalPhase p ((0,u),0) + fderiv ℝ g t ((u,0),0) = 0 at eq
  change fderiv ℝ diagonalPhase p ((u,0),0) + fderiv ℝ g t ((0,v),0) =
    fderiv ℝ g t ((u,v),0)
  rw [diagD] at eq ⊢
  have add := map_add (fderiv ℝ g t) (((u,0),0) : Leg n n k) ((0,v),0)
  simp only [Prod.mk_add_mk,add_zero,zero_add] at add
  simp only [inner_zero_right,zero_add,sub_zero,zero_sub,inner_neg_left] at eq ⊢
  rw [add]
  linarith

open private unpack unpackSmooth unpackOnto from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
open AN15 (hess)
abbrev Pt (n N k : ℕ) := Matching.Point n n N k n

def jac (L : Coordinates N k n) (b : E n) (q : Pt n N k) :=
  fderiv ℝ (unpack L b) q.2

def dlft (L : Coordinates N k n) (b : E n) (q v : Pt n N k) : Leg n n N :=
  ((v.1.1,(jac L b q v.2).2.2),(jac L b q v.2).1)
def drgt (L : Coordinates N k n) (b : E n) (q v : Pt n N k) : Leg n n k :=
  (((jac L b q v.2).2.2,v.1.2),(jac L b q v.2).2.1)

lemma jac_inj {q : Pt n N k} (h : (L q.2).1 ≠ 0) :
    Function.Injective (jac L b q) := by
  have dim : Module.finrank ℝ (E (N+k+n)) = Module.finrank ℝ (Block N k n) :=
    L.toLinearEquiv.finrank_eq
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim
    (f := (jac L b q).toLinearMap)).mpr (unpackOnto L b h)

include d hf hg
lemma smooth : IsPhase S (combined L b f g) := by
  refine ⟨d.cone,fun q h => ?_,fun q h r hr => ?_⟩
  · obtain ⟨l,t⟩ := legSmooth (data d hf hg) h
    exact (((hf.1.2.1.contDiffAt (hf.1.1.1.mem_nhds (d.legs q h).1)).comp q l).add
      ((hg.1.2.1.contDiffAt (hg.1.1.1.mem_nhds (d.legs q h).2)).comp q t)).contDiffWithinAt
  · have h₁ := hf.1.2.2 _ (d.legs q h).1 r hr
    have h₂ := hg.1.2.2 _ (d.legs q h).2 r hr
    unfold combined Matching.left Matching.right
    simp only [map_smul, decode_scale b _ hr, Prod.smul_fst, Prod.smul_snd, mul_add]
    exact congrArg₂ (· + ·) h₁ h₂

lemma first {q : Pt n N k} (hq : q ∈ S) (v : Pt n N k) :
    fderiv ℝ (combined L b f g) q v =
    fderiv ℝ f (Matching.left L b q) (dlft L b q v) +
    fderiv ℝ g (Matching.right L b q) (drgt L b q v) := by
  have i := hasFDerivAt_id (𝕜 := ℝ) q
  have u := ((unpackSmooth L b (hf.1.1.2 _ (d.legs q hq).1).1).differentiableAt
    (by simp)).hasFDerivAt.comp q i.snd
  have a := ((hf.1.2.1.contDiffAt (hf.1.1.1.mem_nhds (d.legs q hq).1)).differentiableAt
    (by simp)).hasFDerivAt.comp q ((i.fst.fst.prodMk u.snd.snd).prodMk u.fst)
  have c := ((hg.1.2.1.contDiffAt (hg.1.1.1.mem_nhds (d.legs q hq).2)).differentiableAt
    (by simp)).hasFDerivAt.comp q ((u.snd.snd.prodMk i.fst.snd).prodMk u.snd.fst)
  exact DFunLike.congr_fun (a.add c).fderiv v

lemma second {q : Pt n N k} (hq : q ∈ criticalSet S (combined L b f g)) (v w : Pt n N k) :
    hess (combined L b f g) q v w =
    hess f (Matching.left L b q) (dlft L b q v) (dlft L b q w) +
    hess g (Matching.right L b q) (drgt L b q v) (drgt L b q w) := by
  have i := hasFDerivAt_id (𝕜 := ℝ) q
  have hu := unpackSmooth L b (hf.1.1.2 _ (d.legs q hq.1).1).1
  have u := (hu.differentiableAt (by simp)).hasFDerivAt.comp q i.snd
  have j := (((hu.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp q i.snd).clm_apply (hasFDerivAt_const w.2 q)
  rw [ContinuousLinearMap.comp_zero,zero_add] at j
  have a := (((hf.1.2.1.contDiffAt (hf.1.1.1.mem_nhds (d.legs q hq.1).1)).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp q
      ((i.fst.fst.prodMk u.snd.snd).prodMk u.fst)
  have c := (((hg.1.2.1.contDiffAt (hg.1.1.1.mem_nhds (d.legs q hq.1).2)).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp q
      ((u.snd.snd.prodMk i.fst.snd).prodMk u.snd.fst)
  have df := a.clm_apply (((hasFDerivAt_const w.1.1 q).prodMk j.snd.snd).prodMk j.fst)
  have dg := c.clm_apply ((j.snd.snd.prodMk (hasFDerivAt_const w.1.2 q)).prodMk j.snd.fst)
  have dd := ((((smooth d hf hg).2.1.contDiffAt (d.cone.1.mem_nhds hq.1)).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const w q)
  have e := dd.unique ((df.add dg).congr_of_eventuallyEq
    (Filter.eventually_of_mem (d.cone.1.mem_nhds hq.1) fun p hp => first d hf hg hp w))
  have ee := DFunLike.congr_fun e v
  let t := fderiv ℝ (fderiv ℝ (unpack L b)) q.2 v.2 w.2
  let a' := hess f (Matching.left L b q) (dlft L b q v) (dlft L b q w)
  let c' := hess g (Matching.right L b q) (drgt L b q v) (drgt L b q w)
  change fderiv ℝ (combined L b f g) q 0 + hess (combined L b f g) q v w =
    (fderiv ℝ f (Matching.left L b q) ((0,t.2.2),t.1) + a') +
    (fderiv ℝ g (Matching.right L b q) ((t.2.2,0),t.2.1) + c') at ee
  rw [map_zero,zero_add,add_add_add_comm] at ee
  change _ = equations L b f g q t + (a' + c') at ee
  rw [equations_at d hf hg hq t,zero_add] at ee
  exact ee

lemma immersed {q : Pt n N k} (hq : q ∈ criticalSet S (combined L b f g))
    (i : Immersion f (Matching.left L b q)) (j : Immersion g (Matching.right L b q)) :
    Immersion (combined L b f g) q := by
  intro v hθ hy
  let p := Matching.left L b q
  let t := Matching.right L b q
  let a := jac L b q v.2
  have nz := (hf.1.1.2 _ (d.legs q hq.1).1).1
  have test (u : Block N k n) :
      hess f p ((0,a.2.2),a.1) ((0,u.2.2),u.1) +
      hess g t ((a.2.2,v.1),a.2.1) ((u.2.2,0),u.2.1) = 0 := by
    obtain ⟨w,hw⟩ := unpackOnto L b nz u
    have e := hθ w
    rw [second d hf hg hq] at e
    change jac L b q w = u at hw
    rw [← hw]
    exact e
  have ei : (a.2.2,a.1) = 0 := by
    apply i
    · intro w
      have e := test (w,0,0)
      change hess f p _ (0,w) + hess g t _ 0 = 0 at e
      rw [map_zero,add_zero] at e
      exact e
    · intro y
      have e := hy y
      rw [second d hf hg hq] at e
      simp only [dlft,drgt,map_zero,Prod.fst_zero,Prod.snd_zero] at e
      change hess f p _ ((y,0),0) + hess g t _ 0 = 0 at e
      rw [map_zero,add_zero] at e
      exact e
  have ex : a.2.2 = 0 := congrArg Prod.fst ei
  have et : a.1 = 0 := congrArg Prod.snd ei
  have ej : (v.1,a.2.1) = 0 := by
    apply j
    · intro w
      have e := test (0,w,0)
      rw [ex,et] at e
      change hess f p 0 0 + hess g t _ (0,w) = 0 at e
      rw [map_zero,zero_add] at e
      exact e
    · intro y
      have e := test (0,0,y)
      rw [ex,et] at e
      change hess f p 0 _ + hess g t _ ((y,0),0) = 0 at e
      rw [map_zero,zero_apply,zero_add] at e
      exact e
  have ev : v.1 = 0 := congrArg Prod.fst ej
  have ea : a.2.1 = 0 := congrArg Prod.snd ej
  refine Prod.ext ev (jac_inj (b := b) (q := q) nz ?_)
  rw [Prod.snd_zero,map_zero]
  exact Prod.ext et (Prod.ext ea ex)

omit d hf hg
lemma diag_hess (p v w : (E n × E n) × E n) :
    hess diagonalPhase p v w =
      inner ℝ (v.1.1-v.1.2) w.2 + inner ℝ (w.1.1-w.1.2) v.2 := by
  let L := (ContinuousLinearMap.fst ℝ (E n) (E n) - ContinuousLinearMap.snd ℝ (E n) (E n)).comp
    (ContinuousLinearMap.fst ℝ (E n × E n) (E n))
  let R := ContinuousLinearMap.snd ℝ (E n × E n) (E n)
  let A := (innerSL ℝ w.2).comp L + (innerSL ℝ (w.1.1-w.1.2)).comp R
  have e : (fun z => fderiv ℝ diagonalPhase z w) = ⇑A := by
    funext z
    rw [diagD,real_inner_comm w.2]
    rfl
  have h : ContDiff ℝ ∞ (@diagonalPhase n) := L.contDiff.inner ℝ R.contDiff
  have a := (h.contDiffAt.fderiv_right (m := ∞) (by simp) (x₀ := p)).differentiableAt (by simp)
  have he := (a.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).fderiv
  rw [e,A.hasFDerivAt.fderiv,ContinuousLinearMap.comp_zero,zero_add] at he
  rw [real_inner_comm w.2]
  exact DFunLike.congr_fun he.symm v

lemma diag_immersion (p : (E n × E n) × E n) : Immersion diagonalPhase p := by
  intro v h g
  have a := h v.1
  have b := g v.2
  rw [diag_hess] at a b
  change inner ℝ (0-v.1) v.1 + inner ℝ (0-0 : E n) v.2 = 0 at a
  change inner ℝ (0-v.1) 0 + inner ℝ (v.2-0) v.2 = 0 at b
  exact Prod.ext (by simpa using a) (by simpa using b)

def Regular (φ : Leg n n N → ℝ) (p : Leg n n N) : Prop :=
  ∀ t : E N, (∀ u, hess φ p u (0,t) = 0) → t = 0

lemma regular_of_phase {p} (h : NondegeneratePhase A f) (hp : p ∈ criticalSet A f) :
    Regular f p := by
  intro t ht
  let G := fun q => (fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ (E n × E n) (E N))
  have sur := ((phaseGeometry h).2.2.2 p hp).1
  obtain ⟨v,hv⟩ := sur (innerSL ℝ t).toLinearMap
  let R := (ContinuousLinearMap.compL ℝ (E N) (Leg n n N) ℝ).flip
    (ContinuousLinearMap.inr ℝ (E n × E n) (E N))
  have d := (((h.1.2.1.contDiffAt (h.1.1.1.mem_nhds hp.1)).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have e := DFunLike.congr_fun hv t
  change fderiv ℝ G p v t = inner ℝ t t at e
  have dg : HasFDerivAt G (R.comp (hess f p)) p := R.hasFDerivAt.comp p d
  rw [dg.fderiv] at e
  exact inner_self_eq_zero.mp (e.symm.trans (ht v))

lemma independent {p} (h : IsPhase A f) (hp : p ∈ A) (r : Regular f p) :
    LinearIndependent ℝ (fun j => fderiv ℝ (phasePartial f j) p) := by
  have d := (((h.2.1.contDiffAt (h.1.1.mem_nhds hp)).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  apply Fintype.linearIndependent_iff.mpr
  intro c he i
  let t : E N := (EuclideanSpace.equiv (Fin N) ℝ).symm c
  have e : t = 0 := by
    apply r
    intro u
    have eq (j : Fin N) : fderiv ℝ (phasePartial f j) p u =
        hess f p u (0,EuclideanSpace.single j 1) := by
      unfold phasePartial
      rw [(d.clm_apply (hasFDerivAt_const (0,EuclideanSpace.single j (1:ℝ)) p)).fderiv,
        ContinuousLinearMap.comp_zero,zero_add]
      rfl
    have a := DFunLike.congr_fun he u
    rw [sum_apply] at a
    simp only [smul_apply,eq,zero_apply] at a
    have et : ∑ j, c j • (EuclideanSpace.single j (1:ℝ) : E N) = t := by
      change ∑ j, t j • (EuclideanSpace.single j (1:ℝ) : E N) = t
      simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr t
    have b := congrArg ((hess f p u).comp (ContinuousLinearMap.inr ℝ (E n × E n) (E N))) et
    rw [map_sum] at b
    simp only [map_smul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply] at b
    exact b.symm.trans a
  exact congrArg (fun t : E N => t i) e

include d hf hg
lemma split_regular {q : Pt n N k} (hq : q ∈ criticalSet S (combined L b f g))
    (t : E (N+k+n)) (h : ∀ u, hess (combined L b f g) q u (0,t) = 0)
    (x y : E n) (w : Block N k n) :
    let a := jac L b q t
    hess f (Matching.left L b q) ((x,w.2.2),w.1) ((0,a.2.2),a.1) +
    hess g (Matching.right L b q) ((w.2.2,y),w.2.1) ((a.2.2,0),a.2.1) = 0 := by
  obtain ⟨v,hv⟩ := unpackOnto L b (hf.1.1.2 _ (d.legs q hq.1).1).1 w
  change jac L b q v = w at hv
  rw [← hv]
  exact (second d hf hg hq ((x,y),v) (0,t)).symm.trans (h _)
omit d hf hg

lemma input_nondegenerate {L : Coordinates N n n} {S : Set (Pt n N n)}
    (D : Region L b A (cone n) S) (h : NondegeneratePhase A f) :
    NondegeneratePhase S (combined L b f diagonalPhase) := by
  have hs := smooth D h (nondegenerate n)
  refine ⟨hs,fun q hq => ?_⟩
  have hc := (both_critical D h (nondegenerate n) hq).1
  refine ⟨independent hs hq.1 ?_,?_⟩
  · intro t ht
    let a := jac L b q t
    have e := split_regular D h (nondegenerate n) hq t ht
    have test (x y : E n) (w : Block N n n) :
        hess f (Matching.left L b q) ((x,w.2.2),w.1) ((0,a.2.2),a.1) +
        (inner ℝ (w.2.2-y) a.2.1 + inner ℝ a.2.2 w.2.1) = 0 := by
      simpa only [diag_hess,sub_zero] using e x y w
    have aux (y z : E n) : inner ℝ (-y) a.2.1 + inner ℝ a.2.2 z = 0 := by
      have eq := test 0 y (0,z,0)
      change hess f _ 0 _ + (inner ℝ (0-y) a.2.1 + inner ℝ a.2.2 z) = 0 at eq
      simpa using eq
    have ex : a.2.2 = 0 := by simpa using aux 0 a.2.2
    have ey : a.2.1 = 0 := by simpa using aux a.2.1 0
    have ez : a.1 = 0 := by
      apply regular_of_phase h hc
      rintro ⟨⟨x,y⟩,w⟩
      have eq := test x 0 (w,0,y)
      rw [ex,ey] at eq
      simp at eq; exact eq
    apply jac_inj (b := b) (q := q) (h.1.1.2 _ hc.1).1
    rw [map_zero]
    exact Prod.ext ez (Prod.ext ey ex)
  · rw [input_lift D h hq]
    exact (h.2 _ hc).2

lemma output_nondegenerate {L : Coordinates n k n} {S : Set (Pt n n k)}
    (D : Region L b (cone n) B S) (h : NondegeneratePhase B g) :
    NondegeneratePhase S (combined L b diagonalPhase g) := by
  have hs := smooth D (nondegenerate n) h
  refine ⟨hs,fun q hq => ?_⟩
  have hc := (both_critical D (nondegenerate n) h hq).2
  refine ⟨independent hs hq.1 ?_,?_⟩
  · intro t ht
    let a := jac L b q t
    have e := split_regular D (nondegenerate n) h hq t ht
    have test (x y : E n) (w : Block n k n) :
        (inner ℝ (x-w.2.2) a.1 + inner ℝ (-a.2.2) w.1) +
        hess g (Matching.right L b q) ((w.2.2,y),w.2.1) ((a.2.2,0),a.2.1) = 0 := by
      simpa only [diag_hess,zero_sub] using e x y w
    have aux (x z : E n) : inner ℝ x a.1 + inner ℝ (-a.2.2) z = 0 := by
      have eq := test x 0 (z,0,0)
      change (inner ℝ (x-0) a.1 + inner ℝ (-a.2.2) z) + hess g _ 0 _ = 0 at eq
      simpa using eq
    have ex : a.2.2 = 0 := by simpa using aux 0 a.2.2
    have ey : a.1 = 0 := by simpa using aux a.1 0
    have ez : a.2.1 = 0 := by
      apply regular_of_phase h hc
      rintro ⟨⟨x,y⟩,w⟩
      have eq := test 0 y (0,w,x)
      rw [ex,ey] at eq
      simp at eq; exact eq
    apply jac_inj (b := b) (q := q) (D.legs q hq.1).1
    rw [map_zero]
    exact Prod.ext ey (Prod.ext ez ex)
  · rw [output_lift D h hq]
    exact (h.2 _ hc).2

lemma refines_from_lift {M : ℕ} {P : FioLimits.Patch Y X N} {G : GlobalPatch n M}
    {φ : Leg n n M → ℝ} (ep : G.φ = φ)
    (π : Leg n n M → Leg n n N)
    (critMap : ∀ q ∈ criticalSet G.Ω φ, π q ∈ criticalSet P.Ω P.φ)
    (activeMap : ∀ q ∈ locus G, π q ∈ phaseEssentialSupport P.a)
    (cont : ∀ q ∈ G.Ω, ContinuousAt π q)
    (he : ∀ q ∈ criticalSet G.Ω φ, phaseLift φ q = phaseLift P.φ (π q))
    (hi : ∀ q ∈ criticalSet G.Ω φ, Immersion P.φ (π q) → Immersion φ q) :
    Refines P G := by
  subst φ
  refine refines_of_map π (fun q hq => ⟨critMap q hq.1,activeMap q hq⟩)
    (fun q hq => cont q hq.1.1) ?_ (fun q hq => hi q hq.1)
  intro q hq
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine ⟨critMap t ht,?_⟩
  rw [lift_eq G ht.1,lift_eq P (critMap t ht).1,he t ht]

theorem input_refines {L : Coordinates N n n} {P : FioLimits.Patch Y X N}
    {G : GlobalPatch n (N+n+n)} (D : Region L b P.Ω (cone n) G.Ω)
    (ep : G.φ = combined L b P.φ diagonalPhase)
    (ha : ∀ q ∈ locus G, Matching.left L b q ∈ phaseEssentialSupport P.a) :
    Refines P G := by
  have h := P.rep.2.1
  have g := nondegenerate n
  exact refines_from_lift ep (Matching.left L b)
    (fun _ hq => (both_critical D h g hq).1) ha
    (fun _ hq => (legSmooth (data D h g) hq).1.continuousAt)
    (fun _ hq => input_lift D h hq) (fun _ hq hi => immersed D h g hq hi (diag_immersion _))

theorem output_refines {L : Coordinates n N n} {P : FioLimits.Patch Y X N}
    {G : GlobalPatch n (n+N+n)} (D : Region L b (cone n) P.Ω G.Ω)
    (ep : G.φ = combined L b diagonalPhase P.φ)
    (ha : ∀ q ∈ locus G, Matching.right L b q ∈ phaseEssentialSupport P.a) :
    Refines P G := by
  have h := P.rep.2.1
  have g := nondegenerate n
  exact refines_from_lift ep (Matching.right L b)
    (fun _ hq => (both_critical D g h hq).2) ha
    (fun _ hq => (legSmooth (data D g h) hq).2.continuousAt)
    (fun _ hq => output_lift D h hq) (fun _ hq hi => immersed D g h hq (diag_immersion _) hi)
end Match

/-- At a critical point of the matched phase the two outer derivatives
come from the respective factors. The essential projections let us use
their nonzero-leg hypotheses. -/
private lemma matched_legs {P : GlobalPatch n N} {Q : GlobalPatch n M}
    (d : GraphMatchData.Data P Q) :
    ∀ q ∈ criticalSet d.S d.phase ∩ phaseEssentialSupport d.amp,
      fderiv ℝ (fun x => d.phase ((x,q.1.2),q.2)) q.1.1 ≠ 0 ∧
      fderiv ℝ (fun y => d.phase ((q.1.1,y),q.2)) q.1.2 ≠ 0 := by
  intro q hq
  have r : Match.Region d.L 0 P.Ω Q.Ω d.S := ⟨d.cone,d.legs⟩
  obtain ⟨hp,hq'⟩ := Match.both_critical r P.rep.2.1 Q.rep.2.1 hq.1
  obtain ⟨ep,eq⟩ := d.essential q hq.1.1 hq.2
  simp only [GraphMatchData.Data.phase, Matching.combined, Matching.left, Matching.right,
    fderiv_add_const, fderiv_const_add]
  exact ⟨(P.legs _ ⟨hp,ep⟩).1,(Q.legs _ ⟨hq',eq⟩).2⟩

/-- The same cutoffs are used in both limits. Their difference identifies
the full composition modulo a smooth kernel on the whole rectangle. -/
theorem matched_patch (hN : 0 < N) (hM : 0 < M) {P : GlobalPatch n N} {Q : GlobalPatch n M}
    (d : GraphMatchData.Data P Q) (hd : NondegeneratePhase d.S d.phase)
    (T : FioLimits.Op (n := n) (m := n) ⊤ ⊤)
    (ht : ∀ v u, pair v (T u) = phaseAction Q.K u v) :
    ∃ G : GlobalPatch n (N+M+n), G.Ω = d.S ∧ G.φ = d.phase ∧ G.order = P.order + Q.order ∧
      (∀ q ∈ locus G, Matching.left d.L 0 q ∈ phaseEssentialSupport P.a ∧
        Matching.right d.L 0 q ∈ phaseEssentialSupport Q.a) ∧
      SmoothForm (fun u v => phaseAction P.K (T u) v - phaseAction G.K u v) := by
  obtain ⟨K,hK,hl⟩ := GraphMatchLimit.limit hN hM P Q d hd
  obtain ⟨α,β,g,hα,hβ,hg,hr⟩ := GraphMatchRemainder.remainder hN hM P Q d T ht
  obtain ⟨A,B,hA,hB,hs⟩ := d.properSupport
  let G : GlobalPatch n (N+M+n) :=
    ⟨d.S,d.phase,d.amp,P.order + Q.order,K,hK,
      ⟨A,B,hA,Set.subset_univ _,hB,Set.subset_univ _,hs⟩,matched_legs d⟩
  have sm : Smooth ⊤ g := hg.contDiffOn
  refine ⟨G,rfl,rfl,rfl,fun q hq => d.essential q hq.1.1 hq.2,g,sm,?_⟩
  intro u v
  rw [AN19.kernelAction,smoothKernel_apply sm]
  exact tendsto_nhds_unique (tendsto_const_nhds.sub (hl α β hα hβ u v)) (hr u v)

open private compareActions from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.GraphPatchExtension

/-- A global test giving the same input pairings on X gives the same
output as the local test. Localize the output test to the compact output
projection before invoking the extended transpose. -/
private lemma extended_pair {P : Patch Y X N} {P' : GlobalPatch n N}
    (ha : P'.a = P.a) (T : FioLimits.Op Y X) (R : FioLimits.Op X Y)
    (fw : ∀ u v, phaseAction P'.K (whole u) v = pair v (whole (T u)))
    (bw : ∀ v z, phaseAction P'.K z (whole v) = pair (whole (R v)) z)
    (u : TestSpace X) (z : GlobalTest n)
    (hu : ∀ v : TestSpace X, pair v u = pair (whole v) z) (w : GlobalTest n) :
    pair w (whole (T u)) = phaseAction P'.K z w := by
  obtain ⟨A,B,hA,hY,hB,_,hs⟩ := P.properSupport
  rw [← ha] at hs
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff hA hY
  have ins (a : GlobalTest n) :
      phaseAction P'.K a w = phaseAction P'.K a (whole (cutTest χ w)) := by
    apply compareActions P' P' rfl rfl hA hB hs
    intro p hp
    change w p.1 * a p.2 = w p.1 * χ p.1 * a p.2
    rw [(hχ _ hp.1).self_of_nhds,mul_one]
  rw [← fw,ins (whole u),ins z,bw,bw]
  exact hu (R (cutTest χ w))

theorem output_composition : OutputComposition := by
  intro n N hn P hN s D hd V hv
  obtain ⟨d⟩ := GraphMatchData.exists_data hn hN D P
  have r : Match.Region d.L 0 (cone n) P.Ω d.S := by
    rw [← hd.2.2.1]
    exact ⟨d.cone,d.legs⟩
  have nd : NondegeneratePhase d.S d.phase := by
    rw [GraphMatchData.Data.phase,hd.2.1]
    exact Match.output_nondegenerate r P.rep.2.1
  obtain ⟨τ,hτ⟩ := existsCut N
  obtain ⟨T,R,h⟩ := limits.1 P
  obtain ⟨_,_,ht⟩ := h τ hτ
  obtain ⟨G,eΩ,eφ,eord,proj,sm⟩ := matched_patch hn hN d nd T ht.action
  refine ⟨_,G,by rw [eord,hd.1],?_,?_⟩
  · apply Match.output_refines (L := d.L) (b := 0)
    · rw [eΩ]
      exact r
    · rw [eφ,GraphMatchData.Data.phase,hd.2.1]
    · exact fun q hq => (proj q hq).2
  · have eq (u v) : phaseAction P.K u (V.rev v) = phaseAction D.K (T u) v :=
      (ht.action _ _).symm.trans (hv _ _)
    simpa only [eq] using sm

theorem input_composition : InputComposition := by
  intro n N X Y hn P hN s D hd U hu T ht
  obtain ⟨P',hΩ,hφ,ha,hord,ext⟩ := GraphPatchExtension.extendPatch hN P
  obtain ⟨d⟩ := GraphMatchData.exists_data hN hn P' D
  have r : Match.Region d.L 0 P.Ω (cone n) d.S := by
    rw [← hΩ,← hd.2.2.1]
    exact ⟨d.cone,d.legs⟩
  have nd : NondegeneratePhase d.S d.phase := by
    rw [GraphMatchData.Data.phase,hφ,hd.2.1]
    exact Match.input_nondegenerate r P.rep.2.1
  obtain ⟨σ,hσ⟩ := existsCut n
  obtain ⟨J,_,hJ⟩ := limits.1 D
  obtain ⟨_,_,hj⟩ := hJ σ hσ
  obtain ⟨G,eΩ,eφ,eord,proj,sm⟩ := matched_patch hN hn d nd J hj.action
  refine ⟨_,G,by omega,by rw [eord,hord,hd.1],?_,?_⟩
  · apply Match.input_refines (L := d.L) (b := 0)
    · rw [eΩ]
      exact r
    · rw [eφ,GraphMatchData.Data.phase,hφ,hd.2.1]
    · intro q hq
      rw [← ha]
      exact (proj q hq).1
  · obtain ⟨τ,hτ⟩ := existsCut N
    obtain ⟨_,R,hR⟩ := limits.1 P
    obtain ⟨_,_,hr⟩ := hR τ hτ
    obtain ⟨fw,bw⟩ := ext T R (fun v u => ht u v) hr.transpose
    have eq (u v) : pair v (whole (T (U u))) = phaseAction P'.K (J u) v :=
      extended_pair ha T R fw bw (U u) (J u)
        (fun w => (hu u w).trans (hj.action _ _).symm) v
    simpa only [eq] using sm

end Binary
end Transport

/-- Local Sobolev mapping and duality, conditional on the order-zero graph bound. -/
theorem weighted_conditional (hL : GraphL2.Expected.bounded) : GraphWeight.Expected.weighted :=
  Transport.Binary.weighted_of_binary hL
    Transport.Binary.input_composition Transport.Binary.output_composition

end JointExpansions.AN19.GraphWeight

theorem _root_.«JointExpansions».«AN19».«GraphWeight».«weighted» : _root_.«JointExpansions».«AN19».«GraphWeight».«Expected».«weighted» :=
  @_root_.«JointExpansions».«AN19».«GraphWeight».«weighted_conditional» (@_root_.«JointExpansions».«AN19».«GraphL2».«bounded»)
