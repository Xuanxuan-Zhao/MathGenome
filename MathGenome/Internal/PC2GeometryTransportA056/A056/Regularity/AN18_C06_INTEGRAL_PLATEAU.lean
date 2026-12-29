import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_INTEGRAL_PLATEAU
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_GEOMETRIC_COMPACTNESS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_CONE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.CycleReduction
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatPushEvaluation
import Mathlib.Topology.Order.IsLUB

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_C06_GEOMETRIC_COMPACTNESS
open Filter Set Topology
open scoped ENNReal
namespace A056.Flat
open private compactBox from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.FlatPushEvaluation

variable {N : ℕ} {m : ℤ}

-- A constant sequence of identity maps converges to the clamp on the support.
private lemma fixedPush {B F : AmbientCurrent N m} {f : E N → E N}
    (hb : CompactNormal B) (he : EqOn f id (currentSupport B))
    (hp : IsPushLimit B f F) : F = B := by
  obtain ⟨_,_,_,G,_,hg,_⟩ := SmoothHomotopy.endpointData hb
    contDiff_id contDiff_id LipschitzWith.id LipschitzWith.id
  have hu : TendstoUniformlyOn (fun _ : ℕ => @id (E N)) f atTop (currentSupport B) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => Eventually.of_forall fun _ x hx =>
      by simpa [he hx] using hε
  have hw := NormalPush.continuity (F := fun _ => id) (R := fun _ => G) hb isOpen_univ (subset_univ _)
    (fun _ => LipschitzWith.id.lipschitzOnWith) hu hp
    (fun _ => Cone.smoothLimit hb contDiff_id hg)
  apply ContinuousLinearMap.ext
  intro α
  exact (tendsto_nhds_unique (hw α) tendsto_const_nhds).trans (Cone.idPair hb hg α)

-- Transport the cone and its evaluation formula along the same degree equality as boundaryD.
private lemma coneDegree {k : ℤ} (e : k+1 = m) (S : AmbientCurrent N (k+1))
    (hs : CompactNormal S) (hi : IsIntegerRectifiable S) :
    ∃ T : AmbientCurrent N m, CompactNormal T ∧ IsIntegerRectifiable T ∧
      ∀ α : AmbientTest N k, T ((Eq.mp (congrArg
        (fun j => AmbientTest N k →L[ℝ] AmbientTest N j) e) (formD ⊤ k)) α) =
          S (formD ⊤ k α) := by
  subst m
  exact ⟨S,hs,hi,fun _ => rfl⟩


private def Fills (B : AmbientCurrent N (m-1)) (S : AmbientCurrent N m) :=
  IsCompact (currentSupport S) ∧ IsIntegralCurrent S ∧ currentBoundary S = B

-- Minimize inside K. The retraction then compares the limit to every filling.
private lemma minimize (gc : Spec.geometricCompactness)
    {B : AmbientCurrent N (m-1)} (hb : IsIntegralCurrent B)
    {K : Set (E N)} (hk : IsCompact K)
    (start : ∃ S : AmbientCurrent N m, Fills B S ∧ currentSupport S ⊆ K)
    (clamp : ∀ S : AmbientCurrent N m, Fills B S →
      ∃ U : AmbientCurrent N m, Fills B U ∧ currentSupport U ⊆ K ∧ currentMass U ≤ currentMass S) :
    ∃ T : AmbientCurrent N m, Fills B T ∧
      ∀ S : AmbientCurrent N m, Fills B S → currentMass T ≤ currentMass S := by
  let D := {r : ℝ≥0∞ | ∃ S : AmbientCurrent N m, Fills B S ∧
    currentSupport S ⊆ K ∧ currentMass S = r}
  obtain ⟨S₀,h₀,hs₀⟩ := start
  have hd : D.Nonempty := ⟨_,S₀,h₀,hs₀,rfl⟩
  obtain ⟨u,hu,ht,hm⟩ := exists_seq_tendsto_sInf hd (OrderBot.bddBelow _)
  change ∀ j, ∃ S : AmbientCurrent N m, Fills B S ∧
    currentSupport S ⊆ K ∧ currentMass S = u j at hm
  choose S hS hs he using hm
  have hi (j) := (hS j).2.1
  have hbd (j) := (hS j).2.2
  have hfin : u 0 < ∞ := (he 0) ▸ (hi 0).2.1
  obtain ⟨_,_,realize⟩ := gc
  obtain ⟨_,hr⟩ := realize N
  obtain ⟨φ,T,hφ,hT,hsT,hw,hl,_⟩ := (hr m).2.2 K S (max (u 0) (currentMass B))
    hk hs hi (max_lt hfin hb.2.1) (fun j => by
      rw [he j,hbd j]
      exact ⟨(hu (Nat.zero_le j)).trans (le_max_left _ _),le_max_right _ _⟩)
  have hbT : currentBoundary T = B := by
    apply ContinuousLinearMap.ext
    intro α
    have h := hw (boundaryD ⊤ m α)
    change Tendsto (fun j => currentBoundary (S (φ j)) α) atTop (𝓝 (currentBoundary T α)) at h
    simp only [hbd] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  refine ⟨T,⟨hk.of_isClosed_subset (SmoothPush.closedSupport T) hsT,hT,hbT⟩,?_⟩
  intro A ha
  obtain ⟨U,hU,hsU,hle⟩ := clamp A ha
  have hlim : Tendsto (fun j => currentMass (S (φ j))) atTop (𝓝 (sInf D)) := by
    simp only [he]
    exact ht.comp hφ.tendsto_atTop
  rw [hlim.liminf_eq] at hl
  exact hl.trans ((sInf_le (show currentMass U ∈ D from ⟨U,hU,hsU,rfl⟩)).trans hle)

theorem integralPlateau_conditional (gc : Spec.geometricCompactness) :
    Spec.integralPlateau := by
  intro N m B hm _ hK hB hcycle htotal
  have hb : CompactNormal B := ⟨hK,hB.2⟩
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E N)).mp hK.isBounded
  let R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hball := hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0))
  obtain ⟨S,hs,_,hd,_,hi⟩ := Cone.filling (by omega) hR hb hball hcycle
    (fun h => htotal (by omega))
  obtain ⟨A,ha,hai,he⟩ := coneDegree (sub_add_cancel m 1) S hs (hi hB.1.2.1)
  have had : currentBoundary A = B :=
    ContinuousLinearMap.ext fun α => (he α).trans (hd α)
  have hfa : Fills B A :=
    ⟨ha.1,⟨⟨CycleReduction.localNormal ha.2,hai,by rw [had]; exact hB.1.2.1⟩,ha.2⟩,had⟩
  obtain ⟨L,hL⟩ := isBounded_iff_forall_norm_le.mp (hK.union ha.1).isBounded
  let a : E N := WithLp.toLp 2 fun _ => -|L|
  let b : E N := WithLp.toLp 2 fun _ => |L|
  let K := {x : E N | ∀ i, x i ∈ Icc (a i) (b i)}
  have box : IsChainBox K := ⟨a,b,fun _ => neg_le_self (abs_nonneg _),rfl⟩
  have cover : currentSupport B ∪ currentSupport A ⊆ K := by
    intro x hx i
    have h := (PiLp.norm_apply_le x i).trans ((hL x hx).trans (le_abs_self L))
    rw [Real.norm_eq_abs,abs_le] at h
    exact h
  obtain ⟨_,_,hbox⟩ := boxes
  obtain ⟨c,d,_,_,hl,_,hrange,hfix,_⟩ := hbox box
  have retract (U : AmbientCurrent N m) (hu : Fills B U) :
      ∃ V : AmbientCurrent N m, Fills B V ∧ currentSupport V ⊆ K ∧
        currentMass V ≤ currentMass U := by
    obtain ⟨V,⟨_,hv,hsub,hbd⟩,hM,hI,hJ⟩ :=
      MapHomotopy.push (T := U) ⟨hu.1,hu.2.1.2⟩ hl
    rw [hu.2.2] at hbd
    have eq := fixedPush hb (hfix.mono (subset_union_left.trans cover)) hbd
    exact ⟨V,⟨hv.1,⟨⟨CycleReduction.localNormal hv.2,hI hu.2.1.1.2.1,
      hJ hu.2.1.1.2.2⟩,hv.2⟩,eq⟩,hsub.trans ((image_subset_range _ _).trans hrange),
      by simpa using hM⟩
  obtain ⟨T,ht,hmin⟩ := minimize gc hB (compactBox box)
    ⟨A,hfa,subset_union_right.trans cover⟩ retract
  exact ⟨T,ht.1,ht.2.1,ht.2.2,fun U hc hi hd => hmin U ⟨hc,hi,hd⟩⟩

end A056.Flat

theorem _root_.«A056».«Flat».«integralPlateau» : _root_.«A056».«Flat».«Spec».«integralPlateau» :=
  @_root_.«A056».«Flat».«integralPlateau_conditional» (@_root_.«A056».«Flat».«geometricCompactness»)
