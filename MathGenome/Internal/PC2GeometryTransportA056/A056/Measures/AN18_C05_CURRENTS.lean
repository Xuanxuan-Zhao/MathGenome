import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C05_CURRENTS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonCompactness
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace MeasureTheory Filter Topology Set
open scoped ENNReal CompactlySupported ContDiff
namespace A056.Currents

theorem representation : CurrentsSpec.representation := CurrentMeasure.representation
theorem restriction : CurrentsSpec.restriction := CurrentMeasure.restriction
theorem outside : CurrentsSpec.outside := current_outside
theorem degreeZero : CurrentsSpec.degreeZero := currentBoundary_degreeZero
theorem square : CurrentsSpec.square := currentBoundary_square

theorem lowerSemicontinuity : CurrentsSpec.lowerSemicontinuity := by
  intro N U m S T h V
  refine iSup_le fun α => iSup_le fun hs => iSup_le fun hb => ?_
  have ht := ENNReal.tendsto_ofReal (h α)
  exact ht.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall fun i =>
    le_iSup_of_le α (le_iSup_of_le hs (le_iSup_of_le hb le_rfl))))

open RadonRepresentation
open private pair post line coordPair ev from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonRepresentation
open private functionalOf rep_iff apply_res res mass_rep from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure

section
variable {d : ℕ} {Ω : Set (E d)} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

private lemma action_limit (ho : IsOpen Ω)
    {μ : ℕ → LocalVectorMeasure ↥Ω (RadonRepresentation.Dual V)}
    {ν : LocalVectorMeasure ↥Ω (RadonRepresentation.Dual V)}
    {L : ℕ → tests Ω V ∞ →ₗ[ℝ] ℝ} {M : tests Ω V ∞ →ₗ[ℝ] ℝ}
    (h : ∀ i, Represents (L i) (μ i)) (g : Represents M ν)
    (hc : LocalVectorMeasure.VaguelyConverges atTop μ ν)
    (f : tests Ω V ∞) : Tendsto (fun i => L i f) atTop (𝓝 (M f)) := by
  have := ho.locallyCompactSpace
  let b := Module.finBasis ℝ V
  let a := fun j => post (b.coord j).toContinuousLinearMap f.val
  obtain ⟨s,hs,hfs,hk⟩ := exists_isOpen_superset_and_isCompact_closure f.val.hasCompactSupport.isCompact
  let W : RCOpen ↥Ω := ⟨s,hs,hk⟩
  have ha (j) : tsupport (a j) ⊆ W.val := by
    apply Subset.trans _ hfs
    apply closure_mono
    intro x hx hz
    exact hx (show (b.coord j).toContinuousLinearMap (f.val x) = 0 by
      rw [show f.val x = 0 from hz,map_zero])
  have eq {P : tests Ω V ∞ →ₗ[ℝ] ℝ} {ρ : LocalVectorMeasure ↥Ω (RadonRepresentation.Dual V)}
      (hp : Represents P ρ) :
      P f = ∑ j, ∫ᵛ x, a j x ∂•(ρ.coordinate W (ev (b j))) := by
    obtain ⟨hr,σ,hm,hu,hp,he⟩ := hp
    have := hr.2.1
    rw [he]
    change pair hm hu f.val = _
    have e : f.val = ∑ j, post (line (b j)) (a j) := by
      ext x
      rw [CompactlySupportedContinuousMap.sum_apply]
      exact (b.sum_repr (f.val x)).symm
    rw [e,map_sum]
    exact Finset.sum_congr rfl fun j _ => (coordPair ρ hm hu hp (b j) W (a j) (ha j)).symm
  simp only [fun i => eq (h i), eq g]
  exact tendsto_finsetSum _ fun j _ => hc (ev (b j)) (a j) W (ha j)
end

variable {N : ℕ} {U : Opens (E N)} {m : ℤ}

private lemma extract (S : ℕ → Current U m)
    (hb : ∀ V : Opens (E N), IsCompact (closure (V : Set (E N))) →
      closure (V : Set (E N)) ⊆ U → (⨆ i, currentMassOn (S i) V) < ⊤) :
    ∃ (φ : ℕ → ℕ) (T : Current U m), StrictMono φ ∧ HasLocallyFiniteMass T ∧
      currentWeaklyConverges atTop (S ∘ φ) T := by
  have := U.isOpen.locallyCompactSpace
  have hf (i) : HasLocallyFiniteMass (S i) := fun V hc hs =>
    lt_of_le_of_lt (le_iSup (fun j => currentMassOn (S j) V) i) (hb V hc hs)
  choose μ hμ using fun i => (representation (S i) (hf i)).1.exists
  have bound (K : Set ↥U) (hk : IsCompact K) : (⨆ i, (μ i).variation K) < ⊤ := by
    obtain ⟨D,hd,hkd,hdu⟩ := exists_compact_between (hk.image continuous_subtype_val)
      U.isOpen (Subtype.coe_image_subset _ _)
    let V : Opens (E N) := ⟨interior D,isOpen_interior⟩
    have hs : closure (V : Set (E N)) ⊆ D := closure_minimal interior_subset hd.isClosed
    refine lt_of_le_of_lt (iSup_mono fun i => ?_)
      (hb V (hd.of_isClosed_subset isClosed_closure hs) (hs.trans hdu))
    rw [mass_rep (hμ i)]
    exact measure_mono (image_subset_iff.mp hkd)
  obtain ⟨φ,ν,hφ,_,hc,_⟩ := vectorRadonCompactness μ bound
  obtain ⟨T,ht⟩ := (CurrentMeasure.converse ν).1.exists
  refine ⟨φ,T,hφ,(CurrentMeasure.converse ν).2 T ht,fun α => ?_⟩
  have hh := action_limit U.isOpen (μ := μ ∘ φ) (L := fun i => functionalOf (S (φ i)))
    (fun i => (rep_iff _ _).mp (hμ (φ i))) ((rep_iff _ _).mp ht) hc (res U _ α)
  simpa only [apply_res, Function.comp_apply] using hh

theorem compactness : CurrentsSpec.compactness := by
  intro N U m S hb
  obtain ⟨φ,T,hφ,ht,hw⟩ := extract S fun V hc hs => (hb V hc hs).1
  obtain ⟨ψ,B,hψ,hd,hb'⟩ := extract (fun i => currentBoundary (S (φ i))) (by
    intro V hc hs
    exact lt_of_le_of_lt (iSup_le fun i => le_iSup
      (fun j => currentMassOn (currentBoundary (S j)) V) (φ i)) (hb V hc hs).2)
  have h : currentWeaklyConverges atTop (S ∘ (φ ∘ ψ)) T :=
    fun α => (hw α).comp hψ.tendsto_atTop
  have g : currentWeaklyConverges atTop (fun i => currentBoundary (S ((φ ∘ ψ) i)))
      (currentBoundary T) := fun β => h (boundaryD U m β)
  have e : B = currentBoundary T :=
    ContinuousLinearMap.ext fun β => tendsto_nhds_unique (hb' β) (g β)
  exact ⟨φ ∘ ψ,T,hφ.comp hψ,⟨ht,e ▸ hd⟩,h,g,fun V =>
    ⟨lowerSemicontinuity h V,lowerSemicontinuity g V⟩⟩

end A056.Currents
