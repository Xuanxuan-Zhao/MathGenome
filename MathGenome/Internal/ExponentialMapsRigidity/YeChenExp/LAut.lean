import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LAut
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Topology
open scoped Topology

namespace YeChenExp

abbrev Aut := Specs.YeChenExp.LAut.Aut
abbrev DiskAut := Aut Specs.YeChenExp.Base.unitDisk

namespace Aut

open Specs.YeChenExp.LAut (planeMap HolomorphicEquiv)

open private differentiableOn_planeMap_trans from MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LAut

variable {A B : Set ℂ}

abbrev toContinuousMap := @Specs.YeChenExp.LAut.toContinuousMap
abbrev autTopology := Specs.YeChenExp.LAut.autTopology
abbrev toPlaneMap := @Specs.YeChenExp.LAut.toPlaneMap

instance : CoeFun (Aut A) (fun _ => A → A) := ⟨fun e => e.val⟩

@[simp]
theorem toContinuousMap_apply (e : Aut A) (z : A) : toContinuousMap e z = e z := rfl

@[simp]
theorem planeMap_apply_of_mem (e : A ≃ₜ B) {z : ℂ} (hz : z ∈ A) :
    planeMap e z = (e ⟨z, hz⟩ : ℂ) := by
  simp [planeMap, hz]

theorem toPlaneMap_apply_of_mem (e : Aut A) {z : ℂ} (hz : z ∈ A) :
    toPlaneMap e z = (e ⟨z, hz⟩ : ℂ) :=
  planeMap_apply_of_mem e.val hz

@[simp]
theorem toPlaneMap_apply_coe (e : Aut A) (z : A) : toPlaneMap e z = (e z : ℂ) :=
  planeMap_apply_of_mem e.val z.property

@[simp]
theorem one_apply_subtype (z : A) : (1 : Aut A) z = z := rfl

@[simp]
theorem mul_apply_subtype (e f : Aut A) (z : A) : (e * f) z = e (f z) := rfl

@[simp]
theorem inv_apply_subtype (e : Aut A) (z : A) : e⁻¹ z = e.val.symm z := rfl

@[simp]
theorem one_apply {z : ℂ} (hz : z ∈ A) : toPlaneMap (1 : Aut A) z = z :=
  toPlaneMap_apply_coe 1 ⟨z, hz⟩

theorem mul_apply (e f : Aut A) {z : ℂ} (hz : z ∈ A) :
    toPlaneMap (e * f) z = toPlaneMap e (toPlaneMap f z) := by
  rw [toPlaneMap_apply_of_mem (e * f) hz, toPlaneMap_apply_of_mem f hz,
    toPlaneMap_apply_coe, mul_apply_subtype]

@[ext (iff := false)]
theorem ext {e f : Aut A} (h : ∀ z, e z = f z) : e = f :=
  Subtype.ext (Homeomorph.ext h)

theorem ext_iff (e f : Aut A) : e = f ↔ EqOn (toPlaneMap e) (toPlaneMap f) A := by
  refine ⟨fun h => h ▸ fun _ _ => rfl, fun h => ext fun z => Subtype.ext ?_⟩
  simpa only [toPlaneMap_apply_of_mem _ z.property] using h z.property

theorem mapsTo (e : Aut A) : MapsTo (toPlaneMap e) A A := by
  intro z hz
  rw [toPlaneMap_apply_of_mem e hz]
  exact (e ⟨z, hz⟩).property

/-- A biholomorphic pair restricts to a homeomorphism between its two open sets. -/
def homeomorphOfPair {f g : ℂ → ℂ} (h : D12Complex.BiholomorphicPair A B f g) :
    A ≃ₜ B where
  toFun := h.2.2.1.restrict f A B
  invFun := h.2.2.2.1.restrict g B A
  left_inv z := Subtype.ext (h.2.2.2.2.1 z.property)
  right_inv w := Subtype.ext (h.2.2.2.2.2 w.property)
  continuous_toFun :=
    ((continuousOn_iff_continuous_domRestrict (f := f)).mp
      (fun z hz => (h.1.2 z hz).continuousAt.continuousWithinAt)).subtype_mk _
  continuous_invFun :=
    ((continuousOn_iff_continuous_domRestrict (f := g)).mp
      (fun z hz => (h.2.1.2 z hz).continuousAt.continuousWithinAt)).subtype_mk _

theorem holomorphicEquiv_homeomorphOfPair {f g : ℂ → ℂ}
    (h : D12Complex.BiholomorphicPair A B f g) : HolomorphicEquiv (homeomorphOfPair h) := by
  constructor
  · have hf : DifferentiableOn ℂ f A := fun z hz => (h.1.2 z hz).differentiableWithinAt
    refine hf.congr ?_
    intro z hz
    exact planeMap_apply_of_mem (homeomorphOfPair h) hz
  · have hg : DifferentiableOn ℂ g B := fun z hz => (h.2.1.2 z hz).differentiableWithinAt
    refine hg.congr ?_
    intro z hz
    exact planeMap_apply_of_mem (homeomorphOfPair h).symm hz

/-- Restrict a pair of inverse holomorphic self-maps to the automorphism group. -/
def ofPair {f g : ℂ → ℂ} (h : D12Complex.BiholomorphicPair A A f g) : Aut A :=
  ⟨homeomorphOfPair h, holomorphicEquiv_homeomorphOfPair h⟩

@[simp]
theorem ofPair_apply {f g : ℂ → ℂ} (h : D12Complex.BiholomorphicPair A A f g) (z : A) :
    (ofPair h z : ℂ) = f z := rfl

@[simp]
theorem ofPair_inv_apply {f g : ℂ → ℂ} (h : D12Complex.BiholomorphicPair A A f g) (z : A) :
    ((ofPair h)⁻¹ z : ℂ) = g z := rfl

theorem exists_eqOn_of_biholomorphicPair {f g : ℂ → ℂ}
    (h : D12Complex.BiholomorphicPair A A f g) :
    ∃ e : Aut A, EqOn (toPlaneMap e) f A ∧ EqOn (toPlaneMap e⁻¹) g A :=
  ⟨ofPair h, fun _ hz => toPlaneMap_apply_coe _ ⟨_, hz⟩,
    fun _ hz => toPlaneMap_apply_coe _ ⟨_, hz⟩⟩

theorem biholomorphicPair (hA : IsOpen A) (e : Aut A) :
    D12Complex.BiholomorphicPair A A (toPlaneMap e) (toPlaneMap e⁻¹) := by
  have he : HolomorphicEquiv e.val := e.property
  refine ⟨⟨hA, ?_⟩, ⟨hA, ?_⟩, e.mapsTo, (e⁻¹).mapsTo, ?_, ?_⟩
  · exact fun z hz => (he.1 z hz).differentiableAt (hA.mem_nhds hz)
  · exact fun z hz => (he.2 z hz).differentiableAt (hA.mem_nhds hz)
  · intro z hz
    rw [← mul_apply e⁻¹ e hz, inv_mul_cancel, one_apply hz]
  · intro z hz
    rw [← mul_apply e e⁻¹ hz, mul_inv_cancel, one_apply hz]

theorem isEmbedding_toContinuousMap : IsEmbedding (toContinuousMap (A := A)) :=
  ⟨⟨rfl⟩, fun _ _ h => ext fun z => congrArg (fun f : C(A, A) => f z) h⟩

theorem continuous_toContinuousMap : Continuous (toContinuousMap (A := A)) :=
  isEmbedding_toContinuousMap.continuous

instance : SeparatelyContinuousMul (Aut A) where
  continuous_const_mul {e} := by
    apply isEmbedding_toContinuousMap.continuous_iff.mpr
    exact (ContinuousMap.continuous_postcomp (toContinuousMap e)).comp continuous_toContinuousMap
  continuous_mul_const {e} := by
    apply isEmbedding_toContinuousMap.continuous_iff.mpr
    exact (ContinuousMap.continuous_precomp (toContinuousMap e)).comp continuous_toContinuousMap

theorem discrete_iff_isolated_one (H : Subgroup (Aut A)) :
    DiscreteTopology H ↔ IsOpen ({1} : Set H) := by
  let := H.toSubmonoid.separatelyContinuousMul
  exact discreteTopology_iff_isOpen_singleton_one

private def conjugate (e : A ≃ₜ B) (he : HolomorphicEquiv e) (f : Aut A) : Aut B :=
  ⟨(e.symm.trans f.val).trans e,
    differentiableOn_planeMap_trans (differentiableOn_planeMap_trans he.2 f.property.1) he.1,
    differentiableOn_planeMap_trans he.2 (differentiableOn_planeMap_trans f.property.2 he.1)⟩

/-- A biholomorphic change of coordinates transports the automorphism group. -/
def congr (e : A ≃ₜ B) (he : HolomorphicEquiv e) : Aut A ≃* Aut B where
  toFun := conjugate e he
  invFun := conjugate e.symm ⟨he.2, he.1⟩
  left_inv f := ext fun z => by
    change e.symm (e (f (e.symm (e z)))) = f z
    simp
  right_inv f := ext fun z => by
    change e (e.symm (f (e (e.symm z)))) = f z
    simp
  map_mul' f g := ext fun z => by
    change e (f (g (e.symm z))) = e (f (e.symm (e (g (e.symm z)))))
    simp

@[simp]
theorem congr_apply (e : A ≃ₜ B) (he : HolomorphicEquiv e) (f : Aut A) (z : B) :
    congr e he f z = e (f (e.symm z)) := rfl

theorem continuous_congr (e : A ≃ₜ B) (he : HolomorphicEquiv e) :
    Continuous (congr e he) := by
  apply isEmbedding_toContinuousMap.continuous_iff.mpr
  exact (e.arrowCongr e).continuous.comp continuous_toContinuousMap

/-- The same coordinate change preserves the compact-open topology. -/
def congrHomeomorph (e : A ≃ₜ B) (he : HolomorphicEquiv e) : Aut A ≃ₜ Aut B where
  toEquiv := (congr e he).toEquiv
  continuous_toFun := continuous_congr e he
  continuous_invFun := continuous_congr e.symm ⟨he.2, he.1⟩

theorem tendsto_iff_locallyUniformly (hA : IsOpen A) {ι : Type*} {l : Filter ι}
    {F : ι → Aut A} {e : Aut A} :
    Tendsto F l (𝓝 e) ↔ TendstoLocallyUniformlyOn (fun i => toPlaneMap (F i)) (toPlaneMap e) l A := by
  let := hA.locallyCompactSpace
  let inclusion : C(A, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hEmb : IsEmbedding (fun f : Aut A => inclusion.comp (toContinuousMap f)) :=
    (ContinuousMap.isEmbedding_postcomp inclusion IsEmbedding.subtypeVal).comp
      isEmbedding_toContinuousMap
  rw [hEmb.tendsto_nhds_iff (f := F)]
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
    tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  change TendstoLocallyUniformly (fun i (z : A) => (F i z : ℂ)) (fun z => (e z : ℂ)) l ↔
    TendstoLocallyUniformly (fun i (z : A) => toPlaneMap (F i) z) (fun z : A => toPlaneMap e z) l
  simp only [toPlaneMap_apply_coe]

end Aut
end YeChenExp
