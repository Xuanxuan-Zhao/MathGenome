import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.NormalDeformation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.VariationDerivative
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_VARIATION
import Mathlib.Geometry.Manifold.PartitionOfUnity

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterTransport
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.SmoothSupportSides
open MeasureTheory Filter Topology Set
open scoped ContDiff Manifold
namespace A056
variable {n m : ℕ} {U s W K : Set (E n)} {V : Varifold U m}

private theorem perimeterFromPolar {μ : Measure U} {ν : U → E n}
    (ho : IsOpen U) (hp : IsOutwardPolar s μ ν) {q : Set (E n)}
    (he : EqOn (characteristic s) (characteristic q) U) :
    IsBVLoc U (characteristic q) ∧
    ∀ B, IsOpen B → B ⊆ U → perimeter q B = μ (Subtype.val ⁻¹' B) := by
  obtain ⟨_, _, D, hD, rfl, _⟩ := hp
  have hq : RepresentsGradient U (characteristic q) D := by
    refine ⟨fun K hc hK => (hD.1 K hc hK).congr_fun (he.mono hK) hc.measurableSet, ?_⟩
    intro X hX L hL
    rw [hD.2 X hX L hL]
    unfold distributionalGradient
    congr 1
    apply setIntegral_congr_fun ho.measurableSet
    intro x hx
    exact congrArg (· * divergence X x) (he hx)
  have hv := bvVariation_theorem ho hq.1
  exact ⟨hv.1.mpr ⟨D, hq⟩, (hv.2.1 D hq).2.2⟩

theorem normalDeformation_conditional (sides : smoothSupportSidesSpec)
    (transport : PerimeterTransportSpec.transport) : normalDeformationSpec := by
  classical
  intro n m U s W K V ν hs hV hp hW hWU hK hKW hreg F hzero hF
  have ho := V.property.1
  obtain ⟨L,hL,hKL,hLW⟩ := exists_compact_between hK hW hKW
  let S := Subtype.val '' V.M ∩ W
  let Y := fun x => F x • reducedNormal V.weight ν x
  let T : E n → Set (E n) := fun x => {v | (x ∈ S → v = Y x) ∧ (x ∉ L → v = 0)}
  have hconv (x) : Convex ℝ (T x) := by
    intro a ha b hb r u _ _ h
    constructor
    · intro hx
      rw [ha.1 hx, hb.1 hx, ← add_smul, h, one_smul]
    · intro hx
      rw [ha.2 hx, hb.2 hx, smul_zero, smul_zero, add_zero]
  obtain ⟨C,hC,hCM⟩ := isClosed_induced_iff (f := (Subtype.val : U → E n)) |>.mp
    (show IsClosed V.M from Measure.isClosed_support)
  have hloc (x : E n) : ∃ D ∈ 𝓝 x, ∃ g : E n → E n, ContDiffOn ℝ ∞ g D ∧
      ∀ y ∈ D, g y ∈ T y := by
    by_cases hx : x ∈ K ∩ C
    · let z : U := ⟨x, hWU (hKW hx.1)⟩
      have hz : z ∈ V.M := by rw [← hCM]; exact hx.2
      obtain ⟨f,O,hO,hf,he⟩ := hF x ⟨⟨z,hz,rfl⟩,hKW hx.1⟩
      obtain ⟨B,g,N,hB,hxB,_,_,_,_,_,hN,hg,_⟩ :=
        sides ho hs hp z (hreg z hz (hKW hx.1))
      let D := {y | y ∈ Subtype.val '' V.M → f y = F y}
      refine ⟨(O ∩ B) ∩ (D ∩ L), inter_mem (inter_mem hO (hB.mem_nhds hxB))
        (inter_mem he (mem_interior_iff_mem_nhds.mp (hKL hx.1))), fun y => f y • N y,
        (hf.mono (fun _ h => h.1.1)).smul (hN.mono (fun _ h => h.1.2)), ?_⟩
      intro y hy
      refine ⟨fun h => ?_, fun h => (h hy.2.2).elim⟩
      have hn := ((hg y hy.1.2).2.2.2 ((hg y hy.1.2).2.2.1.mp h.1)).2
      exact congrArg₂ (fun (a : ℝ) (b : E n) => a • b) (hy.2.1 h.1) hn.symm
    · refine ⟨(K ∩ C)ᶜ, (hK.isClosed.inter hC).isOpen_compl.mem_nhds hx,
        fun _ => 0, contDiffOn_const, ?_⟩
      intro y hy
      refine ⟨fun h => ?_, fun _ => rfl⟩
      have hyC : y ∈ C := by
        obtain ⟨z,hz,rfl⟩ := h.1
        rw [← hCM] at hz
        exact hz
      simp [Y, hzero y h (fun hk => hy ⟨hk,hyC⟩)]
  obtain ⟨X,hX⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (𝓘(ℝ, E n)) (n := ⊤) hconv (by
      intro x
      obtain ⟨D,hD,g,hg,hm⟩ := hloc x
      exact ⟨D,hD,g,contMDiffOn_iff_contDiffOn.mpr hg,hm⟩)
  have hd : ContDiff ℝ ∞ X := contMDiff_iff_contDiff.mp X.contMDiff
  have hsub : tsupport (⇑X) ⊆ L :=
    closure_minimal (fun x hx => by
      by_contra hn
      exact hx ((hX x).2 hn)) hL.isClosed
  have hc : HasCompactSupport (⇑X) := hL.of_isClosed_subset (isClosed_tsupport _) hsub
  let Z : VariationTest U := ⟨X,hd.of_le (by simp),hc,hsub.trans (hLW.trans hWU)⟩
  obtain ⟨Φ,hΦ⟩ := VariationDerivative.perturbation ho Z hd
  refine ⟨Z,Φ,hd,hsub.trans hLW,fun x hx => (hX x).1 hx, ?_⟩
  filter_upwards [hΦ] with t ht
  obtain ⟨hf,hd₁,hd₂,_,hid⟩ := ht
  refine ⟨hf,hd₁,hd₂,hid,?_,?_⟩
  · intro x hx
    rw [hf]
    exact congrArg (fun v : E n => x + t • v) ((hX x).1 hx)
  let A := (Φ t).val.1 '' (s ∩ U)
  let q := A ∪ (s \ U)
  obtain ⟨ha,R,w,_,hR,hw,_⟩ := transport (Φ t) hd₁.contDiffOn hd₂.contDiffOn hs hV hp
  have he : EqOn (characteristic A) (characteristic q) U := by
    intro x hx
    simp [characteristic,q,Set.indicator,hx]
  obtain ⟨hbv,hper⟩ := perimeterFromPolar ho hw he
  refine ⟨ha.2.1.union (hs.diff ho.measurableSet.nullMeasurableSet),hbv,?_,?_⟩
  · refine ⟨tsupport Z.val,hc,hsub.trans hLW,Eventually.of_forall fun x hx => ?_⟩
    have hfix : (Φ t).val.1 x = x := hid hx
    constructor
    · intro hxs
      by_cases hxu : x ∈ U
      · exact Or.inl ⟨x,⟨hxs,hxu⟩,hfix⟩
      · exact Or.inr ⟨hxs,hxu⟩
    · rintro (⟨y,⟨hys,hyu⟩,hyx⟩ | h)
      · have hxu : x ∈ U := hyx ▸ (Φ t).property.2.2.1 hyu
        have hy : y = x := (Φ t).property.2.2.2.2.1.1.injOn hyu hxu (hyx.trans hfix.symm)
        exact hy ▸ hys
      · exact h.1
  · intro B hB hBU
    refine ⟨(perimeterFromPolar (q := s) ho hp (fun _ _ => rfl)).2 B hB hBU, ?_⟩
    rw [← hR]
    exact hper B hB hBU

end A056

theorem _root_.«A056».«normalDeformation» : _root_.«A056».«normalDeformationSpec» :=
  @_root_.«A056».«normalDeformation_conditional» (@_root_.«A056».«smoothSupportSides») (@_root_.«A056».«PerimeterTransport».«transport»)
