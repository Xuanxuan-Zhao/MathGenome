import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.ReductionQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.AssociatedBundle
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.CosetPrincipal
import Batteries.Tactic.OpenPrivate

open Function Set Topology TopologicalSpace MulOpposite
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.BundleCharts
open Specs.GeoEleven.ReductionQuotient
open Specs.GeoEleven.AssociatedBundle (Total mk base)

section Quotients

variable {G P : Type*} [Group G] [MulAction Gᵐᵒᵖ P] (H : Subgroup G)

local notation "F" => G ⧸ H
local notation "R" => OrbitQuotient P H
local notation "Q" => Total G P F
local notation "o" => (QuotientGroup.mk (1 : G) : F)

private def associateOrbit : R → Q :=
  Quotient.lift (fun p => mk (H := G) p o) (by
    intro x y hxy
    obtain ⟨h, hh⟩ := hxy
    let k : H := unop h
    have he : op (k : G) • y = x := hh
    apply Quotient.sound
    refine ⟨(k : G)⁻¹, ?_, ?_⟩
    · change op (k : G)⁻¹ • x = y
      rw [← he, op_smul_op_smul, mul_inv_cancel, op_one, one_smul]
    · change QuotientGroup.mk ((k : G)⁻¹⁻¹ * 1) = o
      simpa using (QuotientGroup.mk_mul_of_mem (s := H) 1 k.property))

private theorem associateOrbit_mk (p : P) : associateOrbit H (orbitMk H p) = mk (H := G) p o :=
  rfl

private theorem associateOrbit_bijective : Bijective (associateOrbit H : R → Q) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro p q h
    obtain ⟨g, hg, ho⟩ := Quotient.exact h
    have hg' : op g • p = q := hg
    have ho' : (QuotientGroup.mk (g⁻¹ * 1) : F) = o := ho
    have hmem : g ∈ H := by simpa using QuotientGroup.eq.mp ho'
    exact Quotient.sound ⟨op (⟨g, hmem⟩ : H)⁻¹, by
      change op g⁻¹ • q = p
      rw [← hg', op_smul_op_smul, mul_inv_cancel, op_one, one_smul]⟩
  · intro q
    refine Quotient.inductionOn q ?_
    rintro ⟨p, f⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective f
    refine ⟨orbitMk H (op g • p), ?_⟩
    change mk (H := G) (op g • p) o = mk (H := G) p (QuotientGroup.mk g : F)
    symm
    apply Quotient.sound
    refine ⟨g, rfl, ?_⟩
    change (QuotientGroup.mk (g⁻¹ * g) : F) = o
    rw [inv_mul_cancel]

private noncomputable def orbitEquiv : R ≃ Q :=
  Equiv.ofBijective (associateOrbit H) (associateOrbit_bijective H)

private theorem orbitEquiv_symm_mk (p : P) (g : G) :
    (orbitEquiv H).symm (mk (H := G) p (QuotientGroup.mk g : F)) = orbitMk H (op g • p) := by
  apply (orbitEquiv H).symm_apply_eq.mpr
  change mk (H := G) p (QuotientGroup.mk g : F) = mk (H := G) (op g • p) o
  exact Quotient.sound ⟨g, rfl, congrArg (QuotientGroup.mk (s := H)) (inv_mul_cancel g)⟩

variable [TopologicalSpace P] [TopologicalSpace G] [IsTopologicalGroup G]

private noncomputable def orbitHomeomorph
    (hact : Continuous (fun x : P × G => op x.2 • x.1)) : R ≃ₜ Q where
  toEquiv := orbitEquiv H
  continuous_toFun := continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
    |>.quotient_lift _
  continuous_invFun := by
    let m : P × F → Q := Quotient.mk _
    have hm : IsQuotientMap m := isQuotientMap_quotient_mk'
    let f : P × G → P × F := Prod.map id QuotientGroup.mk
    have hq : IsOpenQuotientMap (QuotientGroup.mk : G → F) :=
      .of_isOpenMap_isQuotientMap QuotientGroup.isOpenMap_coe (QuotientGroup.isQuotientMap_mk H)
    have hid : IsOpenQuotientMap (id : P → P) := ⟨surjective_id, continuous_id, IsOpenMap.id⟩
    have hf : IsQuotientMap f := (hid.prodMap hq).isQuotientMap
    apply (hm.comp hf).continuous_iff.mpr
    convert (continuous_quotient_mk'.comp hact : Continuous (fun x : P × G =>
      orbitMk H (op x.2 • x.1))) using 1
    funext x
    exact orbitEquiv_symm_mk H x.1 x.2

end Quotients

open private gluedAtlas gluedAtlas_isManifold gluedAtlas_chart_smooth from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.BundleGluing

private theorem transportManifold {X Y E : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y] (h : X ≃ₜ Y) :
    ∃ c : ChartedSpace E X, letI := c
      IsManifold 𝓘(ℝ, E) ∞ X ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ h.symm := by
  let e : Unit → OpenPartialHomeomorph X Y := fun _ => h.toOpenPartialHomeomorph
  have cover (x : X) : ∃ i, x ∈ (e i).source := ⟨(), Set.mem_univ x⟩
  let c : ChartedSpace E X := gluedAtlas e cover
  have htransition (i j : Unit) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      ((e j).symm.trans (e i)) ((e j).symm.trans (e i)).source := by
    simp only [e, Homeomorph.toOpenPartialHomeomorph_symm_trans_self]
    exact contMDiff_id.contMDiffOn
  let := c
  have : IsManifold 𝓘(ℝ, E) ∞ X := gluedAtlas_isManifold e cover htransition
  have hs := gluedAtlas_chart_smooth 𝓘(ℝ, E) e
    (fun i a ha => show (e i).trans a ∈ c.atlas from ⟨i, a, ha, rfl⟩) ()
  exact ⟨c, inferInstance, contMDiffOn_univ.mp hs.1, contMDiffOn_univ.mp hs.2⟩

set_option maxHeartbeats 1000000 in
theorem reductionQuotient : reductionQuotientType := by
  classical
  intro EB EP EG B P G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H hH π hp ι c cover
  obtain ⟨tF, sF, A, D, cH, cF, mH, lH, iH, mF, _, pF, _, hleft, _, _⟩ :=
    cosetPrincipalBundle (E := EG) H hH
  let F := G ⧸ H
  let R := OrbitQuotient P H
  let Q := Total G P F
  let : T2Space F := tF
  let : SecondCountableTopology F := sF
  let : ChartedSpace A H := cH
  let : ChartedSpace D F := cF
  let : IsManifold 𝓘(ℝ, D) ∞ F := mF
  let : ContMDiffSMul 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ G F := hleft
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, EG) ∞
  let h : R ≃ₜ Q := orbitHomeomorph H hp.2.2.1.continuous
  obtain ⟨tQ, sQ, cQ, mQ, hα, _, hmk, _, a, ha, hcoord, _, _, _⟩ :=
    AssociatedBundle.associatedBundle (EF := D) (F := F) π hp c cover
  let : T2Space Q := tQ
  let : SecondCountableTopology Q := sQ
  let : ChartedSpace (EB × D) Q := cQ
  let : IsManifold 𝓘(ℝ, EB × D) ∞ Q := mQ
  obtain ⟨cR, mR, hh, hh'⟩ := transportManifold (E := EB × D) h
  let : ChartedSpace (EB × D) R := cR
  let : IsManifold 𝓘(ℝ, EB × D) ∞ R := mR
  let β : R → B := orbitBase H π hp.2.2.2.1
  let α : Q → B := base π hp.2.2.2.1
  have hover (r : R) : α (h r) = β r :=
    Quotient.inductionOn r (fun _ => rfl)
  let e : Q ≃ₘ⟮𝓘(ℝ, EB × D), 𝓘(ℝ, EB × D)⟯ R :=
    { h.symm.toEquiv with contMDiff_toFun := hh', contMDiff_invFun := hh }
  have hproj : ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EB × D) ∞ (orbitMk H : P → R) := by
    have hs := hh'.comp (hmk.comp (contMDiff_id.prodMk
      (contMDiff_const : ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, D) ∞
        (fun _ : P => (QuotientGroup.mk (1 : G) : F)))))
    refine hs.congr fun p => ?_
    change orbitMk H p = (orbitEquiv H).symm (mk (H := G) p (QuotientGroup.mk (1 : G) : F))
    rw [orbitEquiv_symm_mk, op_one, one_smul]
  have hβ : ContMDiff 𝓘(ℝ, EB × D) 𝓘(ℝ, EB) ∞ β := by
    exact (hα.comp hh).congr fun r => (hover r).symm
  let d (i : ι) : BundleChart (EB := EB) (EP := EB × D) (EF := D) β F :=
    { baseSet := (a i).baseSet
      chart := h.transOpenPartialHomeomorph (a i).chart
      source_eq := by
        change h ⁻¹' (a i).chart.source = _
        rw [(a i).source_eq]
        ext r
        simp only [mem_preimage]
        change α (h r) ∈ (a i).baseSet ↔ β r ∈ (a i).baseSet
        rw [hover]
      target_eq := (a i).target_eq
      over_base := fun r hr => ((a i).over_base (h r) hr).trans (hover r)
      smooth_toFun := (a i).smooth_toFun.comp hh.contMDiffOn (fun _ hx => hx)
      smooth_invFun := hh'.comp_contMDiffOn (a i).smooth_invFun }
  refine ⟨h.isEmbedding.t2Space, h.isEmbedding.secondCountableTopology, tF, sF,
    A, D, cH, cF, mH, lH, iH, mF, pF, hleft, cQ, cR, mQ, mR, hβ, ?_,
    hproj, e, orbitEquiv_symm_mk H, associateOrbit_mk H, ?_, d, ha, ?_⟩
  · intro b
    obtain ⟨p, rfl⟩ := hp.2.1 b
    exact ⟨orbitMk H p, rfl⟩
  · intro q
    change β (h.symm q) = α q
    rw [← hover (h.symm q), h.apply_symm_apply]
  · intro i p hp'
    change (a i).chart (mk (H := G) p (QuotientGroup.mk (1 : G) : F)) = _
    rw [hcoord i p _ hp']
    change (π p, (QuotientGroup.mk (((c i).chart p).2 * 1) : F)) = _
    simp

end GeoEleven
