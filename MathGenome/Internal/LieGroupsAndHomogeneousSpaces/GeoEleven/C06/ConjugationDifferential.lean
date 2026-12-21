import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Isotropy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.TranslationCalculus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.ConjugationDifferential

open Function Set
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.ConjugationDifferential

def conjugationMap : conjugationMapType := conjugationMapValue

section

variable {E G B K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {T : Subgroup G} (hT : IsMaximalTorus T)
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [T2Space (G ⧸ T)] [SecondCountableTopology (G ⧸ T)]
  [ChartedSpace B (G ⧸ T)] [IsManifold 𝓘(ℝ, B) ∞ (G ⧸ T)]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [ChartedSpace K T] [LieGroup 𝓘(ℝ, K) ∞ T]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, K)
local notation "Q" => 𝓘(ℝ, B)
local notation "IJ" => ModelWithCorners.prod I J
local notation "QJ" => ModelWithCorners.prod Q J
local notation "π" => (QuotientGroup.mk : G → G ⧸ T)
local notation "i" => (Subtype.val : T → G)
local notation "q" => conjugationMap T hT

omit [T2Space G] [SecondCountableTopology G] [T2Space (G ⧸ T)]
    [SecondCountableTopology (G ⧸ T)] in
@[simp] theorem conjugationMap_mk (g : G) (t : T) : q (π g, t) = g * (t : G) * g⁻¹ := rfl

omit [T2Space G] [SecondCountableTopology G] [T2Space (G ⧸ T)]
    [SecondCountableTopology (G ⧸ T)] in
private theorem conjugationMap_equivariant (g : G) (z : (G ⧸ T) × T) :
    q (g • z.1, z.2) = conjugation g (q z) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective z.1
  obtain ⟨b, t⟩ := z
  change π a = b at ha
  subst b
  change q (π (g * a), t) = conjugation g (q (π a, t))
  simp [conjugation, mul_assoc]

omit [LieGroup J ∞ T] in
private theorem conjugationMap_smooth
    (hi : ContMDiff J I ∞ i) (hp : SmoothSubmersion I Q π) :
    ContMDiff QJ I ∞ q := by
  intro z
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective z.1
  obtain ⟨V, s, hV, haV, hs, _, hsec⟩ := cosetLocalSection T hp a
  let U : Set ((G ⧸ T) × T) := Prod.fst ⁻¹' V
  have hzU : z ∈ U := by
    change z.1 ∈ V
    rwa [← ha]
  have hs' : ContMDiffOn QJ I ∞ (s ∘ Prod.fst) U :=
    hs.comp contMDiffOn_fst (fun _ hx => hx)
  have hi' : ContMDiffOn QJ I ∞ (i ∘ Prod.snd) U :=
    hi.comp_contMDiffOn contMDiffOn_snd
  refine (((hs'.mul hi').mul hs'.inv).congr ?_).contMDiffAt
    ((hV.preimage continuous_fst).mem_nhds hzU)
  intro x hx
  change q (x.1, x.2) = s x.1 * (x.2 : G) * (s x.1)⁻¹
  rw [← conjugationMap_mk hT (s x.1) x.2, hsec x.1 hx]

omit [T2Space (G ⧸ T)] [SecondCountableTopology (G ⧸ T)] [LieGroup J ∞ T] in
private theorem normalized_conjugation_deriv
    (hi : ContMDiff J I ∞ i) (t : T) (X : E) (Y : K) :
    mfderiv IJ I
      (fun p : G × T => (t : G)⁻¹ * (p.1 * (↑(t * p.2) : G) * p.1⁻¹))
      (1, 1) (X, Y) =
      Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (t : G)⁻¹ X - X +
        (show E from mfderiv J I i (1 : T) Y) := by
  let c : G → G := Specs.GeoEleven.LieGroups.conjugationValue (t : G)⁻¹
  let a : G × T → G := c ∘ Prod.fst
  let b : G × T → G := i ∘ Prod.snd
  let d : G × T → G := (fun g : G => g⁻¹) ∘ Prod.fst
  let z : G × T := (1, 1)
  have hc : ContMDiff I I ∞ c := by
    change ContMDiff I I ∞ (fun g : G => (t : G)⁻¹ * g * ((t : G)⁻¹)⁻¹)
    exact (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hinv := contMDiff_inv (G := G) I ∞
  have ha : ContMDiff IJ I ∞ a := hc.comp contMDiff_fst
  have hb : ContMDiff IJ I ∞ b := hi.comp contMDiff_snd
  have hd : ContMDiff IJ I ∞ d := hinv.comp contMDiff_fst
  have ha1 : a z = 1 := by simp [a, c, z, Specs.GeoEleven.LieGroups.conjugationValue]
  have hb1 : b z = 1 := rfl
  have hd1 : d z = 1 := by simp [d, z]
  have mul_deriv (f g : G × T → G) (hf : ContMDiff IJ I ∞ f)
      (hg : ContMDiff IJ I ∞ g) (hf1 : f z = 1) (hg1 : g z = 1) :
      (show E from mfderiv IJ I (fun p => f p * g p) z (X, Y)) =
        (show E from mfderiv IJ I f z (X, Y)) +
          (show E from mfderiv IJ I g z (X, Y)) := by
    have hf' := hf.mdifferentiableAt (x := z) (by simp)
    have hg' := hg.mdifferentiableAt (x := z) (by simp)
    have hmul := (contMDiff_mul I ∞).mdifferentiableAt (x := ((1 : G), (1 : G))) (by simp)
    have he := mfderiv_comp_apply_of_eq z hmul (hf'.prodMk hg')
      (show (f z, g z) = ((1 : G), (1 : G)) by rw [hf1, hg1]) (X, Y)
    rw [mfderiv_prodMk hf' hg'] at he
    exact he.trans (mfderiv_mul_one_apply (E := E) (G := G) _ _)
  have hfa : mfderiv IJ I a z (X, Y) =
      Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (t : G)⁻¹ X := by
    exact (mfderiv_comp_apply z (hc.mdifferentiableAt (by simp))
      mdifferentiableAt_fst (X, Y)).trans (by rw [mfderiv_fst]; rfl)
  have hfb : mfderiv IJ I b z (X, Y) = mfderiv J I i (1 : T) Y := by
    exact (mfderiv_comp_apply z (hi.mdifferentiableAt (by simp))
      mdifferentiableAt_snd (X, Y)).trans (by rw [mfderiv_snd]; rfl)
  have hfd : mfderiv IJ I d z (X, Y) = -X := by
    refine (mfderiv_comp_apply z (hinv.mdifferentiableAt (by simp))
      mdifferentiableAt_fst (X, Y)).trans ?_
    rw [mfderiv_fst]
    change mfderiv I I (fun g : G => g⁻¹) (1 : G) X = -X
    rw [mfderiv_inv_one]
    rfl
  have heq : (fun p : G × T => (t : G)⁻¹ * (p.1 * (↑(t * p.2) : G) * p.1⁻¹)) =
      (fun p => (a p * b p) * d p) := by
    funext p
    simp [a, b, c, d, Specs.GeoEleven.LieGroups.conjugationValue, mul_assoc]
  refine (congrArg (fun f : G × T → G =>
    (show E from mfderiv IJ I f z (X, Y))) heq).trans ?_
  have h := mul_deriv (fun p => a p * b p) d (ha.mul hb) hd (by simp [ha1, hb1]) hd1
  refine h.trans ?_
  have h' := mul_deriv a b ha hb ha1 hb1
  change (show E from mfderiv IJ I (fun p => a p * b p) z (X, Y)) =
    (show E from mfderiv IJ I a z (X, Y)) +
    (show E from mfderiv IJ I b z (X, Y)) at h'
  rw [h', hfa, hfb, hfd]
  abel_nf

omit [FiniteDimensional ℝ B] [IsManifold Q ∞ (G ⧸ T)] in
private theorem conjugationMap_deriv_base
    (hi : ContMDiff J I ∞ i) (hp : SmoothSubmersion I Q π)
    (hq : ContMDiff QJ I ∞ q) (t : T) (X : E) (Y : K) :
    mfderiv I I (Specs.GeoEleven.LieGroups.leftTranslationValue (t : G)⁻¹) (t : G)
      (mfderiv QJ I q (π 1, t)
        (mfderiv I Q π (1 : G) X,
          mfderiv J J (Specs.GeoEleven.LieGroups.leftTranslationValue t) (1 : T) Y)) =
      Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) (t : G)⁻¹ X - X +
        (show E from mfderiv J I i (1 : T) Y) := by
  let l : T → T := Specs.GeoEleven.LieGroups.leftTranslationValue t
  let L : G → G := Specs.GeoEleven.LieGroups.leftTranslationValue (t : G)⁻¹
  let f : G × T → (G ⧸ T) × T := fun p => (π p.1, l p.2)
  let z : G × T := (1, 1)
  have hl : ContMDiff J J ∞ l := contMDiff_mul_left
  have hL : ContMDiff I I ∞ L := contMDiff_mul_left
  have hπ : ContMDiff IJ Q ∞ (π ∘ Prod.fst) :=
    hp.1.comp (contMDiff_fst : ContMDiff IJ I ∞ (@Prod.fst G T))
  have hlt : ContMDiff IJ J ∞ (l ∘ Prod.snd) :=
    hl.comp (contMDiff_snd : ContMDiff IJ J ∞ (@Prod.snd G T))
  have hf : ContMDiff IJ QJ ∞ f := hπ.prodMk hlt
  have hfz : f z = (π 1, t) := by
    simp [f, l, z, Specs.GeoEleven.LieGroups.leftTranslationValue]
  have hqz : (q ∘ f) z = (t : G) := by simp [hfz]
  have hfst : mfderiv IJ Q (π ∘ Prod.fst) z (X, Y) =
      mfderiv I Q π (1 : G) X := by
    exact (mfderiv_comp_apply z (hp.1.mdifferentiableAt (by simp))
      mdifferentiableAt_fst (X, Y)).trans (by rw [mfderiv_fst]; rfl)
  have hsnd : mfderiv IJ J (l ∘ Prod.snd) z (X, Y) =
      mfderiv J J l (1 : T) Y := by
    exact (mfderiv_comp_apply z (hl.mdifferentiableAt (by simp))
      mdifferentiableAt_snd (X, Y)).trans (by rw [mfderiv_snd]; rfl)
  have hpair := mfderiv_prodMk (hπ.mdifferentiableAt (x := z) (by simp))
    (hlt.mdifferentiableAt (x := z) (by simp))
  have h1 := mfderiv_comp_apply_of_eq z (hL.mdifferentiableAt (by simp))
    ((hq.comp hf).mdifferentiableAt (by simp)) hqz (X, Y)
  have h2 := mfderiv_comp_apply_of_eq z (hq.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) hfz (X, Y)
  change mfderiv IJ QJ f z = _ at hpair
  rw [hpair] at h2
  change _ = mfderiv QJ I q (π 1, t)
    (mfderiv IJ Q (π ∘ Prod.fst) z (X, Y),
    mfderiv IJ J (l ∘ Prod.snd) z (X, Y)) at h2
  rw [hfst, hsnd] at h2
  rw [h2] at h1
  have heq : L ∘ (q ∘ f) =
      fun p : G × T => (t : G)⁻¹ * (p.1 * (↑(t * p.2) : G) * p.1⁻¹) := by
    funext p
    exact congrArg L (conjugationMap_mk hT p.1 (l p.2))
  exact h1.symm.trans ((congrArg (fun k : G × T → G =>
    (show E from mfderiv IJ I k z (X, Y))) heq).trans
      (normalized_conjugation_deriv (K := K) hi t X Y))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] [IsManifold Q ∞ (G ⧸ T)]
    [LieGroup J ∞ T] in
private theorem conjugationMap_deriv_transport
    (hs : Specs.GeoEleven.SmoothActions.SmoothLeftActionValue (E := E) (G := G)
      (M := G ⧸ T) Q)
    (hq : ContMDiff QJ I ∞ q)
    (g : G) (t : T) (U : B) (V : K) :
    mfderiv QJ I q (π g, t)
      (mfderiv Q Q (fun x : G ⧸ T => g • x) (π 1) U, V) =
    mfderiv I I (conjugation g) (t : G) (mfderiv QJ I q (π 1, t) (U, V)) := by
  let a : G ⧸ T → G ⧸ T := fun x => g • x
  let f : (G ⧸ T) × T → (G ⧸ T) × T := fun p => (a p.1, p.2)
  let z : (G ⧸ T) × T := (π 1, t)
  have ha : ContMDiff Q Q ∞ a := hs.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)
  have hfst : ContMDiff QJ Q ∞ (a ∘ Prod.fst) :=
    ha.comp (contMDiff_fst : ContMDiff QJ Q ∞ (@Prod.fst (G ⧸ T) T))
  have hf : ContMDiff QJ QJ ∞ f := hfst.prodMk contMDiff_snd
  have hc : ContMDiff I I ∞ (conjugation g) := by
    change ContMDiff I I ∞ (fun x : G => g * x * g⁻¹)
    exact (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hfz : f z = (π g, t) := by
    change (π (g * 1), t) = (π g, t)
    rw [mul_one]
  have hqz : q z = (t : G) := by simp [z]
  have hpair : mfderiv QJ QJ f z (U, V) =
      (mfderiv Q Q a (π 1) U, V) := by
    change mfderiv QJ QJ (fun p => ((a ∘ Prod.fst) p, p.2)) z (U, V) = _
    rw [mfderiv_prodMk (hfst.mdifferentiableAt (by simp)) mdifferentiableAt_snd]
    have he := mfderiv_comp_apply z (ha.mdifferentiableAt (by simp))
      (mdifferentiableAt_fst : MDifferentiableAt QJ Q
        (@Prod.fst (G ⧸ T) T) z) (U, V)
    rw [mfderiv_fst] at he
    rw [mfderiv_snd]
    exact congrArg (fun x => (x, V)) he
  have h1 := mfderiv_comp_apply_of_eq z (hq.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) hfz (U, V)
  have h2 := mfderiv_comp_apply_of_eq z (hc.mdifferentiableAt (by simp))
    (hq.mdifferentiableAt (by simp)) hqz (U, V)
  have heq : q ∘ f = conjugation g ∘ q := funext (conjugationMap_equivariant hT g)
  rw [hpair] at h1
  exact h1.symm.trans ((congrArg (fun k : (G ⧸ T) × T → G =>
    (show E from mfderiv QJ I k z (U, V))) heq).trans h2)

end

theorem conjugationDifferential : conjugationDifferentialType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ _ T hT
  have hclosed : IsClosed (T : Set G) := IsTorus.isClosed (show IsTorus T from hT.1)
  obtain ⟨ht2, hsc, A, B, hA, hAB, cQ, mQ, _, hp, hs, _, _, e, _, he, _, _⟩ :=
    exists_cosetIsotropy (E := E) T hclosed
  let := ht2
  let := hsc
  let := cQ
  let := mQ
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨S, hS, cT, mT, gT, hi, ⟨eT, heT⟩, _, _⟩ :=
    closedSubgroup.{_, _, 0, 0, 0} (E := E) T hclosed
  let K : Submodule ℝ E := S.toSubmodule
  let : ChartedSpace K T := cT
  let : IsManifold 𝓘(ℝ, K) ∞ T := mT
  let : LieGroup 𝓘(ℝ, K) ∞ T := gT
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := K) (G := T)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := K) (G := T)
  have hKA : K = A := SetLike.coe_injective (hS.trans hA.symm)
  let incl := mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) (Subtype.val : T → G) (1 : T)
  have hIncl (v : K) : ((eT v).val : E) = incl v := by
    have h := (heT v).trans (groupHomDifferential_apply (E := K) (F := E) T.subtype v)
    exact h
  have hr : LinearMap.range incl.toLinearMap = A := by
    rw [← hKA]
    ext v
    change (∃ y : K, incl y = v) ↔ v ∈ K
    constructor
    · rintro ⟨y, rfl⟩
      rw [← hIncl]
      exact (eT y).property
    · intro hv
      obtain ⟨y, hy⟩ := eT.surjective ⟨v, hv⟩
      exact ⟨y, (hIncl y).symm.trans (congrArg Subtype.val hy)⟩
  have hq := conjugationMap_smooth (B := B) (K := K) hT hi.1.1 hp
  refine ⟨ht2, hsc, A, B, K, hAB, cT, cQ, mT, gT, mQ, hi, hr, hp, hs, hq,
    conjugationMap_mk hT, e, he, ?_, ?_, conjugationMap_equivariant hT,
    conjugationMap_deriv_transport (B := B) (K := K) hT hs hq⟩
  · intro t X Y
    rw [he]
    exact conjugationMap_deriv_base (B := B) (K := K) hT hi.1.1 hp hq t X Y
  · intro t X X' hXX'
    have h := congrArg e hXX'
    simp only [he] at h
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ T) (1 : G) X =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ T) (1 : G) X' at h
    have h1 := conjugationMap_deriv_base (B := B) (K := K) hT hi.1.1 hp hq t X 0
    have h2 := conjugationMap_deriv_base (B := B) (K := K) hT hi.1.1 hp hq t X' 0
    rw [h] at h1
    exact add_right_cancel (h1.symm.trans h2)

end GeoEleven
