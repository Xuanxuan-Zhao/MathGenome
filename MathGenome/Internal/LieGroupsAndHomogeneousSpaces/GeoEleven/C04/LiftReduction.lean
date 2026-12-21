import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.LiftReduction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.ReductionQuotient
import Batteries.Tactic.OpenPrivate

open Function Set Topology TopologicalSpace MulOpposite
open scoped ContDiff Manifold

namespace GeoEleven
open Specs.GeoEleven.BundleCharts Specs.GeoEleven.ReductionQuotient
open Specs.GeoEleven.LiftReduction
open Specs.GeoEleven.AssociatedBundle (Total mk base unitSection)
open private base_unit smooth_unit from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.AssociatedBundle
open private gluedAtlas gluedAtlas_isManifold gluedAtlas_chart_smooth from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C04.BundleGluing

namespace LiftReduction

variable {EB EP EG EH EF B P G H F : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  [TopologicalSpace B] [ChartedSpace EB B]
  [TopologicalSpace P] [ChartedSpace EP P]
  [TopologicalSpace G] [ChartedSpace EG G]
  [TopologicalSpace H] [ChartedSpace EH H]
  [TopologicalSpace F] [ChartedSpace EF F]
  [Group G] [Group H] [MulAction Gᵐᵒᵖ P]

local notation "IB" => 𝓘(ℝ, EB)
local notation "IP" => 𝓘(ℝ, EP)
local notation "IG" => 𝓘(ℝ, EG)
local notation "IH" => 𝓘(ℝ, EH)
local notation "IF" => 𝓘(ℝ, EF)
local notation "J" => ModelWithCorners.prod (𝓘(ℝ, EB)) (𝓘(ℝ, EH))
local notation "IQ" => 𝓘(ℝ, EB × EH)

section Coordinates

variable {π : P → B}

/-- A coset chart at the identity gives a smooth retraction onto the embedded subgroup
on an open neighborhood of the subgroup. -/
private theorem subgroupRetraction (K : Subgroup G) [ChartedSpace EH K]
    [LieGroup 𝓘(ℝ, EH) ∞ K] [ChartedSpace EF (G ⧸ K)]
    (h : letI := Specs.GeoEleven.CosetPrincipal.rightMulAction K
     SmoothPrincipalBundleValue (EB := EF) (EP := EG) (EH := EH)
          K (QuotientGroup.mk : G → G ⧸ K)) :
    ∃ V : Opens G, ∃ r : G → K, ContMDiffOn IG IH ∞ r V ∧
      ∀ k : K, (k : G) ∈ V ∧ r k = k := by
  letI := Specs.GeoEleven.CosetPrincipal.rightMulAction K
  obtain ⟨c, hc⟩ := h.2.2.2.2 (QuotientGroup.mk (1 : G))
  have h1 : (1 : G) ∈ c.chart.source := c.source_eq ▸ hc
  refine ⟨⟨c.chart.source, c.chart.open_source⟩,
    fun g => (c.chart 1).2⁻¹ * (c.chart g).2, ?_, ?_⟩
  · exact contMDiff_const.contMDiffOn.mul (fun g hg => (c.smooth_toFun g hg).snd)
  · intro k
    have he := congrArg Prod.snd (c.equivariant 1 h1 k)
    change (c.chart (1 * (k : G))).2 = (c.chart 1).2 * k at he
    rw [one_mul] at he
    constructor
    · change (k : G) ∈ c.chart.source
      rw [c.source_eq]
      change QuotientGroup.mk (k : G) ∈ c.baseSet
      rwa [show (QuotientGroup.mk (k : G) : G ⧸ K) = QuotientGroup.mk 1 from
        QuotientGroup.eq.mpr (by simp)]
    · simp [he]

private theorem chartSymmBase (c : PrincipalBundleChart (EB := EB) (EP := EP) (EH := EG) G π)
    {b : B} (hb : b ∈ c.baseSet) (g : G) :
    π (c.chart.symm (b, g)) = b :=
  let ht : (b, g) ∈ c.chart.target := c.target_eq ▸ ⟨hb, mem_univ _⟩
  ((c.over_base _ (c.chart.map_target ht)).symm.trans
    (congrArg Prod.fst (c.chart.right_inv ht)))

/-- Local coordinates for the inverse image, with forward coordinates defined smoothly
on an ambient neighborhood and the inverse parametrization valued in the ambient space. -/
private structure ReductionPatch (S : Set P) (π : P → B) where
  U : Opens B
  V : Opens P
  out : P → B × H
  into : B × H → P
  outSmooth : ContMDiffOn IP J ∞ out V
  intoSmooth : ContMDiffOn J IP ∞ into ((U : Set B) ×ˢ univ)
  outBase : ∀ p, (out p).1 = π p
  intoBase : ∀ x : B × H, x.1 ∈ U → π (into x) = x.1
  intoMem : ∀ x : B × H, x.1 ∈ U → into x ∈ S
  subsetV : ∀ p ∈ S, π p ∈ U → p ∈ V
  leftInv : ∀ p ∈ S, π p ∈ U → into (out p) = p
  rightInv : ∀ x : B × H, x.1 ∈ U → out (into x) = x

private noncomputable def ReductionPatch.chart {S : Set P}
    (D : ReductionPatch (EB := EB) (EP := EP) (EH := EH) (H := H) S π)
    (hπ : Continuous π) (q₀ : S) : OpenPartialHomeomorph S (B × H) := by
  classical
  let U := fun q : S => π q.val ∈ D.U
  let e := fun x : B × H => if hx : x.1 ∈ D.U then
      (⟨D.into x, D.intoMem x hx⟩ : S) else q₀
  have he x (hx : x.1 ∈ D.U) : (e x).val = D.into x := by simp [e, hx]
  exact
    { toFun := D.out ∘ Subtype.val
      invFun := e
      source := {q | U q}
      target := (D.U : Set B) ×ˢ univ
      map_source' := fun q hq => ⟨D.outBase q.val ▸ hq, mem_univ _⟩
      map_target' := fun x hx => show π (e x).val ∈ D.U by rw [he x hx.1, D.intoBase x hx.1]; exact hx.1
      left_inv' := fun q hq => Subtype.ext (by
        change (e (D.out q.val)).val = q.val
        rw [he _ (D.outBase q.val ▸ hq), D.leftInv _ q.property hq])
      right_inv' := fun x hx => show D.out (e x).val = x by rw [he x hx.1, D.rightInv x hx.1]
      open_source := D.U.isOpen.preimage (hπ.comp continuous_subtype_val)
      open_target := D.U.isOpen.prod isOpen_univ
      continuousOn_toFun := D.outSmooth.continuousOn.comp continuous_subtype_val.continuousOn
        (fun q hq => D.subsetV q.val q.property hq)
      continuousOn_invFun := by
        apply IsEmbedding.subtypeVal.continuousOn_iff.mpr
        exact D.intoSmooth.continuousOn.congr fun x hx => he x hx.1 }

private theorem ReductionPatch.chart_symm_val {S : Set P}
    (D : ReductionPatch (EB := EB) (EP := EP) (EH := EH) (H := H) S π)
    (hπ : Continuous π) (q₀ : S) {x : B × H} (hx : x.1 ∈ D.U) :
    ((D.chart hπ q₀).symm x).val = D.into x := by
  classical
  change (if h : x.1 ∈ D.U then (⟨D.into x, D.intoMem x h⟩ : S) else q₀).val = D.into x
  exact congrArg Subtype.val (dite_eq_left hx)

end Coordinates

section LocalReduction

variable {π : P → B} [LieGroup 𝓘(ℝ, EG) ∞ G]
variable (K : Subgroup G) [ChartedSpace EH K] [ChartedSpace EF (G ⧸ K)]
  [ChartedSpace (EB × EF) (OrbitQuotient P K)]

local notation "F₀" => G ⧸ K
local notation "R" => OrbitQuotient P K

private theorem localPatch
    (hp : SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EG) G π)
    (hi : ContMDiff IH IG ∞ (K.subtype : K → G))
    (hF : letI := Specs.GeoEleven.CosetPrincipal.rightMulAction K
      SmoothPrincipalBundleValue (EB := EF) (EP := EG) (EH := EH)
        K (QuotientGroup.mk : G → F₀))
    (c : PrincipalBundleChart (EB := EB) (EP := EP) (EH := EG) G π)
    (d : BundleChart (EB := EB) (EP := EB × EF) (EF := EF)
      (orbitBase K π hp.2.2.2.1) F₀)
    (hd : d.baseSet = c.baseSet)
    (hcoord : ∀ p : P, π p ∈ c.baseSet →
      d.chart (orbitMk K p) = (π p, QuotientGroup.mk (c.chart p).2))
    (s : B → R)
    (hs : SmoothBundleSectionValue (EB := EB) (EP := EB × EF)
      (orbitBase K π hp.2.2.2.1) s)
    (b₀ : B) (hb₀ : b₀ ∈ c.baseSet)
    (W : Opens G) (r : G → K) (hr : ContMDiffOn IG IH ∞ r W)
    (hrK : ∀ k : K, (k : G) ∈ W ∧ r k = k) :
    ∃ D : ReductionPatch (EB := EB) (EP := EP) (EH := EH) (H := K) (reductionSet K π s) π,
      b₀ ∈ D.U ∧
      ∀ p ∈ reductionSet K π s, π p ∈ D.U → ∀ k : K,
        D.out (op (k : G) • p) = ((D.out p).1, (D.out p).2 * k) := by
  letI := Specs.GeoEleven.CosetPrincipal.rightMulAction K
  let f : B → F₀ := fun b => (d.chart (s b)).2
  have hds (b : B) (hb : b ∈ c.baseSet) : s b ∈ d.chart.source := by
    rw [d.source_eq, mem_preimage, hs.2 b, hd]
    exact hb
  have hf : ContMDiffOn IB IF ∞ f c.baseSet :=
    fun b hb => (d.smooth_toFun.comp hs.1.contMDiffOn hds b hb).snd
  obtain ⟨v, hv⟩ := hF.2.2.2.2 (f b₀)
  let U : Opens B := ⟨(c.baseSet : Set B) ∩ f ⁻¹' v.baseSet,
    hf.continuousOn.isOpen_inter_preimage c.baseSet.isOpen v.baseSet.isOpen⟩
  have hU : b₀ ∈ U := ⟨hb₀, hv⟩
  let a : B → G := fun b => unitSection v (f b)
  have ha : ContMDiffOn IB IG ∞ a U :=
    (smooth_unit v).comp (hf.mono inter_subset_left) (fun _ hb => hb.2)
  have haCoset b (hb : b ∈ U) : (QuotientGroup.mk (a b) : F₀) = f b := base_unit v hb.2
  let z : P → G := fun p => (a (π p))⁻¹ * (c.chart p).2
  let V₀ := π ⁻¹' (U : Set B)
  have hsource : V₀ ⊆ c.chart.source := by
    intro p hp'
    rw [c.source_eq]
    exact hp'.1
  have hz : ContMDiffOn IP IG ∞ z V₀ :=
    (ha.comp hp.1.contMDiffOn (fun _ hp' => hp')).inv.mul
      (fun p hp' => ((c.smooth_toFun.mono hsource) p hp').snd)
  let V : Opens P := ⟨V₀ ∩ z ⁻¹' W,
    hz.continuousOn.isOpen_inter_preimage (U.isOpen.preimage hp.1.continuous) W.isOpen⟩
  let into : B × K → P := fun x => c.chart.symm (x.1, a x.1 * x.2.val)
  have target (x : B × K) (hx : x.1 ∈ U) :
      (x.1, a x.1 * x.2.val) ∈ c.chart.target :=
    c.target_eq ▸ ⟨hx.1, mem_univ _⟩
  have hintoBase (x : B × K) (hx : x.1 ∈ U) : π (into x) = x.1 :=
    chartSymmBase c hx.1 _
  have hcos (p : P) (h : π p ∈ U) :
      p ∈ reductionSet K π s ↔ z p ∈ K := by
    change (orbitMk K p = s (π p)) ↔ _
    have hm : orbitMk K p ∈ d.chart.source := by
      rw [d.source_eq, mem_preimage, hd]
      exact h.1
    have he : (orbitMk K p = s (π p)) ↔
        (QuotientGroup.mk (c.chart p).2 : F₀) = f (π p) := by
      constructor
      · intro hh
        exact congrArg Prod.snd ((hcoord p h.1).symm.trans (congrArg d.chart hh))
      · intro hh
        apply d.chart.injOn hm (hds _ h.1)
        rw [hcoord p h.1]
        exact Prod.ext ((d.over_base _ (hds _ h.1)).trans (hs.2 _)).symm hh
    rw [he, ← haCoset _ h, eq_comm]
    exact QuotientGroup.eq
  have hzInto (x : B × K) (hx : x.1 ∈ U) : z (into x) = x.2.val := by
    change (a (π (into x)))⁻¹ * (c.chart (c.chart.symm _)).2 = _
    rw [hintoBase x hx, c.chart.right_inv (target x hx)]
    exact inv_mul_cancel_left _ _
  refine ⟨{
    U := U
    V := V
    out := fun p => (π p, r (z p))
    into := into
    outSmooth := hp.1.contMDiffOn.prodMk (hr.comp (hz.mono inter_subset_left) (fun _ hx => hx.2))
    intoSmooth := ?_
    outBase := fun _ => rfl
    intoBase := hintoBase
    intoMem := ?_
    subsetV := ?_
    leftInv := ?_
    rightInv := ?_ }, hU, ?_⟩
  · refine c.smooth_invFun.comp (contMDiff_fst.contMDiffOn.prodMk
      ((ha.comp contMDiff_fst.contMDiffOn (fun _ hx => hx.1)).mul
        (hi.comp contMDiff_snd).contMDiffOn)) (fun x hx => target x hx.1)
  · intro x hx
    have hu : π (into x) ∈ U := hintoBase x hx ▸ hx
    exact (hcos _ hu).mpr (hzInto x hx ▸ x.2.property)
  · intro p hp' hu
    exact ⟨hu, (hrK ⟨z p, (hcos p hu).mp hp'⟩).1⟩
  · intro p hp' hu
    have hh := (hrK ⟨z p, (hcos p hu).mp hp'⟩).2
    change c.chart.symm (π p, a (π p) * (r (z p)).val) = p
    rw [hh]
    change c.chart.symm (π p, a (π p) * ((a (π p))⁻¹ * (c.chart p).2)) = p
    have hm : p ∈ c.chart.source := c.source_eq ▸ hu.1
    rw [mul_inv_cancel_left, ← c.over_base p hm, Prod.mk.eta, c.chart.left_inv hm]
  · intro x hx
    exact Prod.ext (hintoBase x hx) (by change r (z (into x)) = x.2; rw [hzInto x hx]; exact (hrK x.2).2)
  · intro p hp' hu k
    have hm := (hcos p hu).mp hp'
    have hz' : z (op (k : G) • p) = z p * (k : G) := by
      change (a (π (op (k : G) • p)))⁻¹ * (c.chart (op (k : G) • p)).2 = _
      rw [hp.2.2.2.1, c.equivariant _ (c.source_eq ▸ hu.1), ← mul_assoc]
    change (π (op (k : G) • p), r (z (op (k : G) • p))) = (π p, r (z p) * k)
    rw [hp.2.2.2.1, hz', (hrK ⟨z p, hm⟩).2]
    exact congrArg (Prod.mk (π p)) (hrK (⟨z p, hm⟩ * k)).2

end LocalReduction

section Glue

variable [mB : IsManifold 𝓘(ℝ, EB) ∞ B] [LieGroup 𝓘(ℝ, EH) ∞ H]
variable {π : P → B} {S : Set P} [MulAction Hᵐᵒᵖ S]

include mB in
private theorem glueReduction
    (hπ : ContMDiff IP IB ∞ π)
    (hover : RightActionOverValue H (π ∘ (Subtype.val : S → P)))
    (D : B → ReductionPatch (EB := EB) (EP := EP) (EH := EH) (H := H) S π)
    (hD : ∀ b, b ∈ (D b).U)
    (heq : ∀ b (q : S), π q.val ∈ (D b).U → ∀ k : H,
      (D b).out (op k • q : S).val = (((D b).out q.val).1, ((D b).out q.val).2 * k)) :
    ∃ C : ChartedSpace (EB × EH) S, letI := C
      IsManifold IQ ∞ S ∧
      SmoothEmbedding IQ IP (Subtype.val : S → P) ∧
      SmoothPrincipalBundleValue (EB := EB) (EP := EB × EH) (EH := EH) H
        (π ∘ (Subtype.val : S → P)) := by
  let ρ : S → B := π ∘ Subtype.val
  let q₀ (b : B) : S := ⟨(D b).into (b, 1), (D b).intoMem _ (hD b)⟩
  let e (b : B) := (D b).chart hπ.continuous (q₀ b)
  have cover (q : S) : ∃ b, q ∈ (e b).source := ⟨ρ q, hD (ρ q)⟩
  have htarget (b : B) (x : B × H) (hx : x.1 ∈ (D b).U) :
      ((e b).symm x).val = (D b).into x :=
    (D b).chart_symm_val hπ.continuous (q₀ b) hx
  have htransition i j : ContMDiffOn J J ∞ ((e j).symm.trans (e i))
      ((e j).symm.trans (e i)).source := by
    let W := ((e j).symm.trans (e i)).source
    have h₁ (x : B × H) (hx : x ∈ W) : x.1 ∈ (D j).U := hx.1.1
    have h₂ (x : B × H) (hx : x ∈ W) : (D j).into x ∈ (D i).V := by
      rw [← htarget j x (h₁ x hx)]
      exact (D i).subsetV _ ((e j).symm x).property hx.2
    apply ((D i).outSmooth.comp ((D j).intoSmooth.mono (fun x hx => ⟨h₁ x hx, mem_univ _⟩)) h₂).congr
    intro x hx
    change (D i).out ((e j).symm x).val = _
    rw [htarget j x (h₁ x hx)]
    rfl
  letI : ChartedSpace (EB × EH) (B × H) := prodChartedSpace EB B EH H
  let C₀ := gluedAtlas (H := ModelProd EB EH) e cover
  let C : ChartedSpace (EB × EH) S := C₀
  letI := C
  have hpman : IsManifold J ∞ S := gluedAtlas_isManifold e cover htransition
  letI := hpman
  have hm : IsManifold IQ ∞ S := by
    rw [modelWithCornersSelf_prod]
    exact hpman
  letI := hm
  have heSmooth i : ContMDiffOn IQ J ∞ (e i) (e i).source ∧
      ContMDiffOn J IQ ∞ (e i).symm (e i).target := by
    rw [modelWithCornersSelf_prod]
    apply gluedAtlas_chart_smooth J e _ i
    intro j a ha
    exact ⟨j, a, ha, rfl⟩
  have hinc : ContMDiff IQ IP ∞ (Subtype.val : S → P) := by
    intro q
    obtain ⟨b, hb⟩ := cover q
    have hf : MapsTo (e b) (e b).source ((D b).U ×ˢ (univ : Set H)) :=
      fun _ hx => (e b).map_source hx
    have hh := (D b).intoSmooth.comp (heSmooth b).1 hf
    apply (hh.congr ?_).contMDiffAt ((e b).open_source.mem_nhds hb)
    intro x hx
    change x.val = (D b).into (e b x)
    rw [← htarget b _ ((e b).map_source hx).1, (e b).left_inv hx]
  have hinj (q : S) : Injective (mfderiv IQ IP (Subtype.val : S → P) q) := by
    obtain ⟨b, hb⟩ := cover q
    let l : P → S := (e b).symm ∘ (D b).out
    have hout : ContMDiffAt IP J ∞ (D b).out q.val :=
      (D b).outSmooth.contMDiffAt ((D b).V.isOpen.mem_nhds ((D b).subsetV q.val q.property hb))
    have hl : ContMDiffAt IP IQ ∞ l q.val :=
      ((heSmooth b).2.contMDiffAt ((e b).open_target.mem_nhds
        (show (D b).out q.val ∈ (e b).target from (e b).map_source hb))).comp q.val hout
    have hlocal : (l ∘ (Subtype.val : S → P)) =ᶠ[𝓝 q] (id : S → S) := by
      filter_upwards [(e b).open_source.mem_nhds hb] with x hx
      exact (e b).left_inv hx
    have hder := hlocal.mfderiv_eq (I := IQ) (I' := IQ)
    rw [mfderiv_comp q (hl.mdifferentiableAt (by simp)) (hinc.mdifferentiableAt (by simp)),
      mfderiv_id] at hder
    intro x y hxy
    exact (DFunLike.congr_fun hder x).symm.trans
      ((congrArg (mfderiv IP IQ l q.val) hxy).trans (DFunLike.congr_fun hder y))
  have hρ : ContMDiff IQ IB ∞ ρ := hπ.comp hinc
  let c (i : B) : PrincipalBundleChart (EB := EB) (EP := EB × EH) (EH := EH) H ρ :=
    { baseSet := (D i).U
      chart := e i
      source_eq := rfl
      target_eq := rfl
      over_base := fun q _ => (D i).outBase q.val
      smooth_toFun := (heSmooth i).1
      smooth_invFun := (heSmooth i).2
      equivariant := fun q hq k => heq i q hq k }
  refine ⟨C, hm, ⟨⟨hinc, hinj⟩, IsEmbedding.subtypeVal⟩,
    hρ, fun b => ⟨q₀ b, (D b).intoBase _ (hD b)⟩, ?_, hover, fun b => ⟨c b, hD b⟩⟩
  intro x
  obtain ⟨b, hb⟩ := cover x.1
  let W : Set (S × H) := Prod.fst ⁻¹' (e b).source
  have hW : IsOpen W := (e b).open_source.preimage continuous_fst
  let f : S × H → B × H := fun y => (ρ y.1, (e b y.1).2 * y.2)
  have hcoord : ContMDiffOn (ModelWithCorners.prod IQ IH) IH ∞ (fun y : S × H => (e b y.1).2) W :=
    fun y hy => ((heSmooth b).1.comp contMDiff_fst.contMDiffOn (fun _ hz => hz) y hy).snd
  have hf : ContMDiffOn (ModelWithCorners.prod IQ IH) J ∞ f W :=
    (hρ.comp contMDiff_fst).contMDiffOn.prodMk (hcoord.mul contMDiff_snd.contMDiffOn)
  have hmaps : MapsTo f W (e b).target := fun y hy => ⟨hy, mem_univ _⟩
  apply (((heSmooth b).2.comp hf hmaps).congr ?_).contMDiffAt (hW.mem_nhds hb)
  intro y hy
  have hm' : op y.2 • y.1 ∈ (e b).source := by
    change (π ∘ Subtype.val) (op y.2 • y.1) ∈ (D b).U
    rw [hover]
    exact hy
  have he' : e b (op y.2 • y.1) = f y := by
    exact (heq b y.1 hy y.2).trans (congrArg (fun v => (v, (e b y.1).2 * y.2))
      ((D b).outBase y.1.val))
  change op y.2 • y.1 = (e b).symm (f y)
  rw [← he', (e b).left_inv hm']

end Glue

section Extension

variable {π : P → B}
variable (K : Subgroup G) (s : B → OrbitQuotient P K)
  (hp : SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EG) G π)

set_option quotPrecheck false in
local notation "Q" => ↥(reductionSet K π s)

include hp in
private theorem actionDivision (c : PrincipalBundleChart (EB := EB) (EP := EP) (EH := EG) G π)
    {p q : P} (hpq : π p = π q) (hc : π q ∈ c.baseSet) :
    op ((c.chart q).2⁻¹ * (c.chart p).2) • q = p := by
  have hq : q ∈ c.chart.source := c.source_eq ▸ hc
  have hp' : p ∈ c.chart.source := c.source_eq ▸ (show π p ∈ c.baseSet by rwa [hpq])
  have ha : op ((c.chart q).2⁻¹ * (c.chart p).2) • q ∈ c.chart.source := by
    rw [c.source_eq, mem_preimage, hp.2.2.2.1]
    exact hc
  apply c.chart.injOn ha hp'
  rw [c.equivariant _ hq, c.over_base q hq, ← hpq, ← c.over_base p hp', mul_inv_cancel_left]

include hp in
private theorem actionFree (q : P) : Injective (fun g : G => op g • q) := by
  obtain ⟨c, hc⟩ := hp.2.2.2.2 (π q)
  intro g g' he
  have eq₂ := congrArg (fun p => (c.chart p).2) he
  change (c.chart (op g • q)).2 = (c.chart (op g' • q)).2 at eq₂
  rw [c.equivariant q (c.source_eq ▸ hc), c.equivariant q (c.source_eq ▸ hc)] at eq₂
  exact mul_left_cancel eq₂

private noncomputable def extensionEquiv
    (hρ : Surjective (π ∘ (Subtype.val : Q → P))) :
    letI := reductionAction hp.2.2.2.1 s
    letI := extensionFiberAction K
    Total K Q G ≃ P := by
  letI := reductionAction hp.2.2.2.1 s
  letI := extensionFiberAction K
  let m : Total K Q G → P := Quotient.lift (fun x : Q × G => op x.2 • x.1.val) (by
    rintro x y ⟨k, hk, hg⟩
    have hkv := congrArg Subtype.val hk
    change op (k : G) • x.1.val = y.1.val at hkv
    change (k : G)⁻¹ * x.2 = y.2 at hg
    rw [← hkv, ← hg, op_smul_op_smul, mul_inv_cancel_left])
  refine Equiv.ofBijective m ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    rintro ⟨q, g⟩ ⟨q', g'⟩ he
    change op g • q.val = op g' • q'.val at he
    have hbase := congrArg π he
    rw [hp.2.2.2.1, hp.2.2.2.1] at hbase
    have horbit := q'.property.trans ((congrArg s hbase).symm.trans q.property.symm)
    obtain ⟨h, hh⟩ := Quotient.exact horbit
    let k : K := unop h
    have hq : op (k : G) • q.val = q'.val := hh
    apply Quotient.sound
    refine ⟨k, Subtype.ext hq, ?_⟩
    change (k : G)⁻¹ * g = g'
    apply (mul_left_cancel (a := (k : G)))
    rw [mul_inv_cancel_left]
    apply actionFree hp q.val
    change op g • q.val = op ((k : G) * g') • q.val
    rw [← op_smul_op_smul, hq]
    exact he
  · intro p
    obtain ⟨q, hq⟩ := hρ (π p)
    obtain ⟨c, hc⟩ := hp.2.2.2.2 (π q.val)
    exact ⟨mk (H := K) q ((c.chart q.val).2⁻¹ * (c.chart p).2),
      actionDivision hp c hq.symm hc⟩

variable [lg : LieGroup 𝓘(ℝ, EG) ∞ G] [tg : T2Space G] [sg : SecondCountableTopology G]
  [fg : FiniteDimensional ℝ EG] [fb : FiniteDimensional ℝ EB]
  [tb : T2Space B] [sb : SecondCountableTopology B] [mb : IsManifold 𝓘(ℝ, EB) ∞ B]
  [tp : T2Space P] [sp : SecondCountableTopology P]
  [ChartedSpace EH K] [lk : LieGroup 𝓘(ℝ, EH) ∞ K] [fk : FiniteDimensional ℝ EH]
  [ChartedSpace (EB × EH) (reductionSet K π s)] [mq : IsManifold 𝓘(ℝ, EB × EH) ∞ (reductionSet K π s)]

local notation "IT" => 𝓘(ℝ, EB × EG)
local notation "ρ" => (π ∘ (Subtype.val : Q → P))

include lg tg sg fg fb tb sb mb tp sp lk fk mq in
private theorem smoothExtension (hi : ContMDiff IH IG ∞ (K.subtype : K → G))
    (hinc : ContMDiff IQ IP ∞ (Subtype.val : Q → P)) :
    letI := reductionAction hp.2.2.2.1 s
    letI := extensionFiberAction K
    SmoothPrincipalBundleValue (EB := EB) (EP := EB × EH) (EH := EH) K ρ →
    let T := Total K Q G
    let hover : RightActionOverValue K ρ := fun q k => hp.2.2.2.1 q.val k.val
    ∃ (cT : ChartedSpace (EB × EG) T), letI := cT
      IsManifold IT ∞ T ∧
      ContMDiff (ModelWithCorners.prod IQ IG) IT ∞ (fun x : Q × G => mk (H := K) x.1 x.2) ∧
      (∀ x : T, ∃ W : Opens T, x ∈ W ∧ ∃ l : W → Q × G,
        ContMDiff IT (ModelWithCorners.prod IQ IG) ∞ l ∧ ∀ y : W, mk (H := K) (l y).1 (l y).2 = y.val) ∧
      ∃ e : T ≃ₘ⟮IT, IP⟯ P,
        (∀ (q : Q) (g : G), e (mk (H := K) q g) = op g • q.val) ∧
        (∀ x : T, π (e x) = base ρ hover x) ∧
        ∀ (q : Q) (g k : G), e (mk (H := K) q (g * k)) = op k • e (mk (H := K) q g) := by
  classical
  letI := reductionAction hp.2.2.2.1 s
  letI := extensionFiberAction K
  intro hQ
  let T := Total K Q G
  let c (b : B) := (hQ.2.2.2.2 b).choose
  have hc (b : B) : b ∈ (c b).baseSet := (hQ.2.2.2.2 b).choose_spec
  letI : ContMDiffSMul IH IG ∞ K G :=
    ⟨(hi.comp contMDiff_fst).mul contMDiff_snd⟩
  have hkEmbedding : IsEmbedding (Subtype.val : K → G) := IsEmbedding.subtypeVal
  have hqEmbedding : IsEmbedding (Subtype.val : Q → P) := IsEmbedding.subtypeVal
  letI := hkEmbedding.secondCountableTopology
  letI := hqEmbedding.secondCountableTopology
  obtain ⟨_, _, C, hT, _, _, hmk, hloc, _⟩ :=
    AssociatedBundle.associatedBundle (EF := EG) (F := G) ρ hQ c (fun b => ⟨b, hc b⟩)
  letI := C
  letI := hT
  let e : T ≃ P := extensionEquiv K s hp hQ.2.1
  have he (q : Q) (g : G) : e (mk (H := K) q g) = op g • q.val := rfl
  have hfun : ContMDiff IT IP ∞ e := by
    intro x
    obtain ⟨W, hx, l, hl, hsec⟩ := hloc x
    let f : Q × G → P := fun z => op z.2 • z.1.val
    have hf : ContMDiff (ModelWithCorners.prod IQ IG) IP ∞ f :=
      hp.2.2.1.comp ((hinc.comp contMDiff_fst).prodMk contMDiff_snd)
    apply (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : W))).mp
    exact (hf.comp hl).contMDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => (congrArg e (hsec y)).symm.trans (he _ _))
  have hinv : ContMDiff IP IT ∞ e.symm := by
    intro p
    obtain ⟨d, hd⟩ := hp.2.2.2.2 (π p)
    let U := (c (π p)).baseSet
    let W := π ⁻¹' ((U : Set B) ∩ d.baseSet)
    have hW : IsOpen W := (U.isOpen.inter d.baseSet.isOpen).preimage hp.1.continuous
    have hw : p ∈ W := ⟨hc _, hd⟩
    let q : P → Q := fun y => unitSection (c (π p)) (π y)
    have hq : ContMDiffOn IP IQ ∞ q W :=
      (smooth_unit (c (π p))).comp hp.1.contMDiffOn (fun _ hy => hy.1)
    have hqBase (y) (hy : y ∈ W) : π (q y).val = π y := base_unit (c (π p)) hy.1
    let g : P → G := fun y => (d.chart (q y).val).2⁻¹ * (d.chart y).2
    have hg : ContMDiffOn IP IG ∞ g W := by
      have h₁ := d.smooth_toFun.comp (hinc.comp_contMDiffOn hq) (fun y hy => by
        rw [d.source_eq]
        change π (q y).val ∈ d.baseSet
        rw [hqBase y hy]
        exact hy.2)
      have hsub : W ⊆ d.chart.source := by
        intro y hy
        rw [d.source_eq]
        exact hy.2
      have h₂ := d.smooth_toFun.mono hsub
      have h₁g : ContMDiffOn IP IG ∞ (fun y => (d.chart (q y).val).2) W :=
        fun y hy => (h₁ y hy).snd
      exact h₁g.inv.mul (fun y hy => (h₂ y hy).snd)
    apply ((hmk.comp_contMDiffOn (hq.prodMk hg)).congr ?_).contMDiffAt (hW.mem_nhds hw)
    intro y hy
    apply e.injective
    change e (e.symm y) = e (mk (H := K) (q y) (g y))
    rw [e.apply_symm_apply, he]
    have hqD : π (q y).val ∈ d.baseSet := by rw [hqBase y hy]; exact hy.2
    exact (actionDivision hp d (hqBase y hy).symm hqD).symm
  refine ⟨C, hT, hmk, hloc, ⟨{ e with contMDiff_toFun := hfun, contMDiff_invFun := hinv },
    he, ?_, ?_⟩⟩
  · intro x
    refine Quotient.inductionOn x ?_
    rintro ⟨q, g⟩
    exact hp.2.2.2.1 q.val g
  · intro q g k
    change e (mk (H := K) q (g * k)) = op k • e (mk (H := K) q g)
    rw [he, he, op_smul_op_smul]

end Extension

end LiftReduction

open LiftReduction

set_option maxHeartbeats 1000000 in
theorem liftReduction : liftReductionType := by
  classical
  intro EB EP EG B P G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K π hp
  intro F R β A D cH cF cR mH lH hi hF ι c cover d hd hcoord s hs
  obtain ⟨W, r, hr, hrK⟩ := subgroupRetraction K hF
  let i (b : B) := (cover b).choose
  have patch (b : B) := localPatch K hp hi.1.1 hF (c (i b)) (d (i b)) (hd (i b))
    (hcoord (i b)) s hs b (cover b).choose_spec W r hr hrK
  let D₁ (b : B) := (patch b).choose
  let Q := reductionSet K π s
  letI := reductionAction hp.2.2.2.1 s
  have hover : RightActionOverValue K (π ∘ (Subtype.val : Q → P)) :=
    fun q k => hp.2.2.2.1 q.val k.val
  obtain ⟨C, mQ, hinc, hQ⟩ := glueReduction (S := Q) hp.1
    hover D₁ (fun b => (patch b).choose_spec.1)
    (fun b q hq k => (patch b).choose_spec.2 q.val q.property hq k)
  letI := C
  letI := mQ
  exact ⟨C, mQ, hinc, hQ, smoothExtension K s hp hi.1.1 hinc.1.1 hQ⟩

/-- The inverse-image construction for a closed structure subgroup, using the
quotient realization obtained from the original principal bundle. -/
theorem closedSubgroupReduction : closedSubgroupReductionType := by
  intro EB EP EG B P G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K hK π hp ι c cover
  obtain ⟨tR, sR, _, _, A, D, cH, cF, mH, lH, iH, mF, pF, _, _, cR, _, mR,
    hβ, hsurj, horbit, e, he, he', heB, d, hd, hcoord⟩ :=
    reductionQuotient (EB := EB) K hK π hp c cover
  letI := cH
  letI := cF
  letI := cR
  letI := mH
  letI := lH
  exact ⟨tR, sR, A, D, cH, cF, cR, mH, lH, iH, mF, mR, hβ, hsurj, horbit,
    d, hd, hcoord, liftReduction (EB := EB) K π hp A D iH pF c cover d hd hcoord⟩

end GeoEleven
