import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MixedCoordinates
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

noncomputable section
open Filter Topology Module
open scoped ContDiff
namespace JointExpansions.AN19.Mixed
variable {Z X Y : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma retract {f : X → Z} {g : Z → X} {a : X}
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g (f a))
    (h : ∀ᶠ x in 𝓝 a, g (f x) = x) (v : X) :
    fderiv ℝ g (f a) (fderiv ℝ f a v) = v := by
  have H := (hg.hasFDerivAt.comp a hf.hasFDerivAt).congr_of_eventuallyEq
    (show id =ᶠ[𝓝 a] g ∘ f from h.mono fun _ he => he.symm)
  exact DFunLike.congr_fun (H.unique (hasFDerivAt_id _)) v

private lemma tangent {S : Set Z} {p : Z} {d : ℕ} {T : Submodule ℝ Z}
    (h : EmbeddedPatchAt S p d T) {f : X → Z} {a : X} (hf : DifferentiableAt ℝ f a)
    (ha : f a = p) (hs : ∀ᶠ x in 𝓝 a, f x ∈ S) (v : X) :
    fderiv ℝ f a v ∈ T := by
  subst p
  obtain ⟨U,V,b,c,hu,hv,hp,hq,hb,hc,him,hl,rfl⟩ := h
  have aux : ∀ z ∈ V ∩ S, c z ∈ U ∧ b (c z) = z := by
    rw [← him]
    rintro _ ⟨x,hx,rfl⟩
    rw [hl hx]
    exact ⟨hx,rfl⟩
  have H := ((hb.contDiffAt (hu.mem_nhds (aux _ ⟨hp,hq⟩).1)).differentiableAt (by simp)).hasFDerivAt.comp a
    (((hc.contDiffAt (hv.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp a hf.hasFDerivAt)
  have he : f =ᶠ[𝓝 a] b ∘ c ∘ f := by
    filter_upwards [hf.continuousAt (hv.mem_nhds hp), hs] with x hx hy using (aux _ ⟨hx,hy⟩).2.symm
  exact ⟨fderiv ℝ c (f a) (fderiv ℝ f a v),
    DFunLike.congr_fun (H.congr_of_eventuallyEq he).fderiv.symm v⟩

private lemma radial {Λ : Set (Cot Z)} {p : Cot Z} {d} {T}
    (ht : EmbeddedPatchAt Λ p d T)
    (hc : ∀ r : ℝ, 0 < r → (p.1,r • p.2) ∈ Λ) : ((0 : Z),p.2) ∈ T := by
  let f : ℝ → Cot Z := fun r => (p.1, r • p.2)
  have hf : HasFDerivAt f ((0 : ℝ →L[ℝ] Z).prod (ContinuousLinearMap.smulRight
      (ContinuousLinearMap.id ℝ ℝ) p.2)) 1 :=
    (hasFDerivAt_const _ _).prodMk (((ContinuousLinearMap.id ℝ ℝ).smulRight p.2).hasFDerivAt)
  have H := tangent ht hf.differentiableAt (by simp [f])
    ((lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).mono hc) 1
  simpa [hf.fderiv] using H


/-- Invert the projection in embedded parameters, retaining both ambient inverse identities. -/
private lemma chart {S : Set Z} {p : Z} {d : ℕ} {T : Submodule ℝ Z}
    (h : EmbeddedPatchAt S p d T) (m : Z →L[ℝ] Y)
    [FiniteDimensional ℝ Y] (hd : finrank ℝ Y = d)
    (hi : ∀ v ∈ T, m v = 0 → v = 0) :
    ∃ g : Y → Z, (∀ᶠ x in 𝓝 (m p), ContDiffAt ℝ ∞ g x ∧ g x ∈ S ∧ m (g x) = x) ∧
      ∀ᶠ y in 𝓝 p, y ∈ S → g (m y) = y := by
  obtain ⟨U,V,f,c,hu,hv,hp,hq,hf,hc,him,hl,rfl⟩ := h
  obtain ⟨a,ha,rfl⟩ := (show p ∈ f '' U by rw [him]; exact ⟨hp,hq⟩)
  rw [hl ha] at hi
  let F := m ∘ f
  have hf' := hf.contDiffAt (hu.mem_nhds ha)
  have hF : ContDiffAt ℝ ∞ F a := m.contDiff.contDiffAt.comp a hf'
  have df := hf'.differentiableAt (by simp)
  have hD := m.hasFDerivAt.comp a df.hasFDerivAt
  have inj : Function.Injective (fderiv ℝ F a).toLinearMap := by
    apply (injective_iff_map_eq_zero _).2
    intro v hv'
    have hz := hi _ ⟨v,rfl⟩ (by rw [show fderiv ℝ F a = _ from hD.fderiv] at hv'; exact hv')
    have hh := retract df ((hc.contDiffAt (hv.mem_nhds hp)).differentiableAt (by simp))
      (show ∀ᶠ x in 𝓝 a, c (f x) = x from (hu.eventually_mem ha).mono fun _ hx => hl hx) v
    change fderiv ℝ f a v = 0 at hz
    rw [hz,map_zero] at hh
    exact hh.symm
  have dim : finrank ℝ (E d) = finrank ℝ Y := by simp [E, hd]
  let L := (LinearEquiv.ofBijective _ ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩).toContinuousLinearEquiv
  have hL : HasFDerivAt F (L : E d →L[ℝ] Y) a :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  let b := hF.toOpenPartialHomeomorph F hL (by simp)
  have ha' : a ∈ b.source := hF.mem_toOpenPartialHomeomorph_source hL _
  refine ⟨f ∘ b.symm, ?_, ?_⟩
  · have hb : Tendsto b.symm (𝓝 (b a)) (𝓝 a) := by
      simpa [b.left_inv ha'] using (b.symm.continuousAt (b.map_source ha')).tendsto
    have inv : ∀ᶠ u in 𝓝 a, (fderiv ℝ F u).IsInvertible :=
      (hF.fderiv_right (m := 1) (by simp)).continuousAt.eventually
        (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem
          (show (fderiv ℝ F a).IsInvertible from ⟨L,rfl⟩))
    change ∀ᶠ x in 𝓝 (b a), _
    filter_upwards [hb.eventually inv, hb.eventually (hu.eventually_mem ha),
      b.open_target.eventually_mem (b.map_source ha')] with x hx hy hz
    obtain ⟨l,he⟩ := hx
    have sf := hf.contDiffAt (hu.mem_nhds hy)
    have sb : ContDiffAt ℝ ∞ F (b.symm x) := m.contDiff.contDiffAt.comp _ sf
    have db : HasFDerivAt F (l : E d →L[ℝ] Y) (b.symm x) := by
      rw [he]; exact (sb.differentiableAt (by simp)).hasFDerivAt
    exact ⟨sf.comp x (b.contDiffAt_symm hz db sb),
      (show f (b.symm x) ∈ V ∩ S by rw [← him]; exact ⟨_,hy,rfl⟩).2, b.right_inv hz⟩
  · have hc' := (hc.contDiffAt (hv.mem_nhds hp)).continuousAt
    filter_upwards [hv.eventually_mem hp, hc'.eventually
      (b.open_source.eventually_mem (show c (f a) ∈ b.source by rw [hl ha]; exact ha'))] with y hy hy' hs
    obtain ⟨u,hu',rfl⟩ := (show y ∈ f '' U by rw [him]; exact ⟨hy,hs⟩)
    rw [hl hu'] at hy'
    exact congrArg f (b.left_inv hy')

private lemma tangent_retract {S : Set Z} {p : Z} {d : ℕ} {T : Submodule ℝ Z}
    (h : EmbeddedPatchAt S p d T) {m : Z →L[ℝ] Y} {g : Y → Z}
    (hg : DifferentiableAt ℝ g (m p)) (he : ∀ᶠ y in 𝓝 p, y ∈ S → g (m y) = y)
    (v : Z) (hv : v ∈ T) : fderiv ℝ g (m p) (m v) = v := by
  obtain ⟨U,V,f,c,hu,_,hp,hq,hf,_,him,hl,rfl⟩ := h
  obtain ⟨a,ha,rfl⟩ := (show p ∈ f '' U by rw [him]; exact ⟨hp,hq⟩)
  rw [hl ha] at hv
  obtain ⟨w,rfl⟩ := hv
  have df := ((hf.contDiffAt (hu.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  have H := hg.hasFDerivAt.comp a (m.hasFDerivAt.comp a df)
  have hh : f =ᶠ[𝓝 a] g ∘ m ∘ f := by
    filter_upwards [df.continuousAt.eventually he, hu.eventually_mem ha] with x hx hy
    exact (hx (show f x ∈ V ∩ S by rw [← him]; exact ⟨_,hy,rfl⟩).2).symm
  exact DFunLike.congr_fun ((H.congr_of_eventuallyEq hh).unique df) w

variable [FiniteDimensional ℝ Z]
/-- Take I to be the base image. Isotropy kills the I component of any vertical covector. -/
private lemma chooseProjection {T : Submodule ℝ (Cot Z)}
    (iso : ∀ v ∈ T, ∀ w ∈ T, v.2 w.1 - w.2 v.1 = 0) :
    ∃ (I J : Submodule ℝ Z) (A : Z →L[ℝ] I) (B : Z →L[ℝ] J),
      IsCompl I J ∧ (∀ z, (A z : Z) + (B z : Z) = z) ∧
      (∀ j : J, A j = 0) ∧ (∀ v ∈ T, project I J A v = 0 → v = 0) := by
  let I := T.map (LinearMap.fst ℝ Z (Z →L[ℝ] ℝ))
  obtain ⟨J,h⟩ := I.exists_isCompl
  let A := (I.projectionOnto J h).toContinuousLinearMap
  let B := (J.projectionOnto I h.symm).toContinuousLinearMap
  have sum : ∀ z, (A z : Z) + (B z : Z) = z := Submodule.projection_add_projection_eq_self h
  refine ⟨I,J,A,B,h,sum,Submodule.projectionOnto_apply_right h,?_⟩
  intro v hv he
  have hz : v.1 = 0 := by
    let i : I := ⟨v.1,v,hv,rfl⟩
    have eq : i = 0 := (Submodule.projectionOnto_apply_left h i).symm.trans (congrArg Prod.fst he)
    exact congrArg Subtype.val eq
  refine Prod.ext hz (ContinuousLinearMap.ext fun z => ?_)
  obtain ⟨w,hw,heq⟩ := (A z).property
  change w.1 = _ at heq
  have hy := iso v hv w hw
  rw [hz,map_zero,sub_zero,heq] at hy
  have hj : v.2 (B z) = 0 := DFunLike.congr_fun (congrArg Prod.snd he) (B z)
  change v.2 z = 0
  rw [← sum z,map_add,hy,hj,add_zero]

private lemma dimCoord {I J : Submodule ℝ Z} (h : IsCompl I J) :
    finrank ℝ (Coord I J) = finrank ℝ Z := by
  have e : (J →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (J →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  rw [finrank_prod, ← e.finrank_eq, finrank_linearMap ℝ ℝ]
  simpa using Submodule.finrank_add_eq_of_isCompl h

variable {I J : Submodule ℝ Z} {A : Z →L[ℝ] I} {B : Z →L[ℝ] J}
  {g : Coord I J → Cot Z} {Λ : Set (Cot Z)}

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
private lemma ratioCont (a : X × Y) (h : a.2 ≠ 0) :
    ContinuousAt (fun t : (X × Y) × (X × Y) => ‖t.2.2‖ / ‖t.1.2‖) (a,a) := by
  apply ContinuousAt.div
  · exact continuousAt_snd.snd.norm
  · exact continuousAt_fst.snd.norm
  · exact norm_ne_zero_iff.mpr h
private lemma ratioEq (x : X) (hx : x ≠ 0) (r : ℝ) (hr : 0 < r) : ‖r • x‖ / ‖x‖ = r := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx)]
omit [NormedSpace ℝ X] in
private lemma nz (a : X) (h : a ≠ 0) : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr h
omit [FiniteDimensional ℝ Z] in
set_option maxHeartbeats 250000 in
private lemma shrink {p : Cot Z} (hp : p ∈ Λ)
    (hn : (project I J A p).2 ≠ 0)
    (hg : ∀ᶠ x in 𝓝 (project I J A p), ContDiffAt ℝ ∞ g x ∧ g x ∈ Λ ∧ project I J A (g x) = x)
    (he : ∀ᶠ y in 𝓝 p, y ∈ Λ → g (project I J A y) = y) :
    ∃ (U : Set (Coord I J)) (V : Set (Cot Z)),
      IsOpen U ∧ IsOpen V ∧ p ∈ V ∧ project I J A p ∈ U ∧
      (∀ y ∈ V ∩ Λ, project I J A y ∈ U ∧ g (project I J A y) = y) ∧
      ∀ x ∈ U, ContDiffAt ℝ ∞ g x ∧ g x ∈ V ∩ Λ ∧ project I J A (g x) = x ∧ x.2 ≠ 0 ∧
        ∀ r : ℝ, 0 < r → (x.1,r • x.2) ∈ U → ((g x).1,r • (g x).2) ∈ V := by
  let m := project I J A
  generalize ha0 : project I J A p = a at hn hg ⊢
  have eq : g a = p := ha0 ▸ he.self_of_nhds hp
  obtain ⟨W,hw,ho,hp'⟩ := mem_nhds_iff.mp he
  -- The norm ratio recovers the dilation for two mixed points on the same ray.
  -- Continuity at the diagonal keeps the lifted dilation inside the inverse chart.
  let R : Coord I J × Coord I J → Cot Z := fun t =>
    ((g t.1).1, (‖t.2.2‖ / ‖t.1.2‖) • (g t.1).2)
  have cg : ContinuousAt g a := hg.self_of_nhds.1.continuousAt
  have cr : ContinuousAt R (a,a) := by
    have cf : ContinuousAt (@Prod.fst (Coord I J) (Coord I J)) (a,a) := continuousAt_fst
    have cs : ContinuousAt (@Prod.snd (Coord I J) (Coord I J)) (a,a) := continuousAt_snd
    have c : ContinuousAt (fun t : Coord I J × Coord I J => g t.1) (a,a) :=
      cg.comp (f := Prod.fst) cf
    have ratio : ContinuousAt (fun t : Coord I J × Coord I J => ‖t.2.2‖ / ‖t.1.2‖) (a,a) := ratioCont a hn
    exact c.fst.prodMk (ratio.smul c.snd)
  have hr := cr.eventually (ho.eventually_mem (show R (a,a) ∈ W by
    simp only [R,div_self (nz a.2 hn),one_smul,Prod.mk.eta,eq]; exact hp'))
  rw [nhds_prod_eq, eventually_prod_iff] at hr
  obtain ⟨u,hu,v,hv,huv⟩ := hr
  obtain ⟨U,hU,hopen,ha⟩ := mem_nhds_iff.mp (hg.and (hu.and (hv.and
    ((show ContinuousAt (@Prod.snd I (J →L[ℝ] ℝ)) a from continuousAt_snd).eventually (eventually_ne_nhds hn)))))
  refine ⟨U,W ∩ m ⁻¹' U,hopen,ho.inter (hopen.preimage m.continuous),⟨hp',show m p ∈ U from ha0.symm ▸ ha⟩,ha,
    fun y hy => ⟨hy.1.2,hw hy.1.1 hy.2⟩,?_⟩
  intro x hx
  obtain ⟨⟨dx,sx,mx⟩,ux,vx,nx⟩ := hU hx
  have gx : g x ∈ W := by
    simpa [R,div_self (nz x.2 nx)] using huv ux vx
  refine ⟨dx,⟨⟨gx,show m (g x) ∈ U by rw [show m (g x) = x from mx]; exact hx⟩,sx⟩,mx,nx,?_⟩
  intro r hr hxr
  constructor
  · have h := huv ux (hU hxr).2.2.1
    simpa [R,ratioEq x.2 nx r hr] using h
  · have e : m ((g x).1,r • (g x).2) = (x.1,r • x.2) := by
      exact congrArg (fun t : Coord I J => (t.1,r • t.2)) mx
    exact Set.mem_preimage.mpr (e.symm ▸ hxr)

variable {N : ℕ} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ} {q : Z × E N}

omit [FiniteDimensional ℝ Z] in
private lemma euler (h : IsPhase Ω φ) (hq : q ∈ criticalSet Ω φ) : φ q = 0 := by
  have df := ((h.2.1.contDiffAt (h.1.1.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
  let l := (ContinuousLinearMap.id ℝ ℝ).smulRight q.2
  let k := (ContinuousLinearMap.id ℝ ℝ).smulRight (φ q)
  have d := (hasFDerivAt_const q.1 (1 : ℝ)).prodMk l.hasFDerivAt
  have dc := HasFDerivAt.comp (g := φ) 1 (by simpa [l] using df : HasFDerivAt φ (fderiv ℝ φ q) (q.1,l 1)) d
  have eq : (⇑k) =ᶠ[𝓝 (1 : ℝ)] φ ∘ (fun x => (q.1,l x)) :=
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).mono fun r hr => (h.2.2 q hq.1 r hr).symm
  have he := DFunLike.congr_fun ((dc.congr_of_eventuallyEq eq).unique k.hasFDerivAt) 1
  have hh : fderiv ℝ φ q (0,q.2) = φ q := by simpa [k,l] using he
  rw [← hh]
  have sum : ((0 : Z),q.2) = ∑ j : Fin N, q.2 j • ((0 : Z), EuclideanSpace.single j 1) := by
    ext i
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Pi.single_apply]
  rw [sum,map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul,show fderiv ℝ φ q (0,EuclideanSpace.single j 1) = 0 from hq.2 j,smul_zero]

omit [FiniteDimensional ℝ Z] in
private lemma liftDiff (h : IsPhase Ω φ) (hq : q ∈ Ω) :
    DifferentiableAt ℝ (phaseLift φ) q ∧
    DifferentiableAt ℝ (fun p j => phasePartial φ j p) q := by
  have d := (h.2.1.contDiffAt (h.1.1.mem_nhds hq)).fderiv_right (m := 1) (by simp)
  have dd := d.differentiableAt one_ne_zero
  let i := ContinuousLinearMap.inl ℝ Z (E N)
  constructor
  · have eq : phaseLift φ =ᶠ[𝓝 q] (fun p => (p.1,(fderiv ℝ φ p).comp i)) := by
      filter_upwards [h.1.1.eventually_mem hq] with p hp
      have df := ((h.2.1.contDiffAt (h.1.1.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
      have dz := (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1)
      exact Prod.ext rfl (df.comp p.1 dz).fderiv
    exact (differentiableAt_fst.prodMk (dd.clm_comp (differentiableAt_const i))).congr_of_eventuallyEq eq
  · exact differentiableAt_pi.mpr fun j => dd.clm_apply (differentiableAt_const (0,EuclideanSpace.single j 1))

private lemma mappedDim (L : X →ₗ[ℝ] Y) (T : Submodule ℝ X) (hi : Function.Injective L) :
    finrank ℝ (T.map L) = finrank ℝ T := by
  rw [← T.range_subtype, ← LinearMap.range_comp, T.range_subtype]
  exact LinearMap.finrank_range_of_inj (hi.comp T.subtype_injective)

private lemma fiberDim {e : ℕ} (h : IsCleanPhase Ω φ e Λ) (hq : q ∈ criticalSet Ω φ) :
    finrank ℝ (fiberTangent φ q) = e := by
  let T := LinearMap.ker (phaseThetaDifferential φ q)
  let P := (fderiv ℝ (phaseLift φ) q).toLinearMap.comp T.subtype
  have he : (LinearMap.ker P).map T.subtype = fiberTangent φ q := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property,hu⟩
    · intro hv
      exact ⟨⟨v,hv.1⟩,hv.2,rfl⟩
  rw [← he,mappedDim _ _ T.subtype_injective]
  exact (h.2.2.2.2 q hq).2.2.2

omit [FiniteDimensional ℝ Z] in
private lemma post {f : X → Y} {a : X} {D : X →L[ℝ] Y} (df : HasFDerivAt f D a) (b : Y →L[ℝ] Z) :
    HasFDerivAt (b ∘ f) (b.comp D) a := b.hasFDerivAt.comp a df

private lemma kernelEq {e : ℕ} (h : IsCleanPhase Ω φ e Λ) (hq : q ∈ criticalSet Ω φ)
    (hj : ∀ j : J, A j = 0)
    (dg : DifferentiableAt ℝ g (project I J A (phaseLift φ q)))
    (he : ∀ᶠ y in 𝓝 (phaseLift φ q), y ∈ Λ → g (project I J A y) = y) :
    (LinearMap.ker (hessian J φ q)).map
      (J.subtype.prodMap (LinearMap.id : E N →ₗ[ℝ] E N)) = fiberTangent φ q := by
  let L := fderiv ℝ (phaseLift φ) q
  let D := phaseThetaDifferential φ q
  let i := J.subtype.prodMap (LinearMap.id : E N →ₗ[ℝ] E N)
  obtain ⟨dl,dt⟩ := liftDiff h.1 hq.1
  have base (v : Z × E N) : (L v).1 = v.1 :=
    DFunLike.congr_fun (dl.hasFDerivAt.fst.unique (hasFDerivAt_fst)) v
  let b : (Z →L[ℝ] ℝ) →L[ℝ] (J →L[ℝ] ℝ) := J.subtypeL.precomp ℝ
  have grad := (post (X := Z × E N) (Y := Z →L[ℝ] ℝ) (Z := J →L[ℝ] ℝ) dl.hasFDerivAt.snd b).prodMk dt.hasFDerivAt
  have H (u : J × E N) : hessian J φ q u = (b (L (i u)).2,D (i u)) :=
    DFunLike.congr_fun (show fderiv ℝ (gradient J φ) q = _ from grad.fderiv) (i u)
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    change hessian J φ q u = 0 at hu
    rw [H] at hu
    have hd : D (i u) = 0 := congrArg Prod.snd hu
    refine ⟨hd,?_⟩
    have hm : project I J A (L (i u)) = 0 := by
      apply Prod.ext
      · change A (L (i u)).1 = 0
        rw [base]; exact hj u.1
      · exact congrArg Prod.fst hu
    have hh := tangent_retract (Z := Cot Z) (Y := Coord I J) (m := project I J A) (g := g) (h.2.2.2.2 q hq).2.2.1 dg he (L (i u))
      ⟨⟨i u,hd⟩,rfl⟩
    rw [hm,map_zero] at hh
    exact hh.symm
  · intro hv
    have hl : L v = 0 := hv.2
    have hz : v.1 = 0 := (base v).symm.trans (congrArg Prod.fst hl)
    let u : J × E N := (0,v.2)
    have hi : i u = v := Prod.ext hz.symm rfl
    refine ⟨u,?_,hi⟩
    change hessian J φ q u = 0
    rw [H,hi,hl,show D v = 0 from hv.1]
    exact Prod.ext (map_zero b) rfl

private lemma genDiff {x : Coord I J} (h : ConicLagrangianPatch Λ)
    (sum : ∀ z, (A z : Z) + (B z : Z) = z)
    (dg : DifferentiableAt ℝ g x) (hs : ∀ᶠ y in 𝓝 x, g y ∈ Λ)
    (hm : ∀ᶠ y in 𝓝 x, project I J A (g y) = y)
    (v : Coord I J) :
    fderiv ℝ (generating I J B g) x v = (g x).2 v.1 - v.2 (B (g x).1) := by
  obtain ⟨_,hc,T,ht,iso⟩ := h _ hs.self_of_nhds
  let w := fderiv ℝ g x v
  have hw : w ∈ T := tangent ht dg rfl hs v
  have hz : (g x).2 w.1 = 0 := by
    have hh := iso _ (radial ht hc) w hw
    simpa using hh
  have dh := (post (X := Coord I J) (Y := Cot Z) (Z := Coord I J) dg.hasFDerivAt (project I J A)).congr_of_eventuallyEq
    (show id =ᶠ[𝓝 x] project I J A ∘ g from hm.mono fun _ hy => hy.symm)
  have vw : project I J A w = v := DFunLike.congr_fun (dh.unique (hasFDerivAt_id _)) v
  have hw' : A w.1 = v.1 := congrArg Prod.fst vw
  have hx : (g x).2 (B w.1) = x.2 (B w.1) :=
    DFunLike.congr_fun (congrArg Prod.snd hm.self_of_nhds) (B w.1)
  have hz' := congrArg (g x).2 (sum w.1)
  rw [map_add,hw',hx,hz] at hz'
  have df := (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).clm_apply
    (post (X := Coord I J) (Y := Z) (Z := J) dg.hasFDerivAt.fst B)
  rw [show fderiv ℝ (generating I J B g) x = _ from df.neg.fderiv]
  change -(x.2 (B w.1) + v.2 (B (g x).1)) = _
  rw [eq_neg_of_add_eq_zero_left hz',sub_eq_add_neg,neg_add]

set_option maxHeartbeats 500000 in
theorem mixedCoordinates : Expected := by
  intro Z _ _ _ Λ h p hp
  obtain ⟨hn,hc,T,ht,iso⟩ := h p hp
  obtain ⟨I,J,A,B,compl,sum,hj,hi⟩ := chooseProjection iso
  let m := project I J A
  have nzp : (m p).2 ≠ 0 := by
    intro hz
    have hh := hi _ (radial ht hc) (Prod.ext (map_zero A) hz)
    exact hn (congrArg Prod.snd hh)
  obtain ⟨g,hg,he⟩ := chart (Z := Cot Z) (Y := Coord I J) ht m (dimCoord compl) hi
  obtain ⟨U,V,ou,ov,pv,pu,left,right⟩ := shrink (I := I) (J := J) (A := A) (g := g) hp nzp hg he
  have sg : ContDiffOn ℝ ∞ g U := fun x hx => (right x hx).1.contDiffWithinAt
  have ss : ContDiffOn ℝ ∞ (generating I J B g) U := by
    exact (contDiffOn_snd.clm_apply (B.contDiff.comp_contDiffOn sg.fst)).neg
  refine ⟨I,J,A,B,g,U,V,compl,sum,ou,ov,pv,pu,sg,ss,left,?_⟩
  intro x hx
  obtain ⟨dx,sx,mx,nx,scale⟩ := right x hx
  refine ⟨sx,mx,nx,?_,?_,?_⟩
  · intro r hr hxr
    have hs := (left _ ⟨scale r hr hxr,(h _ sx.2).2.1 r hr⟩).2
    have mm : m ((g x).1,r • (g x).2) = (x.1,r • x.2) :=
      congrArg (fun t : Coord I J => (t.1,r • t.2)) mx
    change g (m _) = _ at hs
    rw [mm] at hs
    simp [generating,hs]
  · exact genDiff (A := A) (B := B) (g := g) h sum (dx.differentiableAt (by simp))
      ((ou.eventually_mem hx).mono fun y hy => (right y hy).2.1.2)
      ((ou.eventually_mem hx).mono fun y hy => (right y hy).2.2.1)
  · intro N e Ω φ clean q hq
    have eq : phaseLift φ q = g x := hq.2
    have mq : m (phaseLift φ q) = x := by rw [eq]; exact mx
    have dg : DifferentiableAt ℝ g (m (phaseLift φ q)) := by
      rw [mq]; exact dx.differentiableAt (by simp)
    have inv : ∀ᶠ y in 𝓝 (phaseLift φ q), y ∈ Λ → g (m y) = y :=
      (ov.eventually_mem (show phaseLift φ q ∈ V by rw [eq]; exact sx.1)).mono
        fun y hy hy' => (left y ⟨hy,hy'⟩).2
    have ker := kernelEq (A := A) (g := g) clean hq.1 hj dg inv
    refine ⟨?_,Prod.ext (congrArg Prod.snd mq) (funext hq.1.2),ker,?_⟩
    · rw [euler clean.1 hq.1,zero_sub, generating,← eq]; rfl
    · let i := J.subtype.prodMap (LinearMap.id : E N →ₗ[ℝ] E N)
      have ii : Function.Injective i := fun u v huv =>
        Prod.ext (Subtype.ext (congrArg Prod.fst huv)) (congrArg (@Prod.snd Z (E N)) huv)
      have kd := fiberDim clean hq.1
      rw [← ker,mappedDim i _ ii] at kd
      have rank := (hessian J φ q).finrank_range_add_finrank_ker
      rw [kd,finrank_prod,show finrank ℝ (E N) = N by simp [E]] at rank
      omega

end JointExpansions.AN19.Mixed
