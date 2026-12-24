import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ParamClosure
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClLabelcompact
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Metric Function
open DiskSpec (S)
open ClParamdefsSpec (ParameterSpace ParameterSphereHolomorphicOn IsHolomorphicMotion)
open ClLabelcompactSpec (labelClosure)
open NormalitySpec (restrictedFamily)
open ParamClosureSpec

open private parameterSphereContinuousAt from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClMulti

private def motionLabel {n : ℕ} {U : Set (ParameterSpace n)} {f : ParameterSpace n → S}
    (hf : ParameterSphereHolomorphicOn U f) : C(U, S) :=
  ⟨fun t => f t, continuousOn_iff_continuous_domRestrict.mp
    (fun _ ht => (parameterSphereContinuousAt hf ht).continuousWithinAt)⟩

private theorem motionLabel_mem {n : ℕ} {U : Set (ParameterSpace n)} {E : Set S}
    {h : ParameterSpace n → E → S} (x : E)
    (hx : ParameterSphereHolomorphicOn U (fun t => h t x)) :
    motionLabel hx ∈ labelClosure U h :=
  subset_closure ⟨_, mem_range_self x, fun _ => rfl⟩

private theorem labelClosure_eval_image {n : ℕ} {U : Set (ParameterSpace n)} {E : Set S}
    {h : ParameterSpace n → E → S} (hc : IsCompact (labelClosure U h))
    (hh : ∀ x, ParameterSphereHolomorphicOn U (fun t => h t x)) (t : U) :
    (fun g : C(U, S) => g t) '' labelClosure U h = closure (range (h t)) := by
  have heval : Continuous (fun g : C(U, S) => g t) := continuous_eval_const t
  have himage : (fun g : C(U, S) => g t) ''
      restrictedFamily U (range fun x : E => fun t => h t x) = range (h t) := by
    ext y
    constructor
    · rintro ⟨g, ⟨_, ⟨x, rfl⟩, hx⟩, rfl⟩
      exact ⟨x, (hx t).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨motionLabel (hh x), ⟨_, mem_range_self x, fun _ => rfl⟩, rfl⟩
  refine subset_antisymm ?_ ?_
  · unfold labelClosure
    rw [← himage]
    exact image_closure_subset_closure_image heval
  · rw [← himage]
    exact closure_minimal (image_mono subset_closure) (hc.image heval).isClosed

theorem labelClosure_homeomorph : labelClosure_homeomorph_type := by
  intro n center base R E h hthree hm t
  obtain ⟨hc, _, hi⟩ := labelClosure_properties hthree hm
  have himage := labelClosure_eval_image hc hm.2.2.2 t
  let := isCompact_iff_compactSpace.mp hc
  let F : labelClosure (ball center R) h → closure (range (h t)) :=
    fun g => ⟨g.val t, himage ▸ mem_image_of_mem _ g.property⟩
  have hF : IsHomeomorph F := by
    apply isHomeomorph_iff_continuous_bijective.mpr
    refine ⟨((continuous_eval_const t).comp continuous_subtype_val).subtype_mk _, ?_, ?_⟩
    · intro f g he
      exact Subtype.ext (hi t f.property g.property (congrArg Subtype.val he))
    · intro y
      have hy : y.val ∈ (fun g : C(ball center R, S) => g t) '' labelClosure (ball center R) h :=
        himage.symm ▸ y.property
      obtain ⟨g, hg, he⟩ := hy
      exact ⟨⟨g, hg⟩, Subtype.ext he⟩
  exact ⟨hF.homeomorph F, fun _ => rfl⟩

private theorem parameterHolomorphic_congr {n : ℕ} {U : Set (ParameterSpace n)}
    {f g : ParameterSpace n → S} (hf : ParameterSphereHolomorphicOn U f)
    (he : EqOn g f U) : ParameterSphereHolomorphicOn U g := by
  refine ⟨hf.1, fun t ht => ?_⟩
  obtain ⟨c, V, ho, hm, hsub, hmap, hd⟩ := hf.2 t ht
  refine ⟨c, V, ho, hm, hsub, ?_, hd.congr ?_⟩
  · intro s hs
    rw [he (hsub hs)]
    exact hmap hs
  · intro s hs
    rw [he (hsub hs)]

theorem holomorphicMotion_closure : holomorphicMotion_closure_type := by
  classical
  intro n center base R E h hthree hm
  let U := ball center R
  let b : U := ⟨base, hm.1⟩
  obtain ⟨hc, hh, hi⟩ := labelClosure_properties hthree hm
  obtain ⟨ev, hev⟩ := labelClosure_homeomorph hthree hm b
  have hbase : range (h b) = E := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rw [hm.2.2.1 x]
      exact x.property
    · intro hy
      exact ⟨⟨y, hy⟩, hm.2.2.1 ⟨y, hy⟩⟩
  let e : labelClosure U h ≃ₜ closure E :=
    ev.trans (Homeomorph.setCongr (congrArg closure hbase))
  have he (g : labelClosure U h) : (e g : S) = g.val b := hev g
  let H (t : ParameterSpace n) (x : closure E) : S :=
    if ht : t ∈ U then (e.symm x).val ⟨t, ht⟩ else x.val
  have hH (t : U) (x : closure E) : H t x = (e.symm x).val t :=
    dite_eq_left t.property
  have hlabel (x : closure E) : (e.symm x).val b = x.val :=
    (he (e.symm x)).symm.trans (congrArg Subtype.val (e.apply_symm_apply x))
  let i : E → closure E := fun x => ⟨x.val, subset_closure x.property⟩
  have hAgree (t : U) (x : E) : H t (i x) = h t x := by
    let g : labelClosure U h :=
      ⟨motionLabel (hm.2.2.2 x), motionLabel_mem x (hm.2.2.2 x)⟩
    have hg : e g = i x := Subtype.ext ((he g).trans (hm.2.2.1 x))
    rw [hH, ← hg, e.symm_apply_apply]
    rfl
  refine ⟨H, ⟨hm.1, ?_, ?_, ?_⟩, fun t ht => hAgree ⟨t, ht⟩, ?_, ?_, ?_⟩
  · intro t ht x y hxy
    rw [hH ⟨t, ht⟩, hH ⟨t, ht⟩] at hxy
    exact e.symm.injective (Subtype.ext (hi ⟨t, ht⟩ (e.symm x).property (e.symm y).property hxy))
  · intro x
    exact (hH b x).trans (hlabel x)
  · intro x
    obtain ⟨G, hG, hGg⟩ := hh (e.symm x).val (e.symm x).property
    exact parameterHolomorphic_congr hG
      (fun t ht => (hH ⟨t, ht⟩ x).trans (hGg ⟨t, ht⟩).symm)
  · let := isOpen_ball (x := center) (ε := R) |>.locallyCompactSpace
    have hcEval : Continuous (fun p : C(U, S) × U => p.1 p.2) := continuous_eval
    exact (hcEval.comp
      ((continuous_subtype_val.comp (e.symm.continuous.comp continuous_snd)).prodMk
        continuous_fst)).congr (fun p => (hH p.1 p.2).symm)
  · intro t ht
    refine Eq.trans ?_ (labelClosure_eval_image hc hm.2.2.2 ⟨t, ht⟩)
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(e.symm x).val, (e.symm x).property, (hH ⟨t, ht⟩ x).symm⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨e ⟨g, hg⟩, (hH ⟨t, ht⟩ _).trans (by rw [e.symm_apply_apply])⟩
  · intro G hG hGE t ht
    have hiE : Injective i :=
      fun _ _ hxy => Subtype.ext (congrArg (fun z : closure E => z.val) hxy)
    obtain ⟨a, c, d, hac, had, hcd⟩ := hthree
    have hthree' : ∃ a c d : closure E, a ≠ c ∧ a ≠ d ∧ c ≠ d :=
      ⟨i a, i c, i d, hiE.ne hac, hiE.ne had, hiE.ne hcd⟩
    obtain ⟨_, _, hsep⟩ := labelClosure_properties hthree' hG
    have hsub : labelClosure U h ⊆ labelClosure U G := by
      apply closure_mono
      rintro g ⟨_, ⟨x, rfl⟩, hg⟩
      exact ⟨_, mem_range_self (i x), fun s => (hg s).trans (hGE s s.property x).symm⟩
    funext x
    let g := motionLabel (hG.2.2.2 x)
    have hg : g ∈ labelClosure U G := motionLabel_mem x (hG.2.2.2 x)
    have heq : g = (e.symm x).val :=
      hsep b hg (hsub (e.symm x).property) ((hG.2.2.1 x).trans (hlabel x).symm)
    exact (congrArg (fun k : C(U, S) => k ⟨t, ht⟩) heq).trans (hH ⟨t, ht⟩ x).symm

end YeChenII
