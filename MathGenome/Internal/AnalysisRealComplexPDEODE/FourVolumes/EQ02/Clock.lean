import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Clock
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

open Set
noncomputable section
namespace FourVolumes.EQ02.Clock
universe u v
variable {E : Type u} {P : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {U : Set ((ℝ × E) × P)} {f : ℝ → E → P → E} {s : ℝ} {ξ : E} {p : P}
  {I J : Set ℝ} {x : ℝ → E} {z : ℝ → (ℝ × E) × P}

private theorem elapsed_interval (hi : SolutionInterval I) (s : ℝ) :
    SolutionInterval (elapsed s I) := by
  obtain ⟨hc, a, ha, b, hb, hn⟩ := hi
  exact ⟨hc.preimage_mono (f := fun h => s + h) (fun _ _ h => add_le_add_right h _),
    a - s, by simpa [elapsed], b - s, by simpa [elapsed], fun h => hn (sub_left_inj.mp h)⟩

private theorem absolute_interval (hi : SolutionInterval J) (s : ℝ) :
    SolutionInterval (absolute s J) := by
  obtain ⟨hc, a, ha, b, hb, hn⟩ := hi
  exact ⟨hc.preimage_mono (f := fun t => t - s) (fun _ _ h => sub_le_sub_right h _),
    a + s, by simpa [absolute], b + s, by simpa [absolute], fun h => hn (add_right_cancel h)⟩

theorem augment_ivp (hx : ClassicalIVP (DomainSlice U p) (FieldSlice f p) I x s ξ) :
    ClassicalIVP (univ ×ˢ U) (autonomous f) (elapsed s I) (augment s p x) 0 ((s, ξ), p) := by
  obtain ⟨⟨hi, hg, hc, hv, hd⟩, hs, he⟩ := hx
  have hm : MapsTo (fun h => s + h) (elapsed s I) I := fun _ h => h
  have ht : ContinuousOn (fun h => s + h) (elapsed s I) :=
    (continuous_const.add continuous_id).continuousOn
  refine ⟨⟨elapsed_interval hi s, fun h hh => ⟨mem_univ _, hg _ (hm hh)⟩,
    (ht.prodMk (hc.comp ht hm)).prodMk continuousOn_const,
    (continuousOn_const.prodMk (hv.comp ht hm)).prodMk continuousOn_const, ?_⟩,
    by simpa [elapsed], by simp [augment, he]⟩
  intro h hh
  have dt : HasDerivWithinAt (fun r => s + r) 1 (elapsed s I) h :=
    (hasDerivWithinAt_id h _).const_add s
  have dx := (hd _ (hm hh)).scomp h dt hm
  rw [one_smul] at dx
  exact (dt.prodMk dx).prodMk (hasDerivWithinAt_const h _ p)

private theorem fixed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hc : OrdConnected J) (h0 : 0 ∈ J)
    (hd : ∀ h ∈ J, HasDerivWithinAt g 0 J h) {h : ℝ} (hh : h ∈ J) : g h = g 0 := by
  have he := (hc.convex (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) hd (by simp) h0 hh
  simpa [sub_eq_zero] using he

theorem coordinates (hz : ClassicalIVP (univ ×ˢ U) (autonomous f) J z 0 ((s, ξ), p))
    {h : ℝ} (hh : h ∈ J) : (z h).1.1 = s + h ∧ (z h).2 = p := by
  obtain ⟨⟨hi, _, _, _, hd⟩, h0, he⟩ := hz
  have dt : ∀ r ∈ J, HasDerivWithinAt (fun t => (z t).1.1 - t) 0 J r := by
    intro r hr
    have d : HasDerivWithinAt (fun t => (z t).1.1) 1 J r :=
      ((ContinuousLinearMap.fst ℝ ℝ E).comp
        (ContinuousLinearMap.fst ℝ (ℝ × E) P)).hasFDerivAt.comp_hasDerivWithinAt r (hd r hr)
    simpa only [sub_self, Pi.sub_def, id_eq] using d.sub (hasDerivWithinAt_id r J)
  have dp : ∀ r ∈ J, HasDerivWithinAt (fun t => (z t).2) 0 J r :=
    fun r hr => (ContinuousLinearMap.snd ℝ (ℝ × E) P).hasFDerivAt.comp_hasDerivWithinAt r (hd r hr)
  exact ⟨sub_eq_iff_eq_add.mp (by simpa [he] using fixed hi.1 h0 dt hh),
    by simpa [he] using fixed hi.1 h0 dp hh⟩

theorem recover_ivp (hz : ClassicalIVP (univ ×ˢ U) (autonomous f) J z 0 ((s, ξ), p)) :
    ClassicalIVP (DomainSlice U p) (FieldSlice f p) (absolute s J) (recover s z) s ξ := by
  have hm : MapsTo (fun t => t - s) (absolute s J) J := fun _ h => h
  have ht : ContinuousOn (fun t => t - s) (absolute s J) :=
    (continuous_id.sub continuous_const).continuousOn
  have he : ∀ t ∈ absolute s J, z (t - s) = ((t, recover s z t), p) := by
    intro t ht'
    obtain ⟨ha, hb⟩ := coordinates hz (hm ht')
    exact Prod.ext (Prod.ext (by simpa using ha) rfl) hb
  obtain ⟨⟨hi, hg, hc, hv, hd⟩, h0, hinit⟩ := hz
  refine ⟨⟨absolute_interval hi s, ?_, hc.fst.snd.comp ht hm, ?_, ?_⟩,
    by simpa [absolute], by simp [recover, hinit]⟩
  · intro t ht'
    change ((t, recover s z t), p) ∈ U
    rw [← he t ht']
    exact (hg _ (hm ht')).2
  · apply (hv.fst.snd.comp ht hm).congr
    intro t ht'
    simp only [Function.comp_apply, he t ht', autonomous, FieldSlice]
  · intro t ht'
    have d : HasDerivWithinAt (fun r => (z r).1.2)
        (autonomous f (t - s) (z (t - s))).1.2 J (t - s) :=
      ((ContinuousLinearMap.snd ℝ ℝ E).comp
        (ContinuousLinearMap.fst ℝ (ℝ × E) P)).hasFDerivAt.comp_hasDerivWithinAt _ (hd _ (hm ht'))
    have dt : HasDerivWithinAt (fun r => r - s) 1 (absolute s J) t :=
      (hasDerivWithinAt_id t _).sub_const s
    have dx := d.scomp t dt hm
    rw [one_smul, he t ht'] at dx
    exact dx

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
theorem augment_extends (s : ℝ) (p : P) (I : Set ℝ) (x : ℝ → E) (K : Set ℝ) (y : ℝ → E) :
    ExtendsCurve I x K y ↔
      ExtendsCurve (elapsed s I) (augment s p x) (elapsed s K) (augment s p y) := by
  constructor
  · rintro ⟨h, e⟩
    refine ⟨fun _ ht => h ht, ?_⟩
    intro t ht
    simp only [augment, e (show s + t ∈ I from ht)]
  · rintro ⟨h, e⟩
    have hm : ∀ t ∈ I, t - s ∈ elapsed s I := by simp [elapsed]
    exact ⟨fun t ht => by simpa [elapsed] using h (hm t ht),
      fun t ht => by simpa [augment] using e (hm t ht)⟩

theorem correspondence : Correspondence.{u,v} := by
  intro E P _ _ _ _ _ _ U f s ξ p
  refine ⟨?_, ?_, augment_extends s p, ?_⟩
  · intro I x hx
    exact ⟨augment_ivp hx, by ext; simp [absolute, elapsed],
      fun t _ => by simp [recover, augment]⟩
  · intro J z hz
    refine ⟨recover_ivp hz, by ext; simp [absolute, elapsed], ?_⟩
    intro h hh
    have hj : h ∈ J := by simpa [absolute, elapsed] using hh
    obtain ⟨ha, hb⟩ := coordinates hz hj
    exact Prod.ext (Prod.ext ha.symm (by simp [augment, recover])) hb.symm
  · intro J z L w hz hw
    constructor
    · rintro ⟨h, e⟩
      exact ⟨fun _ ht => h ht, fun t ht =>
        congrArg (fun q : (ℝ × E) × P => q.1.2) (e (show t - s ∈ J from ht))⟩
    · rintro ⟨h, e⟩
      have hm : ∀ r ∈ J, s + r ∈ absolute s J := by simp [absolute]
      have hs : J ⊆ L := fun r hr => by simpa [absolute] using h (hm r hr)
      refine ⟨hs, ?_⟩
      intro r hr
      obtain ⟨ha, hb⟩ := coordinates hz hr
      obtain ⟨hc, hd⟩ := coordinates hw (hs hr)
      exact Prod.ext (Prod.ext (hc.trans ha.symm)
        (by simpa [recover] using e (hm r hr))) (hd.trans hb.symm)

end FourVolumes.EQ02.Clock
