import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MiddleGluing
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MiddleGluingUniformStep
import Batteries.Tactic.OpenPrivate

open Filter

namespace LocalUniformity.MiddleGluing

open BchSpec MiddleGluingSpec MiddleGluingLocalStepSpec MiddleGluingUniformStepSpec

universe u v

private structure GridFactors {k : ℕ} (M : Model.{u,v} k) where
  labels : Finset ℕ
  core : ℝ → M.group.G
  left : ℕ → ℝ → M.group.G
  right : ℕ → ℝ → M.group.G

private def GridFactors.Valid {k : ℕ} {M : Model.{u,v} k} (w : GridFactors M)
    (L : LieFiltration M.group k) (m : ℕ) (P H Q : ℝ) (S : Finset ℕ)
    (r : ℕ → ℕ) (b : ℕ → ℝ → M.group.G) : Prop :=
  w.labels ⊆ S ∧ P / Q ≤ (w.labels.card : ℝ) ∧
    stageRelationValue M L m H Q w.labels r w.core w.left b w.right

private theorem chooseEventually {ι : Type} {l : Filter ι} {W : ι → Type*}
    (fallback : (x : ι) → W x) {p : (x : ι) → W x → Prop}
    (h : ∀ᶠ x in l, ∃ w : W x, p x w) :
    ∃ f : (x : ι) → W x, ∀ᶠ x in l, p x (f x) := by
  classical
  let f (x : ι) : W x := if hx : ∃ w : W x, p x w then hx.choose else fallback x
  exact ⟨f, h.mono fun x hx => by simpa only [f, dite_eq_left hx] using hx.choose_spec⟩

open private height_mono from MathGenome.Internal.LocalUniformity.LocalUniformity2026.MiddleGluingUniformStep in
open private smoothMonotone denominatorMonotone from MathGenome.Internal.LocalUniformity.LocalUniformity2026.MiddleGluingLocalStep in
/-- Iterate the uniform descent while retaining subsets of the initial labels. -/
private theorem iterateStages (k j n : ℕ) (hj : 1 ≤ j)
    (c d A : ℝ) (hc : 0 < c) (hcd : c ≤ d) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} (l : Filter ι) (t h P V : ι → ℝ)
      (M : ι → Model.{u,v} k) (L : (x : ι) → LieFiltration (M x).group k)
      (S : ι → Finset ℕ) (r : ι → ℕ → ℕ) (b : (x : ι) → ℕ → ℝ → (M x).group.G),
      QuantSpec.GrowthRegime l t h P →
      (∀ᶠ x in l, c * (h x * P x ^ j) ≤ V x ∧ V x ≤ d * (h x * P x ^ j)) →
      (∀ x i, ((L x).layer i : Set (M x).group.Algebra) = (M x).manifold.lieLayer i) →
      (∀ᶠ x in l,
        ((M x).dim : ℝ) ≤ t x ^ A ∧
        (M x).basis.structureConstantsHeightAtMost (Real.exp (t x ^ A)) ∧
        (M x).middle.HeightAtMost (M x).basis.basis (Real.exp (t x ^ A))) →
      (∀ᶠ x in l, ∀ p ∈ S x, p.Prime ∧ P x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P x ∧
        1 ≤ r x p ∧ r x p ≤ p) →
      (∀ᶠ x in l, ∃ w : GridFactors (M x),
        w.Valid (L x) 1 (P x) (V x / P x) (Real.exp (t x ^ A)) (S x) (r x) (b x)) →
      ∀ᶠ x in l, ∃ w : GridFactors (M x),
        w.Valid (L x) (n + 1) (P x) (V x / P x) (Real.exp (t x ^ C)) (S x) (r x) (b x) := by
  induction n with
  | zero =>
    refine ⟨A, hA, ?_⟩
    intro ι l t h P V M L S r b hg hV hL hmodel hgrids hin
    exact hin
  | succ n ih =>
    obtain ⟨B, hB, prev⟩ := ih
    let E := max A B
    have hAE : A ≤ E := le_max_left _ _
    have hBE : B ≤ E := le_max_right _ _
    obtain ⟨C, hC, step⟩ := MiddleGluingUniformStep.uniformStep.{u,v}
      k j (n + 1) hj c d E hc hcd (hA.trans_le hAE)
    refine ⟨C, hC, ?_⟩
    intro ι l t h P V M L S r b hg hV hL hmodel hgrids hin
    have hprev := prev l t h P V M L S r b hg hV hL hmodel hgrids hin
    obtain ⟨w, hw⟩ := chooseEventually (fun x => (⟨∅, 1, 1, 1⟩ : GridFactors (M x))) hprev
    have hstepInput : ∀ᶠ x in l,
        let Q := Real.exp (t x ^ E)
        (∀ i, ((L x).layer i : Set (M x).group.Algebra) = (M x).manifold.lieLayer i) ∧
        ((M x).dim : ℝ) ≤ t x ^ E ∧
        (M x).basis.structureConstantsHeightAtMost Q ∧
        (M x).middle.HeightAtMost (M x).basis.basis Q ∧
        P x / Q ≤ ((w x).labels.card : ℝ) ∧
        (∀ p ∈ (w x).labels, p.Prime ∧ P x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P x ∧
          1 ≤ r x p ∧ r x p ≤ p) ∧
        stageRelationValue (M x) (L x) (n + 1) (V x / P x) Q
          (w x).labels (r x) (w x).core (w x).left (b x) (w x).right := by
      filter_upwards [hw, hmodel, hgrids, hg.1.eventually_ge_atTop 1, hg.2.1]
        with x hw hmodel hgrids ht hpos
      obtain ⟨hsub, hdense, hcore, hrel⟩ := hw
      obtain ⟨hdim, hbracket, hmiddle⟩ := hmodel
      have hpowA := Real.rpow_le_rpow_of_exponent_le ht hAE
      have hpowB := Real.rpow_le_rpow_of_exponent_le ht hBE
      have hqA := Real.exp_le_exp.mpr hpowA
      have hqB := Real.exp_le_exp.mpr hpowB
      have hbracket' := height_mono (M := M x) hbracket hqA
      have hmiddle' : (M x).middle.HeightAtMost (M x).basis.basis (Real.exp (t x ^ E)) := by
        intro i
        obtain ⟨W, hW, hh⟩ := hmiddle i
        refine ⟨W, hW, fun a b => ?_⟩
        obtain ⟨q, hq, hbound⟩ := hh a b
        exact ⟨q, hq, hbound.trans hqA⟩
      refine ⟨hL x, hdim.trans hpowA, hbracket', hmiddle', ?_,
        fun p hp => hgrids p (hsub hp), hcore, ?_⟩
      · exact (div_le_div_of_nonneg_left (zero_le_one.trans hpos.2.le)
          (Real.exp_pos _) hqB).trans hdense
      · intro p hp
        obtain ⟨he, hρ, hb, hsm, hrat, heq⟩ := hrel p hp
        exact ⟨he, hρ, hb, smoothMonotone (M x).basis hsm hqB,
          denominatorMonotone (M x).basis hrat hqB, heq⟩
    have hout := step l t h P V M L (fun x => (w x).labels) r (fun x => (w x).core)
      (fun x => (w x).left) b (fun x => (w x).right) hg hV hstepInput
    filter_upwards [hw, hout] with x hw hout
    obtain ⟨T, g', e', ρ', hsub, hcard, hrel⟩ := hout
    exact ⟨⟨T, g', e', ρ'⟩, hsub.trans hw.1, hcard, hrel⟩

open private lowerCentral_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word in
theorem preservingMiddle : preservingMiddleStatement.{u,v} := by
  classical
  intro k j hj c d A hc hcd hA
  obtain ⟨C, hC, descend⟩ := iterateStages.{u,v} k j k hj c d A hc hcd hA
  refine ⟨C, hC, ?_⟩
  intro ι l t h P V M S r g e b ρ hg hV hin
  have hlog (x : ι) := Bch.logarithmFiltration (M x).group k (M x).manifold.toFilteredLieGroup
  let L (x : ι) : LieFiltration (M x).group k := (hlog x).choose
  have hL (x : ι) (i : ℕ) :
      ((L x).layer i : Set (M x).group.Algebra) = (M x).manifold.lieLayer i :=
    ((hlog x).choose_spec i).1
  have hmodel : ∀ᶠ x in l,
      ((M x).dim : ℝ) ≤ t x ^ A ∧
      (M x).basis.structureConstantsHeightAtMost (Real.exp (t x ^ A)) ∧
      (M x).middle.HeightAtMost (M x).basis.basis (Real.exp (t x ^ A)) :=
    hin.mono fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩
  have hgrids : ∀ᶠ x in l, ∀ p ∈ S x, p.Prime ∧ P x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P x ∧
      1 ≤ r x p ∧ r x p ≤ p := by
    filter_upwards [hin] with x hx p hp
    obtain ⟨hprime, hlo, hhi, hres, hresp, _⟩ := hx.2.2.2.2.2 p hp
    exact ⟨hprime, hlo, hhi, hres, hresp⟩
  have hstart : ∀ᶠ x in l, ∃ w : GridFactors (M x),
      w.Valid (L x) 1 (P x) (V x / P x) (Real.exp (t x ^ A)) (S x) (r x) (b x) := by
    filter_upwards [hin] with x hx
    obtain ⟨_, _, _, had, hdense, hfac⟩ := hx
    obtain ⟨stages, _⟩ := stageSystem (M x).basis (M x).middle (L x) (hL x)
    have hfirst (f : ℝ → (M x).group.G) (hf : (M x).manifold.IsAdapted f) :
        InStage (M x).middle (L x) 1 f :=
      (stages.mem_iff 1 f).1 ((stages.first f).2 hf)
    refine ⟨⟨S x, g x, e x, ρ x⟩, Finset.Subset.refl _, hdense, hfirst _ had, ?_⟩
    intro p hp
    obtain ⟨_, _, _, _, _, hsm, hb, hrat, heq⟩ := hfac p hp
    exact ⟨hfirst _ hsm.1, hfirst _ hrat.1, hb, hsm, hrat, heq⟩
  have hlast := descend l t h P V M L S r b hg hV hL hmodel hgrids hstart
  filter_upwards [hlast] with x hx
  obtain ⟨w, hsub, hcard, hcore, hfac⟩ := hx
  obtain ⟨stages, _⟩ := stageSystem (M x).basis (M x).middle (L x) (hL x)
  have hmem (f : ℝ → (M x).group.G) (hf : InStage (M x).middle (L x) (k + 1) f) :
      f ∈ stages.group (k + 1) := (stages.mem_iff (k + 1) f).2 hf
  have hs : (M x).group.lowerCentral (k + 1) = ⊥ := lowerCentral_trivial (L x)
  refine ⟨w.labels, w.core, hsub, hcard, (stages.last _).1 (hmem _ hcore), ?_⟩
  intro p hp
  obtain ⟨he, hρ, _, hsm, hrat, heq⟩ := hfac p hp
  refine ⟨(w.left p)⁻¹, (w.right p)⁻¹,
    (stages.last _).1 ((stages.group (k + 1)).inv_mem (hmem _ he)),
    (stages.last _).1 ((stages.group (k + 1)).inv_mem (hmem _ hρ)),
    (MiddleGluingLocalStep.inverseBounds (M x).basis k hs (w.left p)).1 _ _ hsm,
    (MiddleGluingLocalStep.inverseBounds (M x).basis k hs (w.right p)).2 _ hrat, ?_⟩
  rw [heq]
  simp [mul_assoc]

end LocalUniformity.MiddleGluing
