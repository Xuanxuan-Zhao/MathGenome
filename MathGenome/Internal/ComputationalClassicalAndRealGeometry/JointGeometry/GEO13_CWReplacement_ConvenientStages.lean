import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_LoopTelescope
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement_ConvenientStages
import Mathlib.Topology.LocalAtTarget

noncomputable section

open Set Topology TopologicalSpace
open scoped unitInterval
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs

universe u

namespace JointGeometry.CWReplacement.ConvenientStages

open private compactlyGenerated_kification weakHausdorff_kification compactlyGenerated_interval_prod
  weakHausdorff_quotient weakHausdorff_prod
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

/-- Restrict the two probes to clopen subsets on which their summand indices
are fixed. These subsets are again compact Hausdorff. -/
private theorem sigma_weakHausdorff {A : ℕ → Type u} [∀ k, TopologicalSpace (A k)]
    (h : ∀ k, WeakHausdorff.{u} (A k)) : WeakHausdorff.{u} (Σ k, A k) := by
  intro K f g
  let U (ij : ℕ × ℕ) : Set K :=
    f ⁻¹' range (Sigma.mk ij.1) ∩ g ⁻¹' range (Sigma.mk ij.2)
  have hu : IsOpenCover (fun ij => (⟨U ij,
      (isOpen_range_sigmaMk.preimage f.continuous).inter
        (isOpen_range_sigmaMk.preimage g.continuous)⟩ : Opens K)) :=
    IsOpenCover.of_sets _ (by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      exact ⟨((f x).1, (g x).1), ⟨⟨(f x).2, rfl⟩, ⟨(g x).2, rfl⟩⟩⟩)
  apply hu.isClosed_iff_coe_preimage.mpr
  rintro ⟨i, j⟩
  change IsClosed {x : U (i, j) | f x.val = g x.val}
  by_cases hij : i = j
  · subst j
    have hc : IsClosed (U (i, i)) :=
      (isClosed_range_sigmaMk.preimage f.continuous).inter
        (isClosed_range_sigmaMk.preimage g.continuous)
    let : CompactSpace (U (i, i)) := isCompact_iff_compactSpace.mp hc.isCompact
    let f' (x : U (i, i)) : A i := Classical.choose x.prop.1
    let g' (x : U (i, i)) : A i := Classical.choose x.prop.2
    have hf (x : U (i, i)) : Sigma.mk i (f' x) = f x.val := Classical.choose_spec x.prop.1
    have hg (x : U (i, i)) : Sigma.mk i (g' x) = g x.val := Classical.choose_spec x.prop.2
    have hcf : Continuous f' := IsEmbedding.sigmaMk.continuous_iff.mpr
      (by simpa only [Function.comp_def, hf] using f.continuous.comp continuous_subtype_val)
    have hcg : Continuous g' := IsEmbedding.sigmaMk.continuous_iff.mpr
      (by simpa only [Function.comp_def, hg] using g.continuous.comp continuous_subtype_val)
    convert h i (CompHaus.of (U (i, i))) ⟨f', hcf⟩ ⟨g', hcg⟩ using 1
    ext x
    change f x.val = g x.val ↔ f' x = g' x
    rw [← hf x, ← hg x]
    exact sigma_mk_injective.eq_iff
  · convert (isClosed_empty : IsClosed (∅ : Set (U (i, j)))) using 1
    ext x
    change (f x.val = g x.val) ↔ False
    obtain ⟨y, hy⟩ := x.prop.1
    obtain ⟨z, hz⟩ := x.prop.2
    rw [← hy, ← hz]
    exact iff_false_intro (fun e => hij (congrArg Sigma.fst e))

section Telescope

variable {Z : ℕ → BasedSpace.{u}} (a : ∀ k, BasedMap (Z k) (Z (k + 1)))

private abbrev quotientMap : CylinderSum Z → rawTelescope Z a :=
  Quot.mk (TelescopeRel Z a)

private def stripHeight (p : CylinderSum Z) : I := p.2.1

private def markedPoint (p : CylinderSum Z) : CylinderSum Z :=
  ⟨p.1, p.2.1, (Z p.1).point⟩

private def acrossSeam (p : CylinderSum Z) : CylinderSum Z :=
  ⟨p.1 + 1, 0, a p.1 p.2.2⟩

private theorem continuous_stripHeight :
    Continuous (stripHeight (Z := Z)) :=
  continuous_sigma fun _ => continuous_fst

private theorem continuous_markedPoint :
    Continuous (markedPoint (Z := Z)) :=
  continuous_sigma fun k => by
    change Continuous (fun p : I × Z k => (Sigma.mk k (p.1, (Z k).point) : CylinderSum Z))
    exact continuous_sigmaMk.comp (continuous_fst.prodMk continuous_const)

private theorem continuous_acrossSeam :
    Continuous (acrossSeam a) :=
  continuous_sigma fun k => by
    change Continuous (fun p : I × Z k => (Sigma.mk (k + 1) (0, a k p.2) : CylinderSum Z))
    exact continuous_sigmaMk.comp
      (continuous_const.prodMk ((a k).hom.continuous.comp continuous_snd))

private theorem quotientMap_seam (p : CylinderSum Z) (h : stripHeight p = 1) :
    quotientMap a p = quotientMap a (acrossSeam a p) := by
  rcases p with ⟨k, s, x⟩
  change s = 1 at h
  subst s
  exact rawTelescopeStrip_seam k x

private theorem quotientMap_marked (p : CylinderSum Z) :
    quotientMap a (markedPoint p) = (rawTelescope Z a).point :=
  rawTelescopeStrip_basepoint p.1 p.2.1

private theorem quotientMap_eq_basepoint (p : CylinderSum Z) :
    quotientMap a p = (rawTelescope Z a).point ↔
      (p = markedPoint p ∨
        (stripHeight p = 1 ∧ acrossSeam a p = markedPoint (acrossSeam a p))) := by
  rcases p with ⟨k, s, x⟩
  change (s, x) ∈ rawTelescopeStrip a k ⁻¹' {(rawTelescope Z a).point} ↔ _
  rw [rawTelescopeStrip_preimage_basepoint]
  simp [markedPoint, stripHeight, acrossSeam]

/-- Equal images arise from the collapsed marked ray, identical representatives,
or moving one or both top faces across their seam. -/
private theorem quotientMap_eq (p r : CylinderSum Z) :
    quotientMap a p = quotientMap a r ↔
      (quotientMap a p = (rawTelescope Z a).point ∧
        quotientMap a r = (rawTelescope Z a).point) ∨
      p = r ∨
      (stripHeight p = 1 ∧ acrossSeam a p = r) ∨
      (stripHeight r = 1 ∧ p = acrossSeam a r) ∨
      (stripHeight p = 1 ∧ stripHeight r = 1 ∧ acrossSeam a p = acrossSeam a r) := by
  classical
  refine ⟨?_, ?_⟩
  · intro e
    by_cases h : quotientMap a p = (rawTelescope Z a).point
    · exact Or.inl ⟨h, e.symm.trans h⟩
    have hr : quotientMap a r ≠ (rawTelescope Z a).point := fun hz => h (e.trans hz)
    let normalize (v : CylinderSum Z) :=
      if stripHeight v = 1 then acrossSeam a v else v
    have hn (v : CylinderSum Z) (hv : quotientMap a v ≠ (rawTelescope Z a).point) :
        telescopeRepresentative (quotientMap a v) = some (normalize v) := by
      rcases v with ⟨k, s, x⟩
      change LoopTelescopeModel.stripRepresentative a ⟨k, s, x⟩ = _
      by_cases hs : s = 1
      · have hx : a k x ≠ (Z (k + 1)).point := by
          intro eq
          apply hv
          exact (quotientMap_eq_basepoint a ⟨k, s, x⟩).2
            (Or.inr ⟨hs, by simp [acrossSeam, markedPoint, eq]⟩)
        simp [LoopTelescopeModel.stripRepresentative, LoopTelescopeModel.nonbaseRepresentative,
          normalize, stripHeight, acrossSeam, hs, hx]
      · have hx : x ≠ (Z k).point := by
          intro eq
          apply hv
          exact (quotientMap_eq_basepoint a ⟨k, s, x⟩).2
            (Or.inl (by simp [markedPoint, eq]))
        simp [LoopTelescopeModel.stripRepresentative, LoopTelescopeModel.nonbaseRepresentative,
          normalize, stripHeight, hs, hx]
    have en : normalize p = normalize r :=
      Option.some.inj ((hn p h).symm.trans ((congrArg telescopeRepresentative e).trans (hn r hr)))
    right
    by_cases hp : stripHeight p = 1 <;> by_cases hq : stripHeight r = 1
    · exact Or.inr (Or.inr (Or.inr ⟨hp, hq, by simpa [normalize, hp, hq] using en⟩))
    · exact Or.inr (Or.inl ⟨hp, by simpa [normalize, hp, hq] using en⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hq, by simpa [normalize, hp, hq] using en⟩))
    · exact Or.inl (by simpa [normalize, hp, hq] using en)
  · rintro (⟨hp, hr⟩ | e | ⟨hp, e⟩ | ⟨hr, e⟩ | ⟨hp, hr, e⟩)
    · exact hp.trans hr.symm
    · exact congrArg (quotientMap a) e
    · exact (quotientMap_seam a p hp).trans (congrArg (quotientMap a) e)
    · exact (congrArg (quotientMap a) e).trans (quotientMap_seam a r hr).symm
    · exact (quotientMap_seam a p hp).trans
        ((congrArg (quotientMap a) e).trans (quotientMap_seam a r hr).symm)

private theorem quotientMap_equalizer (h : WeakHausdorff.{u} (CylinderSum Z))
    (K : CompHaus.{u}) (f g : C(K, CylinderSum Z)) :
    IsClosed {x | quotientMap a (f x) = quotientMap a (g x)} := by
  let seam (v : C(K, CylinderSum Z)) : C(K, CylinderSum Z) :=
    ⟨_, (continuous_acrossSeam a).comp v.continuous⟩
  let mark (v : C(K, CylinderSum Z)) : C(K, CylinderSum Z) :=
    ⟨_, continuous_markedPoint.comp v.continuous⟩
  have ht (v : C(K, CylinderSum Z)) : IsClosed {x | stripHeight (v x) = 1} :=
    isClosed_eq (continuous_stripHeight.comp v.continuous) continuous_const
  have hb (v : C(K, CylinderSum Z)) :
      IsClosed {x | quotientMap a (v x) = (rawTelescope Z a).point} := by
    convert (h K v (mark v)).union ((ht v).inter (h K (seam v) (mark (seam v)))) using 1
    ext x
    exact quotientMap_eq_basepoint a (v x)
  convert ((hb f).inter (hb g)).union ((h K f g).union
    (((ht f).inter (h K (seam f) g)).union (((ht g).inter (h K f (seam g))).union
      ((ht f).inter ((ht g).inter (h K (seam f) (seam g))))))) using 1
  ext x
  exact quotientMap_eq a (f x) (g x)

private theorem rawTelescope_weakHausdorff
    (hc : ∀ k, UCompactlyGeneratedSpace.{u} (Z k))
    (hw : ∀ k, WeakHausdorff.{u} (Z k)) :
    WeakHausdorff.{u} (rawTelescope Z a) := by
  let : ∀ k, UCompactlyGeneratedSpace.{u} (I × Z k) := fun k => by
    let := hc k
    exact compactlyGenerated_interval_prod
  let : UCompactlyGeneratedSpace.{u} (CylinderSum Z) := inferInstance
  exact weakHausdorff_quotient (isQuotientMap_quot_mk (r := TelescopeRel Z a))
    (quotientMap_equalizer a (sigma_weakHausdorff fun k =>
      weakHausdorff_prod weakHausdorff_of_t2 (hw k)))

end Telescope

section Evaluation

/-- Index of the original stage at the end of the iterated loop coordinates. -/
private def diagonalIndex (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => diagonalIndex (n + 1) k

private def evaluateLoop (X : BasedSpace.{u}) (t : I) : BasedMap (loops X) X where
  hom := ⟨fun p => asPath p t, by
    change Continuous (fun p : Path X.point X.point => p.toContinuousMap t)
    exact (continuous_eval_const t).comp continuous_induced_dom⟩
  point_eq := rfl

private def nextTimes (t : ℕ → I) : ℕ → I := fun i => t (i + 1)

private def towerEvaluation (E : Spectrum.{u}) (t : ℕ → I) (n : ℕ) :
    (k : ℕ) → BasedMap (towerStages E n k) (E.stage (diagonalIndex n k))
  | 0 => BasedMap.id _
  | k + 1 => (towerEvaluation E (nextTimes t) (n + 1) k).comp (evaluateLoop _ (t 0))

private def evaluatedStep (E : Spectrum.{u}) (t : ℕ → I) (n : ℕ) :
    (k : ℕ) → BasedMap (E.stage (diagonalIndex n k)) (E.stage (diagonalIndex n (k + 1)))
  | 0 => (evaluateLoop _ (t 0)).comp (adjoint (E.structureMap n))
  | k + 1 => evaluatedStep E (nextTimes t) (n + 1) k

private theorem towerEvaluation_step (E : Spectrum.{u}) (t : ℕ → I) (n k : ℕ)
    (x : towerStages E n k) :
    towerEvaluation E t n (k + 1) (towerStep E n k x) =
      evaluatedStep E t n k (towerEvaluation E t n k x) := by
  induction k generalizing n t with
  | zero => rfl
  | succ k ih =>
    exact ih (nextTimes t) (n + 1) (asPath x (t 0))

private theorem towerEvaluation_separates (E : Spectrum.{u}) (n k : ℕ)
    (x y : towerStages E n k)
    (h : ∀ t, towerEvaluation E t n k x = towerEvaluation E t n k y) : x = y := by
  induction k generalizing n with
  | zero => exact h (fun _ => 0)
  | succ k ih =>
    apply loop_ext
    intro s
    apply ih (n + 1)
    intro t
    exact h (fun i => Nat.casesOn i s t)

private def telescopeEvaluation (E : Spectrum.{u}) (n : ℕ) (t : ℕ → I) :
    BasedMap (omegaRawStage E n)
      (rawTelescope (fun k => E.stage (diagonalIndex n k)) (evaluatedStep E t n)) :=
  rawTelescopeMap (towerEvaluation E t n) (towerEvaluation_step E t n)

private theorem representative_strip {Z : ℕ → BasedSpace.{u}}
    (a : ∀ k, BasedMap (Z k) (Z (k + 1))) (k : ℕ) (s : I) (x : Z k) (hs : s ≠ 1) :
    telescopeRepresentative (rawTelescopeStrip a k (s, x)) =
      LoopTelescopeModel.nonbaseRepresentative k s x := by
  change LoopTelescopeModel.stripRepresentative a ⟨k, s, x⟩ = _
  simp [LoopTelescopeModel.stripRepresentative, hs]

private theorem telescopeRepresentative_basepoint {Z : ℕ → BasedSpace.{u}}
    (a : ∀ k, BasedMap (Z k) (Z (k + 1))) :
    telescopeRepresentative (rawTelescope Z a).point = none := by
  change LoopTelescopeModel.stripRepresentative a ⟨0, 0, (Z 0).point⟩ = none
  simp [LoopTelescopeModel.stripRepresentative, LoopTelescopeModel.nonbaseRepresentative,
    zero_ne_one]

private theorem telescopeEvaluation_separates (E : Spectrum.{u}) (n : ℕ)
    (p q : omegaRawStage E n)
    (h : ∀ t, telescopeEvaluation E n t p = telescopeEvaluation E n t q) : p = q := by
  classical
  have detect {k : ℕ} {x : towerStages E n k} (hx : x ≠ (towerStages E n k).point) :
      ∃ t, towerEvaluation E t n k x ≠ (E.stage (diagonalIndex n k)).point := by
    by_contra! he
    apply hx
    apply towerEvaluation_separates E n k
    intro t
    exact (he t).trans (towerEvaluation E t n k).point_eq.symm
  rcases telescopeRepresentative_cases p with hp | ⟨k, s, x, hs, hx, hp⟩
  · have ep : p = (omegaRawStage E n).point := by
      rw [← from_telescopeRepresentative p, hp]
      rfl
    rcases telescopeRepresentative_cases q with hq | ⟨j, r, y, hr, hy, hq⟩
    · rw [ep, ← from_telescopeRepresentative q, hq]
      rfl
    · have eq : q = rawTelescopeStrip (towerStep E n) j (r, y) := by
        rw [← from_telescopeRepresentative q, hq]
        rfl
      obtain ⟨t, ht⟩ := detect hy
      have e := congrArg telescopeRepresentative (h t)
      rw [ep, eq, BasedMap.point_eq] at e
      change telescopeRepresentative (rawTelescope _ _).point =
        telescopeRepresentative (rawTelescopeStrip (evaluatedStep E t n) j
          (r, towerEvaluation E t n j y)) at e
      simp [telescopeRepresentative_basepoint, representative_strip, hr,
        LoopTelescopeModel.nonbaseRepresentative, ht] at e
  · have ep : p = rawTelescopeStrip (towerStep E n) k (s, x) := by
      rw [← from_telescopeRepresentative p, hp]
      rfl
    rcases telescopeRepresentative_cases q with hq | ⟨j, r, y, hr, hy, hq⟩
    · have eq : q = (omegaRawStage E n).point := by
        rw [← from_telescopeRepresentative q, hq]
        rfl
      obtain ⟨t, ht⟩ := detect hx
      have e := congrArg telescopeRepresentative (h t)
      rw [ep, eq, BasedMap.point_eq] at e
      change telescopeRepresentative (rawTelescopeStrip (evaluatedStep E t n) k
        (s, towerEvaluation E t n k x)) = telescopeRepresentative (rawTelescope _ _).point at e
      simp [telescopeRepresentative_basepoint, representative_strip, hs,
        LoopTelescopeModel.nonbaseRepresentative, ht] at e
    · have eq : q = rawTelescopeStrip (towerStep E n) j (r, y) := by
        rw [← from_telescopeRepresentative q, hq]
        rfl
      have ev (t : ℕ → I) :
          @LoopTelescopeModel.nonbaseRepresentative (fun l => E.stage (diagonalIndex n l)) k s (towerEvaluation E t n k x) =
          @LoopTelescopeModel.nonbaseRepresentative (fun l => E.stage (diagonalIndex n l)) j r (towerEvaluation E t n j y) := by
        have e := congrArg telescopeRepresentative (h t)
        rw [ep, eq] at e
        change telescopeRepresentative (rawTelescopeStrip (evaluatedStep E t n) k
          (s, towerEvaluation E t n k x)) = telescopeRepresentative
            (rawTelescopeStrip (evaluatedStep E t n) j (r, towerEvaluation E t n j y)) at e
        rwa [representative_strip _ _ _ _ hs, representative_strip _ _ _ _ hr] at e
      have stripInjective : Function.Injective
          (fun p : I × E.stage (diagonalIndex n k) =>
            (⟨k, p⟩ : CylinderSum (fun l => E.stage (diagonalIndex n l)))) :=
        @sigma_mk_injective ℕ (fun l => I × E.stage (diagonalIndex n l)) k
      obtain ⟨t, ht⟩ := detect hx
      have ev₀ := ev t
      rw [LoopTelescopeModel.nonbaseRepresentative, ite_eq_right ht,
        LoopTelescopeModel.nonbaseRepresentative] at ev₀
      split at ev₀
      · contradiction
      · have hkj : k = j := congrArg Sigma.fst (Option.some.inj ev₀)
        subst j
        have epair : (s, towerEvaluation E t n k x) = (r, towerEvaluation E t n k y) :=
          stripInjective (Option.some.inj ev₀)
        have hsr : s = r := congrArg Prod.fst epair
        subst r
        have hxy : x = y := by
          apply towerEvaluation_separates E n k
          intro t'
          have e := ev t'
          unfold LoopTelescopeModel.nonbaseRepresentative at e
          split at e <;> split at e
          · rename_i hx' hy'
            exact hx'.trans hy'.symm
          · contradiction
          · contradiction
          · have epair :
                (s, towerEvaluation E t' n k x) = (s, towerEvaluation E t' n k y) :=
              stripInjective (Option.some.inj e)
            exact congrArg Prod.snd epair
        rw [ep, eq, hxy]

end Evaluation

/-- Joint evaluation in the original stages tests equality in the frozen
reduced loop telescope. Each evaluation lands in a quotient of a compactly
generated disjoint union of cylinders. -/
theorem telescopeStages_isCGWH (E : ConvenientSpectrum.{u}) (n : ℕ) :
    IsCGWH (omegaStage E.obj n) := by
  have hw : WeakHausdorff.{u} (omegaRawStage E.obj n) := by
    intro K f g
    have hc (t : ℕ → I) : IsClosed
        {x | telescopeEvaluation E.obj n t (f x) = telescopeEvaluation E.obj n t (g x)} :=
      rawTelescope_weakHausdorff (evaluatedStep E.obj t n)
        (fun k => (E.property (diagonalIndex n k)).1)
        (fun k => (E.property (diagonalIndex n k)).2) K
        ((telescopeEvaluation E.obj n t).hom.comp f)
        ((telescopeEvaluation E.obj n t).hom.comp g)
    convert isClosed_iInter hc using 1
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun e t => congrArg (telescopeEvaluation E.obj n t) e,
      telescopeEvaluation_separates E.obj n (f x) (g x)⟩
  exact ⟨@compactlyGenerated_kification (omegaRawStage E.obj n) _,
    @weakHausdorff_kification (omegaRawStage E.obj n) _ hw⟩

end JointGeometry.CWReplacement.ConvenientStages
