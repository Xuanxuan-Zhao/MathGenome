import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L251
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LOrder
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMovingDisks
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LOrder
noncomputable section

open Filter Set Function Topology
open scoped ENNReal

namespace YeChenExp

open Specs.YeChenExp
open L251 LOrder LMovingDisks LCompetition LEntries LRowData LRecordChart LMarkedBranches
open CAnnulusDef CReturnDef Limits Scales

open private height_cells sliceHeight_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem embeddedSection_sides {H L R : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    (hH : 0 < H) (hemb : IsEmbedding (annulusCylinderMap Φ L R)) {X : ℝ}
    (hX : X ∈ Icc L R) :
    ∃ U, Jordan.JordanBoundarySides (annulusCrossSection Φ X) (annulusInnerDisk Φ X) U := by
  let e : AddCircle (1 : ℝ) ≃ₜ AddCircle H :=
    AddCircle.homeomorphAddCircle 1 H one_ne_zero hH.ne'
  let curve : C(JordanSides.ParameterCircle, ℂ) :=
    ⟨fun y => Φ X (e y), hemb.continuous.comp
      ((continuous_const (y := (⟨X, hX⟩ : Icc L R))).prodMk e.continuous)⟩
  have hi : Injective curve := fun y z he =>
    e.injective (congrArg Prod.snd (hemb.injective
      (show annulusCylinderMap Φ L R (⟨X, hX⟩, e y) =
        annulusCylinderMap Φ L R (⟨X, hX⟩, e z) from he)))
  obtain ⟨D, U, hs⟩ := jordanBoundarySides_exists curve hi
  have hr : range curve = annulusCrossSection Φ X := by
    change range (Φ X ∘ e) = range (Φ X)
    rw [range_comp, e.surjective.range_eq, image_univ]
  rw [hr] at hs
  have hD : D ⊆ (annulusCrossSection Φ X)ᶜ := fun _ hz => hs.union_eq ▸ Or.inl hz
  have hU : U ⊆ (annulusCrossSection Φ X)ᶜ := fun _ hz => hs.union_eq ▸ Or.inr hz
  have hcomp {z} (hz : z ∈ D) : connectedComponentIn (annulusCrossSection Φ X)ᶜ z ⊆ D := by
    have hu : connectedComponentIn (annulusCrossSection Φ X)ᶜ z ⊆ D ∪ U := by
      rw [hs.union_eq]
      exact connectedComponentIn_subset _ _
    rcases isPreconnected_connectedComponentIn.subset_or_subset
        hs.open_inside hs.open_outside hs.disjoint hu with h | h
    · exact h
    · exact (disjoint_left.mp hs.disjoint hz (h (mem_connectedComponentIn (hD hz)))).elim
  have he : annulusInnerDisk Φ X = D := by
    ext z
    constructor
    · intro hz
      rcases (hs.union_eq.symm ▸ hz.1 : z ∈ D ∪ U) with hz' | hz'
      · exact hz'
      · exact (hs.unbounded_outside (hz.2.subset
          (hs.connected_outside.isPreconnected.subset_connectedComponentIn hz' hU))).elim
    · exact fun hz => ⟨hD hz, hs.bounded_inside.subset (hcomp hz)⟩
  exact ⟨U, he.symm ▸ hs⟩

private theorem openEmbeddedCylinder {H L R : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    (hH : 0 < H) (hemb : IsEmbedding (annulusCylinderMap Φ L R)) :
    IsOpenMap (fun z : Ioo L R × AddCircle H => Φ z.1.val z.2) := by
  let : Fact (0 < H) := ⟨hH⟩
  let g : Ioo L R × AddCircle H → ℂ := fun z => Φ z.1.val z.2
  have hg : Continuous g := hemb.continuous.comp
    ((continuous_subtype_val.subtype_mk (fun x : Ioo L R => Ioo_subset_Icc_self x.property)).prodMap
      continuous_id)
  have hgi : Injective g := by
    intro x y he
    have h := hemb.injective (show
      annulusCylinderMap Φ L R (⟨x.1.val, Ioo_subset_Icc_self x.1.property⟩, x.2) =
      annulusCylinderMap Φ L R (⟨y.1.val, Ioo_subset_Icc_self y.1.property⟩, y.2) from he)
    exact Prod.ext (Subtype.ext (congrArg (fun z => z.1.val) h)) (congrArg (fun z : Icc L R × AddCircle H => z.2) h)
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨x,y⟩, hxy, rfl⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  let Q := Ioo (t - H/2) (t + H/2)
  let K := Complex.re ⁻¹' Ioo L R ∩ Complex.im ⁻¹' Q
  have hK : IsOpen K := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)
  let a : K → Ioo L R × AddCircle H := fun z => (⟨z.1.re,z.2.1⟩, (z.1.im : AddCircle H))
  have ha : Continuous a := (Complex.continuous_re.comp continuous_subtype_val).subtype_mk
    (fun z : K => z.2.1) |>.prodMk ((AddCircle.continuous_mk' H).comp
      (Complex.continuous_im.comp continuous_subtype_val))
  have hai : Injective a := by
    intro z w hz
    have hr := congrArg (fun q : Ioo L R × AddCircle H => q.1.val) hz
    have hi := congrArg Prod.snd hz
    change (z.1.im : AddCircle H) = (w.1.im : AddCircle H) at hi
    have sub : Q ⊆ Ico (t - H/2) (t - H/2 + H) := fun _ hz => ⟨hz.1.le, by linarith [hz.2]⟩
    exact Subtype.ext (Complex.ext hr
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (sub z.2.2) (sub w.2.2)).mp hi))
  let e := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toHomeomorph
  let K' := e.symm ⁻¹' K
  let d : K' ≃ₜ K := e.symm.sets rfl
  have hd : IsOpen K' := hK.preimage e.symm.continuous
  have ho := (P202.InvarianceDomain.invarianceDomain 2 (by decide) K' hd
    (e ∘ g ∘ a ∘ d) (e.continuous.comp (hg.comp (ha.comp d.continuous)))
    (e.injective.comp (hgi.comp (hai.comp d.injective)))).1
  have hgo : IsOpenMap (g ∘ a) := by
    have h := e.symm.isOpenMap.comp (ho.comp d.symm.isOpenMap)
    convert h using 1
    ext z
    simp
  have hn := (hgo (a ⁻¹' S) (hS.preimage ha))
  have hz : (⟨x.val,t⟩ : ℂ) ∈ K :=
    ⟨x.property, by constructor <;> dsimp <;> linarith⟩
  apply mem_of_superset (hn.mem_nhds (mem_image_of_mem _ (show (⟨_, hz⟩ : K) ∈ a ⁻¹' S from hxy)))
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨a u, hu, rfl⟩

private theorem embeddedAnnulus_band {H L R X : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    (hH : 0 < H) (hL : L < -1) (hX : -1 < X) (hR : X < R)
    (hemb : IsEmbedding (annulusCylinderMap Φ L R))
    (horder : IsAnnulusInwardSign L R (annulusInnerDisk Φ) 1) {z : ℂ}
    (hz : z ∈ annulusInnerDisk Φ (-1)) (hn : z ∉ annulusInnerDisk Φ X) :
    ∃ Y ∈ Icc (-1 : ℝ) X, ∃ v, Φ Y v = z := by
  classical
  let D := annulusInnerDisk Φ
  let A := range (annulusCylinderMap Φ (-1) X)
  let K := A ∪ closure (D X)
  have hs (Y : ℝ) (hY : Y ∈ Icc L R) :
      ∃ U, Jordan.JordanBoundarySides (annulusCrossSection Φ Y) (D Y) U :=
    embeddedSection_sides hH hemb hY
  have hm₀ : (-1 : ℝ) ∈ Icc L R := ⟨hL.le, by linarith⟩
  have hmX : X ∈ Icc L R := ⟨by linarith, hR.le⟩
  obtain ⟨_, hs₀⟩ := hs (-1) hm₀
  obtain ⟨_, hsX⟩ := hs X hmX
  have hscl {Y} (hY : Y ∈ Icc L R) (v) : Φ Y v ∈ closure (D Y) := by
    obtain ⟨_, h⟩ := hs Y hY
    exact frontier_subset_closure (h.frontier_inside.symm ▸ mem_range_self v)
  have hcont : Continuous (annulusCylinderMap Φ (-1) X) :=
    hemb.continuous.comp
      ((continuous_subtype_val.subtype_mk
        (fun y : Icc (-1 : ℝ) X => Icc_subset_Icc hL.le hR.le y.property)).prodMap continuous_id)
  let : Fact (0 < H) := ⟨hH⟩
  let : CompactSpace (Icc (-1 : ℝ) X) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hK : IsClosed K := (isCompact_range hcont).isClosed.union isClosed_closure
  have ho := openEmbeddedCylinder hH hemb
  have hstrip : IsOpen (range (fun y : Ioo (-1 : ℝ) R × AddCircle H => Φ y.1.val y.2)) := by
    have he : range (fun y : Ioo (-1 : ℝ) R × AddCircle H => Φ y.1.val y.2) =
        (fun y : Ioo L R × AddCircle H => Φ y.1.val y.2) '' {y | -1 < y.1.val} := by
      ext w
      constructor
      · rintro ⟨⟨y,v⟩,rfl⟩
        exact ⟨(⟨y.val, hL.trans y.property.1,y.property.2⟩,v),y.property.1,rfl⟩
      · rintro ⟨⟨y,v⟩,hy,rfl⟩
        exact ⟨(⟨y.val,hy,y.property.2⟩,v),rfl⟩
    rw [he]
    exact ho _ (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst))
  have hsub : range (fun y : Ioo (-1 : ℝ) R × AddCircle H => Φ y.1.val y.2) ⊆ K := by
    rintro _ ⟨⟨y,v⟩,rfl⟩
    by_cases hy : y.val ≤ X
    · exact Or.inl ⟨(⟨y.val,y.property.1.le,hy⟩,v),rfl⟩
    · have hm : y.val ∈ Icc L R := ⟨(hL.trans y.property.1).le,y.property.2.le⟩
      exact Or.inr (subset_closure (horder.2 X hmX y.val hm (by simp; linarith) (hscl hm v)))
  have hi : D (-1) ∩ K ⊆ interior K := by
    rintro w ⟨hw,hwA | hwD⟩
    · obtain ⟨⟨Y,v⟩,rfl⟩ := hwA
      have hY : -1 < Y.val := by
        refine Y.property.1.lt_of_ne ?_
        intro he
        have hmem : Φ (-1) v ∈ D (-1) := by
          change Φ Y.val v ∈ D (-1) at hw
          rwa [← he] at hw
        exact hmem.1 (mem_range_self v)
      exact interior_maximal hsub hstrip ⟨(⟨Y.val,hY,Y.property.2.trans_lt hR⟩,v),rfl⟩
    · rw [closure_eq_self_union_frontier, hsX.frontier_inside] at hwD
      rcases hwD with hwD | ⟨v,rfl⟩
      · exact interior_maximal (fun _ h => Or.inr (subset_closure h)) hsX.open_inside hwD
      · exact interior_maximal hsub hstrip ⟨(⟨X,hX,hR⟩,v),rfl⟩
  have hcover : D (-1) ⊆ interior K ∪ Kᶜ := fun w hw =>
    if hwK : w ∈ K then Or.inl (hi ⟨hw,hwK⟩) else Or.inr hwK
  rcases hs₀.connected_inside.isPreconnected.subset_or_subset isOpen_interior hK.isOpen_compl
      (disjoint_left.mpr fun _ h hn => hn (interior_subset h)) hcover with h | h
  · rcases interior_subset (h hz) with hzA | hzD
    · obtain ⟨⟨Y,v⟩, he⟩ := hzA
      exact ⟨Y.val,Y.property,v,he⟩
    · rw [closure_eq_self_union_frontier, hsX.frontier_inside] at hzD
      obtain ⟨v,hv⟩ := hzD.resolve_left hn
      exact ⟨X,⟨hX.le,le_rfl⟩,v,hv⟩
  · obtain ⟨w,hw⟩ := hsX.connected_inside.nonempty
    exact (h (horder.2 (-1) hm₀ X hmX (by simp; linarith) (subset_closure hw))
      (Or.inr (subset_closure hw))).elim

private theorem translated_real_bound {Z Y : ℂ} {t e : ℝ}
    (h : ‖Y - (Z + (t : ℂ) * Complex.I)‖ ≤ e) :
    |Y.re - Z.re| ≤ e ∧ ‖Y‖ ≤ ‖Z‖ + |t| + e := by
  constructor
  · exact (by simpa using (Complex.abs_re_le_norm (Y - (Z + (t : ℂ) * Complex.I))).trans h)
  · calc
      ‖Y‖ ≤ ‖Y - (Z + (t : ℂ) * Complex.I)‖ + ‖Z + (t : ℂ) * Complex.I‖ := by
        simpa using norm_add_le (Y - (Z + (t : ℂ) * Complex.I)) (Z + (t : ℂ) * Complex.I)
      _ ≤ _ := by
        have hh := norm_add_le Z ((t : ℂ) * Complex.I)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at hh
        linarith

private theorem radial_real_bound {α s e M : ℝ} {w Z : ℂ}
    (hα : 0 < α) (hs : 0 < s) (hw : ‖w‖ = α)
    (heα : s * e ≤ α) (hZ : ‖Z‖ ≤ M)
    (hsmall : 2 * α * e + s * M^2 ≤ 2 * α * (1 / 4))
    (hlow : α - s * e ≤ ‖w + (s : ℂ) * (w / (α : ℂ)) * Z‖) :
    -(1 / 4 : ℝ) ≤ Z.re := by
  have ha : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hfact : w + (s : ℂ) * (w / (α : ℂ)) * Z =
      (w / (α : ℂ)) * ((α : ℂ) + (s : ℂ) * Z) := by field_simp
  rw [hfact, norm_mul, norm_div, Complex.norm_real, hw, Real.norm_of_nonneg hα.le,
    div_self hα.ne', one_mul] at hlow
  have hsq : (α - s * e)^2 ≤ ‖(α : ℂ) + (s : ℂ) * Z‖ ^ 2 := by
    gcongr
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero] at hsq
  have hsum : Z.re * Z.re + Z.im * Z.im ≤ M^2 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    gcongr
  have h0 := mul_le_mul_of_nonneg_left hsum (sq_nonneg s)
  have h1 := mul_le_mul_of_nonneg_left hsmall hs.le
  have he := sq_nonneg (s * e)
  by_contra! hn
  have hn' := mul_lt_mul_of_pos_left hn (show 0 < 2 * α * s by positivity)
  nlinarith

private theorem signed_translation {d β e : ℝ} {Z Y : ℂ}
    (hd : d = 1 ∨ d = -1) (h : ‖Y - ((d : ℂ) * Z + (β : ℂ) * Complex.I)‖ ≤ e) :
    ‖(d : ℂ) * Y - (Z + ((d * β : ℝ) : ℂ) * Complex.I)‖ ≤ e := by
  rcases hd with rfl | rfl
  · simpa using h
  · have he : ((-1 : ℝ) : ℂ) * Y - (Z + (((-1 : ℝ) * β : ℝ) : ℂ) * Complex.I) =
        -(Y - (((-1 : ℝ) : ℂ) * Z + (β : ℂ) * Complex.I)) := by push_cast; ring
    rwa [he, norm_neg]

private def OrientedRowSteps
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {h : ℕ} {Γ : Set ℂ} {m : ℕ}
    (F : CompetitionFamily c U r α E ν h Γ m) (i : Fin F.M) (n : ℕ) : Prop :=
  let C := competitionChart F i n
  let f := Exp.f c
  let T := F.T i n
  0 < F.p i n ∧ F.p i n < T ∧
  (∀ Z : ℂ, ‖Z‖ ≤ (h : ℝ) → ∃ Y : ℂ,
    (f^[T]) (C Z) = C Y ∧
    |Y.re - Z.re| ≤ 1 / (h : ℝ) ∧ ‖Y‖ ≤ ‖Z‖ + 1 + 1 / (h : ℝ)) ∧
  ∀ (Z x : ℂ) (q : ℕ), ‖Z‖ ≤ (h : ℝ) → x ∈ E →
    (∀ j ≤ q, α * r n / 2 ≤ ‖(f^[j]) x‖) → (f^[q]) x = C Z →
    T ≤ q ∧ ∃ Y : ℂ, (f^[q-T]) x = C Y ∧
      |Y.re - Z.re| ≤ 1 / (h : ℝ) ∧ ‖Y‖ ≤ ‖Z‖ + 1 + 1 / (h : ℝ)

private theorem orientedRowSteps
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {h : ℕ} {Γ : Set ℂ} {m : ℕ}
    (F : CompetitionFamily c U r α E ν h Γ m) (i : Fin F.M) :
    ∀ᶠ n in freeFilter U, OrientedRowSteps F i n := by
  obtain ⟨hh, hr, _, hα, hw, hs, hξ, hβ, _, _, hrow⟩ := F.row i
  let d : ℝ := if F.ξ i = F.w i / (α : ℂ) then 1 else -1
  have hd : d = 1 ∨ d = -1 := by dsimp [d]; split <;> simp
  have hdir : F.ξ i = (d : ℂ) * (F.w i / (α : ℂ)) := by
    dsimp [d]
    split
    · rename_i he
      simpa using he
    · rename_i he
      simpa using hξ.resolve_left he
  have hdabs : |d| = 1 := by rcases hd with he | he <;> simp [he]
  have hwne : F.w i ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hα)
  have hξne : F.ξ i ≠ 0 := by
    rw [hdir]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by rcases hd with he | he <;> simp [he]))
      (div_ne_zero hwne (Complex.ofReal_ne_zero.mpr hα.ne'))
  filter_upwards [hrow] with n hn
  unfold OrientedRowSteps
  rcases hn with ⟨hp, hpT, _, _, _, _, _, htest⟩
  let C₀ := recordChart (r n) (F.s i) (F.w i) (F.ξ i)
  let I₀ := recordChartInv (r n) (F.s i) (F.w i) (F.ξ i)
  let C := competitionChart F i n
  have hc (Z : ℂ) : C₀ ((d : ℂ) * Z) = C Z := by
    change recordChart (r n) (F.s i) (F.w i) (F.ξ i) ((d : ℂ) * Z) =
      recordChart (r n) (F.s i) (F.w i) (F.w i / (α : ℂ)) Z
    rw [hdir]
    rcases hd with he | he <;> simp [he, Specs.YeChenExp.LRecordChart.recordChart]
  have hnorm (Z : ℂ) : ‖(d : ℂ) * Z‖ = ‖Z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hdabs, one_mul]
  have heq (z : ℂ) : C ((d : ℂ) * I₀ z) = z := by
    rw [← hc]
    have hdd : (d : ℂ) * ((d : ℂ) * I₀ z) = I₀ z := by
      rcases hd with he | he <;> simp [he]
    rw [hdd]
    exact recordChart_rightInverse _ _ _ _ (hr.1 n).ne' hs.ne' hξne z
  have hβabs : |F.β i| ≤ 1 := by simpa [abs_of_nonneg hβ.1] using hβ.2
  refine ⟨hp,hpT,?_,?_⟩
  · intro Z hZ
    let z := ((Exp.f c)^[F.T i n]) (C Z)
    have hf := (htest ((d : ℂ) * Z) ((hnorm Z).trans_le hZ)).2.1
    change ‖I₀ (((Exp.f c)^[F.T i n]) (C₀ ((d : ℂ) * Z))) -
      ((d : ℂ) * Z - Complex.I * (F.β i : ℂ))‖ ≤ _ at hf
    rw [hc] at hf
    have hf' : ‖I₀ z - ((d : ℂ) * Z + ((-F.β i : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / (h : ℝ) := by
      simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, mul_comm Complex.I] using hf
    obtain ⟨he, hbound⟩ := translated_real_bound (signed_translation hd hf')
    rw [abs_mul, hdabs, one_mul, abs_neg] at hbound
    exact ⟨(d : ℂ) * I₀ z, (heq z).symm, he, by linarith⟩
  · intro Z x q hZ hx hmod hend
    obtain ⟨_, _, _, hcl, ht⟩ := htest ((d : ℂ) * Z) ((hnorm Z).trans_le hZ)
    let z := ((Exp.f c)^[q - F.T i n]) x
    obtain ⟨hq, hqbranch⟩ := ht x q hx
      (fun j _ => hmod (q-j) (Nat.sub_le _ _)) (by
        change (Exp.f c)^[q - 0] x = C₀ ((d : ℂ) * Z)
        rw [Nat.sub_zero, hc]
        exact hend)
    change z / (r n : ℂ) = _ at hqbranch
    change ‖I₀ ((r n : ℂ) * _) - ((d : ℂ) * Z + Complex.I * (F.β i : ℂ))‖ ≤ _ at hcl
    rw [← hqbranch, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr.1 n).ne')] at hcl
    have hcl' : ‖I₀ z - ((d : ℂ) * Z + (F.β i : ℂ) * Complex.I)‖ ≤ 1 / (h : ℝ) := by
      simpa only [mul_comm Complex.I] using hcl
    obtain ⟨he, hbound⟩ := translated_real_bound (signed_translation hd hcl')
    rw [abs_mul, hdabs, one_mul] at hbound
    exact ⟨hq, (d : ℂ) * I₀ z, (heq z).symm, he, by linarith⟩

private theorem insideChart_of_boundary_separation
    {D U K trace : Set ℂ} {C : ℂ → ℂ} (hC : Continuous C) (hK : IsPreconnected K)
    (hSides : Jordan.JordanBoundarySides trace D U)
    (havoid : ∀ z ∈ K, C z ∉ trace) (hzero : 0 ∈ K) (hcenter : C 0 ∈ D) :
    MapsTo C K D := by
  have hs : C '' K ⊆ D ∪ U := by
    rw [hSides.union_eq]
    rintro _ ⟨z,hz,rfl⟩
    exact havoid z hz
  rcases (hK.image C hC.continuousOn).subset_or_subset hSides.open_inside hSides.open_outside
      hSides.disjoint hs with h | h
  · exact fun z hz => h (mem_image_of_mem _ hz)
  · exact (disjoint_left.mp hSides.disjoint hcenter (h (mem_image_of_mem _ hzero))).elim

private theorem sliceCoordinate_norm {Z : ℂ} {X v R : ℝ}
    (hX : X ∈ Icc (-1 : ℝ) R) (hR : 1 ≤ R) (hv : v ∈ Icc (0 : ℝ) 2)
    (hZ : ‖Z - ((X : ℂ) + (v : ℂ) * Complex.I)‖ < 1) :
    ‖Z‖ ≤ R + 3 := by
  have hX' := abs_le.mpr ⟨show -R ≤ X by linarith [hX.1], hX.2⟩
  have h₁ := norm_add_le (X : ℂ) ((v : ℂ) * Complex.I)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, abs_of_nonneg hv.1] at h₁
  have h₂ := norm_add_le (Z - ((X : ℂ) + (v : ℂ) * Complex.I))
    ((X : ℂ) + (v : ℂ) * Complex.I)
  rw [sub_add_cancel] at h₂
  linarith [hv.2]

/-- The selected depth diverges uniformly once the end-time ordering is available. -/
theorem competitionSelectedDepth_conditional (order : competitionOrder_type) :
    competitionSelectedDepth_type := by
  classical
  intro c U r α E ν Γ m A V F δ W hr hE hA hc hrep l f S Φ D hsource hball hemb hslice hdepth B
  let X : ℝ := max 3 (B + 1)
  let R := X + 1
  let M := X + 10
  have hX : 3 ≤ X := le_max_left _ _
  have hXB : B + 1 ≤ X := le_max_right _ _
  have hR : 3 ≤ R := by dsimp [R]; linarith
  have hM : 0 < M := by dsimp [M]; linarith
  have hα : 0 < α := ((F 0).row ⟨0,(F 0).positive⟩).2.2.2.1
  have hordered := order V F δ W hr hE
    ((hemb (-3) 3 le_rfl le_rfl).and hball |>.mono fun j h i => ⟨(h.1 i).1,h.2 i⟩)
  have hA' : ∀ N : ℕ, ∀ᶠ j in l, N ≤ A j.1 := by
    intro N
    change ∀ᶠ h in freeFilter V, ∀ᶠ _ in freeFilter U, N ≤ A h
    exact ((tendsto_atTop.1 hA) N).mono fun _ h => Eventually.of_forall fun _ => h
  let ε₀ := min (1 / 8 : ℝ) (min (α / 2) ( (2 * α * (1 / 4)) / (2 * α + M^2)))
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max M (1 / ε₀))
  have hlarge : ∀ᶠ j in l, M ≤ (A j.1 : ℝ) ∧ 0 < (A j.1 : ℝ) ∧
      1 / (A j.1 : ℝ) ≤ ε₀ := by
    filter_upwards [hA' N] with j hj
    have hj' : (N : ℝ) ≤ (A j.1 : ℝ) := by exact_mod_cast hj
    have hm := ((le_max_left M (1 / ε₀)).trans_lt hN).le.trans hj'
    have hpos := hM.trans_le hm
    refine ⟨hm,hpos,(div_le_iff₀ hpos).2 ?_⟩
    have := (div_le_iff₀ hε₀).1 (((le_max_right M (1 / ε₀)).trans_lt hN).le.trans hj')
    simpa [mul_comm] using this
  have hgeom := hemb (-3) R le_rfl hR
  have hsl := hslice (-3) R le_rfl hR (1 / 8) (by norm_num)
  have hdep := hdepth X (by linarith) 1 zero_lt_one
  suffices h : ∀ᶠ j in l, ∀ i : Fin (F j.1).M, ∀ x ∈ S j, ∀ k : ℕ,
      competitionLabel (F j.1) j.2 (W j) x = some (k,i) →
      ENNReal.ofReal B < competitionDepth (F j.1) i j.2 (W j i) ((f^[k]) x) by
    filter_upwards [h] with j hj x hx a ha
    exact hj a.2 x hx a.1 ha
  apply (competition_eventually_forall V F _).2
  intro i
  let p j := (competitionReturns (F j.1) (i j) j.2).1
  let q j := (competitionReturns (F j.1) (i j) j.2).2
  let T (j : ℕ × ℕ) := (F j.1).T (i j) j.2
  let C (j : ℕ × ℕ) := competitionChart (F j.1) (i j) j.2
  let ul := jointUltrafilter V.1 U.1
  have hul : ul.toFilter = l := jointUltrafilter_toFilter _ _
  obtain ⟨htime, _, a₀, b₀, _, _, hret, _, _⟩ := competitionOrientedReturns V F i hA hc hrep
  have hpos := hret.2.2.2.2.2.2.2.1
  have hOverlap := hret.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨_, hover⟩ := hOverlap (isCompact_closedBall (0 : ℂ) M)
    (show Metric.closedBall (0 : ℂ) M ⊆ returnStrip (univ : Set ℝ) from fun _ _ => mem_univ _)
  have hsteps : ∀ᶠ j in l, ∀ i : Fin (F j.1).M, OrientedRowSteps (F j.1) i j.2 := by
    change ∀ᶠ h in freeFilter V, ∀ᶠ n in freeFilter U, ∀ i : Fin (F h).M, OrientedRowSteps (F h) i n
    exact .of_forall fun h => eventually_all.2 (orientedRowSteps (F h))
  rw [hul] at htime hpos
  have hov := hover (1 / 8) (by norm_num)
  rw [hul] at hov
  filter_upwards [hordered,hsource,hball,hgeom,hsl,hdep,hlarge,htime,hpos,hov,hsteps]
    with j horder hsrc hball hgeom hsl hdep hlarge ht hpq hov hsteps
  intro x hx k hk
  have hStep := hsteps (i j)
  unfold OrientedRowSteps at hStep
  have hsel := horder.2.1 x hx (k,i j) hk
  let Y := (f^[k]) x
  let i₀ := i j
  let a := (competitionLengths (F j.1) i₀).1
  let b := (competitionLengths (F j.1) i₀).2
  let s := (F j.1).s i₀
  let w := (F j.1).w i₀
  let ε := 1 / (A j.1 : ℝ)
  have hε : 0 < ε := one_div_pos.mpr hlarge.2.1
  have hε8 : ε ≤ 1 / 8 := hlarge.2.2.trans (min_le_left ..)
  have hεα : ε ≤ α / 2 := hlarge.2.2.trans ((min_le_right ..).trans (min_le_left ..))
  have hab : 0 < a ∧ 0 < b ∧ a ≤ 2 ∧ b ≤ 2 := by
    have hβ := ((F j.1).row i₀).2.2.2.2.2.2.2.1
    by_cases hor : (F j.1).ξ i₀ = (F j.1).w i₀ / (α : ℂ)
    · simp only [a, b, competitionLengths, Specs.YeChenExp.LCompetition.competitionLengths,
        ite_eq_left hor]
      exact ⟨by norm_num, by linarith [hβ.1], by norm_num, by linarith [hβ.2]⟩
    · simp only [a, b, competitionLengths, Specs.YeChenExp.LCompetition.competitionLengths,
        ite_eq_right hor]
      exact ⟨by linarith [hβ.1], by norm_num, by linarith [hβ.2], by norm_num⟩
  obtain ⟨hH, hcells⟩ := height_cells hpq.1 hpq.2 hab.1 hab.2.1
  change returnTime (p j) (q j) = T j at ht
  change 0 < p j ∧ 0 < q j at hpq
  have hTpos : 0 < returnTime (p j) (q j) := Nat.add_pos_left hpq.1 _
  have hT : 0 < T j := ht ▸ hTpos
  have hs : 0 < s := ((F j.1).row i₀).2.2.2.2.2.1
  have hsε : s ≤ ε := by
    have h := ((F j.1).row i₀).2.2.2.2.2.2.2.2.1
    have hh : 1 ≤ (A j.1 : ℝ) := by linarith [hlarge.1, show 3 ≤ M by dsimp [M]; linarith]
    exact (by nlinarith [mul_le_mul_of_nonneg_right hh hs.le] : s ≤ ε)
  have hsmin : competitionMinScale (F j.1) ≤ s := Finset.inf'_le _ (Finset.mem_univ i₀)
  have hsmall : 2 * α * ε + s * M^2 ≤ 2 * α * (1 / 4) := by
    have h := hlarge.2.2.trans ((min_le_right ..).trans (min_le_right ..))
    have h' := (le_div_iff₀ (show 0 < 2 * α + M^2 by positivity)).1 h
    nlinarith [mul_le_mul_of_nonneg_right hsε (sq_nonneg M)]
  have hlow (u : ℕ) (hu : u ≤ orbitFirstEntryTime c r α j.2 x + competitionMaxTime (F j.1) j.2) :
      α - s * ε ≤ ‖(f^[u]) x‖ / r j.2 := by
    have he := mul_le_mul_of_nonneg_right hsmin hε.le
    have h : α - competitionMinScale (F j.1) / (A j.1 : ℝ) ≤ ‖(f^[u]) x‖ / r j.2 :=
      hsrc x hx u hu
    rw [div_eq_mul_one_div] at h
    change α - competitionMinScale (F j.1) * ε ≤ _ at h
    exact (sub_le_sub_left he α).trans h
  have hsα : s * ε ≤ α / 2 := by
    have hs1 : s ≤ 1 := by linarith
    exact (mul_le_of_le_one_left hε.le hs1).trans hεα
  have hslN (t : ℤ) (u v : ℝ) (hu : u ∈ Icc (-1 : ℝ) X)
      (hv : v ∈ Icc 0 (annulusSliceHeight (p j) (q j) a b t)) :
      let z := annulusSliceCoordinate f (C j) univ (W j i₀) (p j) (q j) a b t u v
      ‖z‖ ≤ X + 3 ∧ |z.re - u| < 1 / 8 ∧
      Φ j i₀ u (↑(annulusBaseHeight (p j) (q j) a b t + v)) =
        (f^[annulusTime (p j) (q j) t]) (C j z) := by
    have hu' : u ∈ Icc (-3 : ℝ) R := ⟨by linarith [hu.1], by dsimp [R]; linarith [hu.2]⟩
    obtain ⟨he,heq⟩ := hsl i₀ t u hu' v hv
    have hv' : v ∈ Icc (0 : ℝ) 2 := ⟨hv.1, hv.2.trans
      ((sliceHeight_bounds (p j) (q j) a b t).2.trans (max_le hab.2.2.1 hab.2.2.2))⟩
    refine ⟨sliceCoordinate_norm hu (by linarith) hv' (he.trans (by norm_num)),?_,heq⟩
    simpa using (Complex.abs_re_le_norm
      (annulusSliceCoordinate f (C j) univ (W j i₀) (p j) (q j) a b t u v -
        ((u : ℂ) + (v : ℂ) * Complex.I))).trans_lt he
  -- A fixed deeper section forces a shallow point into the closed band.
  by_contra! hshallow
  have hnot : Y ∉ D j i₀ X := by
    intro hY
    have hd := (hdep i₀).2.1 Y hY
    have hlt : ENNReal.ofReal B < ENNReal.ofReal (1 * (X - -1) - 1) := by
      rw [ENNReal.ofReal_lt_ofReal_iff]
      · linarith
      · linarith
    exact (not_lt_of_ge hshallow) (hlt.trans_le hd)
  obtain ⟨u,hu,y,hy⟩ := embeddedAnnulus_band hH (by norm_num) (by linarith) (by dsimp [R]; linarith)
    (hgeom i₀).1 (hgeom i₀).2 hsel.1 hnot
  obtain ⟨t,v,hv,hvy⟩ := hcells y
  let Z := annulusSliceCoordinate f (C j) univ (W j i₀) (p j) (q j) a b t u v
  obtain ⟨hZ,_,hz⟩ := hslN t u v hu (Ico_subset_Icc_self hv)
  have hz' : (f^[annulusTime (p j) (q j) t]) (C j Z) = Y := hz.symm.trans (hvy ▸ hy)
  let t₀ := annulusTime (p j) (q j) t
  have ht₀ : t₀ < T j := ht ▸ annulusTime_lt hTpos t
  -- Slice zero is already in the central chart. All other slices finish the return.
  obtain ⟨k',Z',hk',hend,hZ'⟩ :
      ∃ (k' : ℕ) (Z' : ℂ), k' < k + T j ∧ (f^[k']) x = C j Z' ∧ ‖Z'‖ ≤ X + 5 := by
    by_cases he : t₀ = 0
    · refine ⟨k,Z,by omega,?_,by linarith⟩
      change (f^[t₀]) (C j Z) = (f^[k]) x at hz'
      simpa [he] using hz'.symm
    · obtain ⟨Z',hf,_,hbound⟩ := hStep.2.2.1 Z
        (hZ.trans (by dsimp [M] at hlarge; linarith [hlarge.1]))
      refine ⟨k + (T j - t₀),Z',by omega,?_,by linarith⟩
      change (f^[t₀]) (C j Z) = (f^[k]) x at hz'
      rw [Nat.add_comm k, Function.iterate_add_apply, ← hz', ← Function.iterate_add_apply,
        Nat.sub_add_cancel ht₀.le]
      exact hf
  have hk'Q : k' ≤ orbitFirstEntryTime c r α j.2 x + competitionMaxTime (F j.1) j.2 :=
    hk'.le.trans hsel.2.1
  have hseg (u : ℕ) (hu : u ≤ k') : α * r j.2 / 2 ≤ ‖(f^[u]) x‖ := by
    have h := (le_div_iff₀ (hr.1 j.2)).1 (hlow u (hu.trans hk'Q))
    nlinarith [mul_le_mul_of_nonneg_right hsα (hr.1 j.2).le]
  have hCnorm : ‖C j Z'‖ / r j.2 = ‖w + (s : ℂ) * (w / (α : ℂ)) * Z'‖ := by
    change ‖(r j.2 : ℂ) * _‖ / r j.2 = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.1 j.2).le, mul_div_cancel_left₀ _ (hr.1 j.2).ne']
  have hreal : -(1 / 4 : ℝ) ≤ Z'.re := radial_real_bound hα hs
    ((F j.1).row i₀).2.2.2.2.1 (by linarith) (hZ'.trans (by dsimp [M]; linarith)) hsmall
    (by rw [← hCnorm, ← hend]; exact hlow _ hk'Q)
  obtain ⟨hback,Z'',hentry,hre,hZ''⟩ := hStep.2.2.2 Z' x k'
    (hZ'.trans (by dsimp [M] at hlarge; linarith [hlarge.1])) (hx.1.1) hseg hend
  have hZ''M : ‖Z''‖ ≤ M := by dsimp [M]; linarith
  have hreal'' : -(1 / 2 : ℝ) ≤ Z''.re := by linarith [(abs_le.mp hre).1]
  let K := Metric.closedBall (0 : ℂ) M ∩ {z : ℂ | -(1 / 2 : ℝ) ≤ z.re}
  have hK : IsPreconnected K := ((convex_closedBall (0 : ℂ) M).inter
    (convex_halfSpace_ge Complex.reCLM.toLinearMap.isLinear (-(1 / 2 : ℝ)))).isPreconnected
  obtain ⟨extD, hsides⟩ := embeddedSection_sides hH (hgeom i₀).1
    (show (-1 : ℝ) ∈ Icc (-3) R from ⟨by norm_num,by linarith⟩)
  -- An overlap with the boundary would force real part close to -1.
  have havoid (z : ℂ) (hz : z ∈ K) : C j z ∉ annulusCrossSection (Φ j i₀) (-1) := by
    rintro ⟨y,hy⟩
    obtain ⟨t,v,hv,hvy⟩ := hcells y
    let Z := annulusSliceCoordinate f (C j) univ (W j i₀) (p j) (q j) a b t (-1) v
    obtain ⟨hZ,hre,he⟩ := hslN t (-1) v ⟨le_rfl,by linarith⟩ (Ico_subset_Icc_self hv)
    have he' : C j z = (f^[annulusTime (p j) (q j) t]) (C j Z) :=
      hy.symm.trans (hvy ▸ he)
    obtain ⟨u,v,_,_,hc⟩ := hov 0 (annulusTime (p j) (q j) t) z Z
      hTpos (annulusTime_lt hTpos t) hz.1
      (by simpa [Metric.mem_closedBall,dist_zero_right] using hZ.trans (by dsimp [M]; linarith : X + 3 ≤ M)) he'
    have hc' := (Complex.abs_re_le_norm _).trans_lt hc
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero] at hc'
    have hrz : -(1 / 2 : ℝ) ≤ z.re := hz.2
    linarith [(abs_lt.mp hc').2,(abs_lt.mp hre).2]
  have hC : Continuous (C j) := by
    change Continuous (fun Z : ℂ => (r j.2 : ℂ) *
      (w + (s : ℂ) * (w / (α : ℂ)) * Z))
    fun_prop
  have hcenter : C j 0 ∈ D j i₀ (-1) := hball i₀
    ⟨w, by
      change dist w w < s / 2
      simpa using half_pos hs, by
      change (r j.2 : ℂ) * w = (r j.2 : ℂ) *
        (w + (s : ℂ) * (w / (α : ℂ)) * 0)
      simp⟩
  have hzero : (0 : ℂ) ∈ K := ⟨by simpa using hM.le,by simp⟩
  have hentry' := insideChart_of_boundary_separation hC hK hsides havoid hzero hcenter
    (show Z'' ∈ K from ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hZ''M,hreal''⟩)
  change T j ≤ k' at hback
  change (f^[k' - T j]) x = C j Z'' at hentry
  have hprior : k' - T j < k := by omega
  exact hsel.2.2.1 (k' - T j) hprior (hentry ▸ hentry')
  
end YeChenExp

theorem _root_.«YeChenExp».«competitionSelectedDepth» : _root_.«Specs».«YeChenExp».«L251».«competitionSelectedDepth_type» :=
  @_root_.«YeChenExp».«competitionSelectedDepth_conditional» (@_root_.«YeChenExp».«competitionOrder»)
