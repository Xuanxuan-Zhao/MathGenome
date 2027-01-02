import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAbsorbLowerStrip
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.RelativeManifoldApproximation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCompressCollar
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.ProperEmbedding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideMorse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DOpenImmerse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DRelativeJets
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestSpanningChart
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace IndexGeometry.TOP08.TestSpanningChart
open JointTopology HandleData MorseData SideMorse TestSphere Topology Set
open scoped unitInterval
universe u
variable {d k j n : ℕ} {C : Region.{u} d} {H : Height C} {a b : ℝ}

theorem dimensionOfFace {g A B} (L : Layer H k j a b n g A B) :
    B.Nonempty → k + j = d+1 := by
  induction L with
  | empty => simp
  | one P => exact fun _ => P.dim
  | join L R _ il ir =>
    rintro ⟨f,h|⟨e,he,_⟩⟩
    · exact ir ⟨f,h⟩
    · exact il ⟨e,he⟩

private def angle : AddCircle (1 : ℝ) ≃ₜ HandleData.Sphere 2 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
      change dist z 0 = 1 ↔ ‖Complex.orthonormalBasisOneI.repr z‖ = 1
      rw [dist_zero_right, LinearIsometryEquiv.norm_map])

private def turn : Path (angle 0) (angle 0) where
  toFun t := angle (t.val : AddCircle (1 : ℝ))
  continuous_toFun := angle.continuous.comp ((AddCircle.continuous_mk' _).comp continuous_subtype_val)
  source' := by simp
  target' := by simp

private theorem turn_onto : Function.Surjective turn := by
  intro s
  have h : angle.symm s ∈ QuotientAddGroup.mk '' Icc (0 : ℝ) (0+1) := by
    rw [AddCircle.coe_image_Icc_eq]; trivial
  obtain ⟨t,ht,e⟩ := h
  refine ⟨⟨t,by simpa using ht⟩,?_⟩
  exact (congrArg angle e).trans (angle.apply_symm_apply s)

private def polar (p : I × I) : Disk 2 :=
  ⟨(1-p.1.val) • (turn p.2).val, by
    rw [norm_smul, (turn p.2).property, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr p.1.property.2)]
    exact sub_le_self _ p.1.property.1⟩

private theorem polar_norm (p : I × I) : ‖(polar p).val‖ = 1-p.1.val := by
  simp only [polar, norm_smul, (turn p.2).property, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr p.1.property.2)]

private theorem polar_quotient : IsQuotientMap polar := by
  refine .of_surjective_continuous ?_ (by unfold polar; fun_prop)
  intro x
  by_cases hx : x.val = 0
  · exact ⟨(1,0),Subtype.ext (by simp [polar,hx])⟩
  let s : HandleData.Sphere 2 := ⟨‖x.val‖⁻¹ • x.val,by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  obtain ⟨t,ht⟩ := turn_onto s
  refine ⟨(⟨1-‖x.val‖,sub_nonneg.mpr x.property,sub_le_self _ (norm_nonneg _)⟩,t),
    Subtype.ext ?_⟩
  simp only [polar,sub_sub_cancel,ht,s,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

variable {Y : Type u} [TopologicalSpace Y]

/-- Collapse the two vertical sides and the constant edge of a square homotopy. -/
theorem continuousFilling (u : C(HandleData.Sphere 2,Y))
    (h : ∀ x (p : Path x x), (p.map u.continuous).Homotopic (Path.refl (u x))) :
    ∃ v : C(Disk 2,Y), ∀ s : HandleData.Sphere 2, v ⟨s.val,s.property.le⟩ = u s := by
  obtain ⟨G⟩ := h _ turn
  have seam (t a b : I) (e : turn a = turn b) : G (t,a) = G (t,b) := by
    let cut : I → I := fun x => if x = 1 then 0 else x
    have eq (x : I) : turn (cut x) = turn x ∧ G (t,cut x) = G (t,x) ∧
        (cut x).val ∈ Ico (0:ℝ) (0+1) := by
      by_cases hx : x = 1
      · subst x; simp [cut, G.source, G.target]
      · simp only [cut, ite_eq_right hx, true_and, zero_add]
        exact ⟨x.property.1,lt_of_le_of_ne x.property.2 (fun h => hx (Subtype.ext h))⟩
    have he := (eq a).1.trans (e.trans (eq b).1.symm)
    have hc : cut a = cut b := Subtype.ext
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (eq a).2.2 (eq b).2.2).mp (angle.injective he))
    rw [← (eq a).2.1, ← (eq b).2.1, hc]
  have fiber (p q : I × I) (e : polar p = polar q) : G p = G q := by
    have et : p.1 = q.1 := Subtype.ext (sub_right_injective
      ((polar_norm p).symm.trans ((congrArg (fun z : Disk 2 => ‖z.val‖) e).trans (polar_norm q))))
    rcases p with ⟨t,a⟩
    rcases q with ⟨s,b⟩
    change t = s at et
    subst s
    by_cases ht : t = 1
    · subst t; exact (G.map_one_left a).trans (G.map_one_left b).symm
    apply seam
    exact Subtype.ext (smul_right_injective (V 2)
      (show 1-t.val ≠ 0 from sub_ne_zero.mpr (fun h => ht (Subtype.ext h.symm)))
      (congrArg Subtype.val e))
  choose sec hs using polar_quotient.surjective
  have comp : (G ∘ sec) ∘ polar = G := funext fun p => fiber _ p (hs _)
  refine ⟨⟨G ∘ sec,polar_quotient.continuous_iff.mpr (comp.symm ▸ G.continuous)⟩,?_⟩
  intro s
  obtain ⟨t,rfl⟩ := turn_onto s
  have he : polar (0,t) = ⟨(turn t).val,(turn t).property.le⟩ :=
    Subtype.ext (by simp [polar])
  exact (fiber _ (0,t) ((hs _).trans he.symm)).trans (G.map_zero_left t)

theorem upperRegular {r} (W : Window H 1 (r+1)) (hf : W.faces.Nonempty) :
    d = 2+r ∧ 0 < W.c ∧ W.c ≤ 1 ∧ regular C H.h W.c W.c := by
  have step {i l n : ℕ} {a b : ℝ} {g A B} (L : Layer H i l a b n g A B) :
      (a = b ∧ B = ∅) ∨ (a < b ∧ b ≤ 1 ∧ regular C H.h b b) := by
    induction L with
    | empty => exact Or.inl ⟨rfl,rfl⟩
    | one P =>
      refine Or.inr ⟨P.interval.2.1,P.interval.2.2,?_⟩
      intro x hx crit
      obtain ⟨z,hz,_,hz'⟩ := P.critical
      have e := (hz' x ⟨P.interval.2.1.le.trans hx.1,hx.2⟩).mp crit
      have et := hx.2.antisymm hx.1
      rw [e,P.time,hz] at et
      simp [QuadraticData.f] at et
      linarith [P.interval.2.1]
    | join L R _ il ir =>
      rcases ir with ⟨rfl,h⟩|⟨lt,le,reg⟩
      · rcases il with ⟨rfl,e⟩|ok
        · left; simp [e,h]
        · exact Or.inr ok
      · exact Or.inr ⟨lt_of_le_of_lt (il.elim (fun h => h.1.le) (fun h => h.1.le)) lt,le,reg⟩
  have dim := dimensionOfFace W.low hf
  refine ⟨by omega,?_⟩
  rcases step W.low with h|h
  · exact (hf.ne_empty h.2).elim
  rcases step W.high with l|l
  · rwa [← l.1]
  · exact ⟨h.1.trans l.1,l.2⟩

section Perturb
open SmoothManifolds MapClassData JetAtlas JetTest DJetAtlas DJetTest RelativeJets Filter
universe v
variable {M : Type v} {N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {i j : ModelKind} {S : Manifold 2 i M} {T : Manifold d j N}

set_option backward.isDefEq.respectTransparency false in
private theorem noBadJet (hs : IsBoundaryless S) (f : SmoothMaps S T) {x : M}
    (hi : IsImmersionAt S T f.val x) {k : ℕ} (hk : k < 2) :
    jetExtension 1 f x ∉ RankJets.locus S T k := by
  obtain ⟨⟨c,e⟩,hc,he⟩ := base_cover S T x (f.val x)
  have hv : Valid c e (f,x) := ⟨hc,he⟩
  obtain ⟨p,hp⟩ := coordinates (z := jetExtension 1 f x) hs c e ⟨hc,he⟩
  intro H
  have h := (RankJets.locus_iff hs k c e _ _ hp).mp H
  unfold RankJets.rank at h
  rw [RankJets.part_eq (c := c) (d := e) hp hs ⟨f.val,f.property x⟩ rfl (rep_ok hv)] at h
  let A := (fderiv ℝ (rep c e (f,x)) (c.val x).val).toLinearMap
  have ker : LinearMap.ker A = ⊥ :=
    LinearMap.ker_eq_bot.mpr ((OpenImmerse.immersion_iff hv).mp hi)
  have eq := A.finrank_range_add_finrank_ker
  rw [ker,show Module.finrank ℝ (ModelData.Euclidean 2) = 2 by simp] at eq
  change Module.finrank ℝ (LinearMap.range A) = k at h
  simp [h] at eq
  omega

/-- Relative general position on a boundaryless surface. Only the part K of
the surface needs to be embedded. The fixed region may extend beyond K. -/
theorem relativeSurface (hs : IsBoundaryless S) (ht : IsBoundaryless T) (hd : 5 ≤ d)
    (f : SmoothMaps S T) (A K : Set M) (ha : closure (interior A) = A)
    (inj : InjOn f.val (K ∩ A)) (imm : ∀ x ∈ K ∩ A, IsImmersionAt S T f.val x) :
    ∃ g : SmoothMaps S T, EqOn g.val f.val A ∧ InjOn g.val K ∧
      ∀ x ∈ K, IsImmersionAt S T g.val x := by
  let := smoothTopology S T
  let b : Fixed S T A f.val := ⟨f,fun _ _ => rfl⟩
  have cl : IsClosed A := ha ▸ (isClosed_closure (s := interior A))
  obtain ⟨g,hg,_⟩ := (DRelativeJets.avoidance hs ht hs A cl f.val ∅ countable_empty f).2.inter_nhds_nonempty (univ_mem (f := 𝓝 b))
  change Good A ∅ f g.val at hg
  refine ⟨g.val,g.property,?_,?_⟩
  · intro x hx y hy e
    by_contra ne
    by_cases h : x ∉ A ∨ y ∉ A
    · exact hg.2.2.1 (by omega) x y ne h e
    push Not at h
    exact ne (inj ⟨hx,h.1⟩ ⟨hy,h.2⟩ ((g.property h.1).symm.trans (e.trans (g.property h.2))))
  · intro x hx
    by_contra bad
    obtain ⟨k,hk,H⟩ := OpenImmerse.bad_rank hs g.val x bad
    by_cases xa : x ∈ A
    · have e := DRelativeJets.agreement hs ht A g.val f g.property 1 (ha.symm ▸ xa : x ∈ closure (interior A))
      rw [e] at H
      exact noBadJet hs f (imm x ⟨hx,xa⟩) hk H
    · exact hg.1 k (by omega) (lt_of_lt_of_le (by decide : 2 < 1*4)
        (Nat.mul_le_mul (by omega) (by omega))) x xa H
end Perturb

theorem earlierRegular (ha : 0 < a) (reg : regular C H.h a a) :
    ∃ t ∈ Ioo 0 a, regular C H.h t a := by
  have closed := (H.finite.image H.h).isClosed
  have avoid : a ∈ (H.h '' {x | IsCritical C.W.smooth H.h x})ᶜ := by
    rintro ⟨x,c,rfl⟩
    exact reg x ⟨le_rfl,le_rfl⟩ c
  obtain ⟨ε,e,sub⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds avoid)
  obtain ⟨t,ht,lt⟩ := exists_between (max_lt ha (sub_lt_self a e))
  refine ⟨t,⟨(le_max_left _ _).trans_lt ht,lt⟩,?_⟩
  all_goals
    intro x hx crit
    apply sub _ ⟨x,crit,rfl⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [show t ≤ H.h x from hx.1,show H.h x ≤ a from hx.2,
      (le_max_right _ _).trans_lt ht]

/-- Reduction to an interior regular level, with the loop already filled.
In particular no interior chart on the outgoing boundary is needed. -/
theorem ofInterior
    (build : ∀ {d r : ℕ} {C : Region.{u} d} {H : Height C} {t : ℝ},
      d = 2+r → 5 ≤ d → t ∈ Ioo 0 1 → regular C H.h t t →
      ∀ u : C(HandleData.Sphere 2, level H.h t), IsEmbedding u →
      (∀ z, matchesAt (ambient Subtype.val) (plotsOn C _) u z) →
      ∀ v : C(Disk 2,level H.h t), (∀ s : HandleData.Sphere 2, v ⟨s.val,s.property.le⟩ = u s) →
      ∃ φ : V 2 × V r → level H.h t, openProduct (ambient id) (plotsOn C _) φ ∧
        ∀ s : HandleData.Sphere 2, φ (s.val,0) = u s) :
    spanningChartType.{u} := by
  intro d r C H W hd _ _ F hf u emb sm null
  obtain ⟨dim,pos,bnd,reg⟩ := upperRegular W ⟨F,hf⟩
  obtain ⟨t,⟨ht,lt⟩,sl⟩ := earlierRegular pos reg
  obtain ⟨e,he,_⟩ := SideMorse.transport H ht.le lt.le bnd sl
  obtain ⟨v,hv⟩ := continuousFilling u null
  have rt : regular C H.h t t := fun x hx => sl x ⟨hx.1,hx.2.trans lt.le⟩
  have eu : IsEmbedding u := IsEmbedding.of_comp u.continuous continuous_subtype_val emb
  let e₀ : C(level H.h W.c, level H.h t) := ⟨e,e.continuous⟩
  let w := e₀.comp u
  have sw : ∀ z, matchesAt (ambient Subtype.val) (plotsOn C _) w z := by
    intro z n s f x hx
    exact (sm z n s f x hx).trans (he.1 _ n s (u ∘ f) x (congrArg u hx))
  obtain ⟨φ,hφ,bd⟩ := build dim (by omega) ⟨ht,lt.trans_le bnd⟩ rt w
    (e.isEmbedding.comp eu) sw (e₀.comp v) (fun s => congrArg e (hv s))
  refine ⟨e.symm ∘ φ,⟨e.symm.isOpenEmbedding.comp hφ.1,?_⟩,fun s =>
    (congrArg e.symm (bd s)).trans (e.symm_apply_apply _)⟩
  intro z n s f x hx
  exact (hφ.2 z n s f x hx).trans (he.symm.1 _ n s (φ ∘ f) x (congrArg φ hx))

section Sweep

open SmoothManifolds RelativeJets Filter
variable {M : Type} [TopologicalSpace M] {i j : ModelKind}
  {S : Manifold 2 i M} {L : Manifold 1 j (HandleData.Sphere 2)} {B : Body.{u} d}

theorem composeFamily {P : I × HandleData.Sphere 2 → M}
    (hp : IsSmoothPathFamily L S P) {f : M → B.X} (hf : IsSmooth S B.smooth f) :
    IsSmoothPathFamily L B.smooth (f ∘ P) := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).1
  refine ⟨cf.comp hp.1,?_⟩
  intro z c hc e he hx hy
  obtain ⟨b,hb,hz⟩ := S.smoothStructure.property.1.1 (P z)
  obtain ⟨U,hu,mu,F,dF,eq⟩ := hp.2 z c hc b hb hx hz
  obtain ⟨V,hv,mv,G,dG,eg⟩ := (hf (P z)).2 b hb e he hz hy
  refine ⟨U ∩ F ⁻¹' V,dF.continuousOn.isOpen_inter_preimage hu hv,⟨mu,?_⟩,
    G ∘ F,dG.comp (dF.mono inter_subset_left) (fun _ h => h.2),?_⟩
  · exact show F _ ∈ V from eq.eq_of_nhds.symm ▸ mv
  · filter_upwards [eq,eg.comp_tendsto (hp.1.continuousAt (x := z))] with p h k
    exact (congrArg G h).trans k

private theorem embedSlice (hl : IsClosedManifold L)
    {p : HandleData.Sphere 2 → M} (hp : JointTopology.IsSmoothEmbedding L S p)
    (g : SmoothMaps S B.smooth) (inj : Function.Injective (g.val ∘ p))
    (imm : ∀ x, MapClassData.IsImmersionAt S B.smooth g.val (p x)) :
    JointTopology.IsSmoothEmbedding L B.smooth (g.val ∘ p) := by
  let := hl.1
  have h := manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1 _ _ hp.1 g.property
  apply ProperEmbedding.compact_injective_immersion L B.smooth _ h inj
  intro x
  obtain ⟨c,hc,hx⟩ := L.smoothStructure.property.1.1 x
  obtain ⟨a,ha,hy⟩ := S.smoothStructure.property.1.1 (p x)
  obtain ⟨b,hb,hz⟩ := B.smooth.smoothStructure.property.1.1 (g.val (p x))
  apply (MapClasses.chart_invariants L B.smooth _ (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top h)
    x c b hc hb hx hz).2.1.mpr
  rw [FiniteRegularity.chartDerivative_comp ⊤ le_top c a b p g.val x hx (hp.1 x).1
    ((hp.1 x).2 c hc a ha hx hy) ((g.property (p x)).2 a ha b hb hy hz)]
  exact ((MapClasses.chart_invariants S B.smooth _ (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top g.property)
    (p x) a b ha hb hy hz).2.1.mp (imm x)).comp
    ((MapClasses.chart_invariants L S _ (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top hp.1)
      x c a hc ha hx hy).2.1.mp (hp.2.2.1 x))

/-- A smooth sweep on a surface can be straightened by ambient isotopy.
Only the two end circles need be embedded initially. -/
theorem sweepChart {r : ℕ} (hs : IsBoundaryless S) (ht : IsBoundaryless B.smooth)
    (hl : IsClosedManifold L) (hd : 5 ≤ d)
    (P : I × HandleData.Sphere 2 → M) (hp : IsEmbeddingIsotopy L S P)
    (sep : ∀ t, t ≠ 0 → t ≠ 1 → ∀ x y, P (t,x) ≠ P (0,y) ∧ P (t,x) ≠ P (1,y))
    (f : SmoothMaps S B.smooth)
    (start : JointTopology.IsSmoothEmbedding L B.smooth (fun x => f.val (P (0,x))))
    (finish : JointTopology.IsSmoothEmbedding L B.smooth (fun x => f.val (P (1,x))))
    (ψ : V 2 × V r → B.X) (chart : openProduct (ambient id) (charts B.smooth) ψ)
    (bd : ∀ x : HandleData.Sphere 2, ψ (x.val,0) = f.val (P (0,x))) :
    ∃ φ : V 2 × V r → B.X, openProduct (ambient id) (charts B.smooth) φ ∧
      ∀ x : HandleData.Sphere 2, φ (x.val,0) = f.val (P (1,x)) := by
  let := hl.1
  let := S.topologicalManifold.hausdorff
  let A := range (fun x => P (0,x)) ∪ range (fun x => P (1,x))
  have cl : IsClosed A := (isCompact_range (hp.1.1.comp
    (continuous_const.prodMk continuous_id))).isClosed.union
    (isCompact_range (hp.1.1.comp (continuous_const.prodMk continuous_id))).isClosed
  let := smoothTopology S B.smooth
  let b : Fixed S B.smooth A f.val := ⟨f,fun _ _ => rfl⟩
  obtain ⟨g,hg,_⟩ := (DRelativeJets.avoidance hs ht hs A cl f.val ∅ countable_empty f).2.inter_nhds_nonempty
    (univ_mem (f := 𝓝 b))
  change Good A ∅ f g.val at hg
  let H := g.val.val ∘ P
  have left (x) : H (0,x) = f.val (P (0,x)) := g.property (Or.inl (mem_range_self x))
  have right (x) : H (1,x) = f.val (P (1,x)) := g.property (Or.inr (mem_range_self x))
  have iso : IsEmbeddingIsotopy L B.smooth H := by
    refine ⟨composeFamily (B := B) hp.1 g.val.property,?_⟩
    intro t
    by_cases h0 : t = 0
    · subst t; simp_rw [left]; exact start
    by_cases h1 : t = 1
    · subst t; simp_rw [right]; exact finish
    have free (x) : P (t,x) ∉ A := by
      rintro (⟨y,e⟩|⟨y,e⟩)
      · exact (sep t h0 h1 x y).1 e.symm
      · exact (sep t h0 h1 x y).2 e.symm
    apply embedSlice (B := B) hl (hp.2 t) g.val
    · intro x y e
      by_contra ne
      exact hg.2.2.1 (by omega) (P (t,x)) (P (t,y)) (fun h => ne ((hp.2 t).2.1 h)) (Or.inl (free x)) e
    · intro x
      by_contra bad
      obtain ⟨k,hk,h⟩ := OpenImmerse.bad_rank hs g.val _ bad
      exact hg.1 k (by omega) (lt_of_lt_of_le (by decide : 2 < 1*4)
        (Nat.mul_le_mul (by omega) (by omega))) _ (free x) h
  obtain ⟨Φ,hΦ,move,_⟩ := Differential.isotopyExtension L B.smooth H hl ht iso univ
    isOpen_univ (subset_univ _)
  obtain ⟨df,q,dq,l,rq⟩ := hΦ.2.1 1
  let e : B.X ≃ₜ B.X :=
    { toFun := fun x => Φ (1,x)
      invFun := q
      left_inv := l
      right_inv := rq
      continuous_toFun := continuous_iff_continuousAt.mpr fun x => (df x).1
      continuous_invFun := continuous_iff_continuousAt.mpr fun x => (dq x).1 }
  refine ⟨e ∘ ψ,⟨e.isOpenEmbedding.comp chart.1,?_⟩,?_⟩
  · intro z n s u x hx
    refine (chart.2 z n s u x hx).trans ?_
    constructor
    · exact CollarMotion.smoothPlot (A := B) (B := B) df
    · intro h
      have k := CollarMotion.smoothPlot (A := B) (B := B) dq h
      convert k using 1
      funext a
      exact (l (ψ (u a))).symm
  · intro x
    change Φ (1,ψ _) = _
    rw [bd,← left,move,right]

end Sweep

section Cylinder
open SmoothManifolds
abbrev Cylinder := ℝ × HandleData.Sphere 2

def slices (p : I × HandleData.Sphere 2) : Cylinder := (p.1.val,p.2)

variable {i j : ModelKind} {L : Manifold 1 j (HandleData.Sphere 2)}
  {S : Manifold 2 i Cylinder} {N : Type u} [TopologicalSpace N]
  {T : Manifold d .euclidean N} {r : ℕ}

private theorem cylinderFill (u : HandleData.Sphere 2 → N)
    (v : C(Disk 2,N)) (hv : ∀ x : HandleData.Sphere 2, v ⟨x.val,x.property.le⟩ = u x)
    (ψ : V 2 × V r → N) (cψ : Continuous ψ)
    (origin : ψ (0,0) = v ⟨0,by simp⟩) :
    ∃ F : Cylinder → N, Continuous F ∧
      (∀ x, F (0,x) = ψ (x.val,0)) ∧ ∀ x, F (1,x) = u x := by
  let D : Cylinder → Disk 2 := fun p =>
    ⟨min 1 (max 0 (2*p.1-1)) • p.2.val,by
      rw [norm_smul,p.2.property,mul_one,Real.norm_eq_abs,
        abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _⟩
  let U : Cylinder → N := fun p => ψ ((1-2*p.1) • p.2.val,0)
  have cU : Continuous U := by unfold U; fun_prop
  have cD : Continuous D := by unfold D; fun_prop
  refine ⟨fun p => if p.1 ≤ 1/2 then U p else v (D p),
    cU.if_le (v.continuous.comp cD) continuous_fst continuous_const ?_,?_,?_⟩
  · intro p e
    change p.1 = 1/2 at e
    simp [U,D,e,origin]
  · intro x; norm_num [U]
  · intro x
    dsimp only
    rw [ite_eq_right (show ¬ (1:ℝ) ≤ 1/2 by norm_num),← hv x]
    apply congrArg v
    apply Subtype.ext
    norm_num [D]

/-- Smooth the two contractions relative to their exact end parametrizations. -/
theorem smoothCylinder (proj : IsSmooth S L Prod.snd)
    (u : HandleData.Sphere 2 → N) (hu : IsSmooth L T u)
    (v : C(Disk 2,N)) (hv : ∀ x : HandleData.Sphere 2, v ⟨x.val,x.property.le⟩ = u x)
    (ψ : V 2 × V r → N) (cψ : Continuous ψ)
    (origin : ψ (0,0) = v ⟨0,by simp⟩)
    (start : IsSmooth L T (fun x => ψ (x.val,0))) :
    ∃ f : SmoothMaps S T, (∀ x, f.val (0,x) = ψ (x.val,0)) ∧ ∀ x, f.val (1,x) = u x := by
  obtain ⟨F,cF,l,h⟩ := cylinderFill u v hv ψ cψ origin
  let A : Set Cylinder := {p | p.1 = 0} ∪ {p | p.1 = 1}
  have cl : IsClosed A := (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_fst continuous_const)
  have sm : MapData.LocallySmoothOnSubsetToManifold S.smoothStructure.val
      T.smoothStructure.val A (fun x => F x.val) := by
    intro x
    rcases x.property with a | a
    · change x.val.1 = 0 at a
      refine ⟨{p | p.1 ≠ 1},isOpen_ne_fun continuous_fst continuous_const,
        by simp [a],fun p => ψ (p.2.val,0),fun y _ =>
          manifoldContDiff_comp _ _ _ _ L.smoothStructure.property.1.1 _ _ proj start y,?_⟩
      rintro ⟨⟨t,y⟩,ht⟩ hy
      change t ≠ 1 at hy
      change t = 0 ∨ t = 1 at ht
      change ψ (y.val,0) = F (t,y)
      rw [ht.resolve_right hy]
      exact (l y).symm
    · change x.val.1 = 1 at a
      refine ⟨{p | p.1 ≠ 0},isOpen_ne_fun continuous_fst continuous_const,
        by simp [a],fun p => u p.2,fun y _ =>
          manifoldContDiff_comp _ _ _ _ L.smoothStructure.property.1.1 _ _ proj hu y,?_⟩
      rintro ⟨⟨t,y⟩,ht⟩ hy
      change t ≠ 0 at hy
      change t = 0 ∨ t = 1 at ht
      change u y = F (t,y)
      rw [ht.resolve_left hy]
      exact (h y).symm
  obtain ⟨g,dg,eq,_⟩ := RelativeManifoldApproximation.relative_manifold_approximation
    S T A F univ cl cF sm isOpen_univ (fun _ => trivial)
  exact ⟨⟨g,dg⟩,fun x => (eq (show ((0:ℝ),x) ∈ A from Or.inl rfl)).trans (l x),
    fun x => (eq (show ((1:ℝ),x) ∈ A from Or.inr rfl)).trans (h x)⟩

theorem cylinderChart (hs : IsBoundaryless S) (hl : IsClosedManifold L)
    (hp : IsEmbeddingIsotopy L S slices) (proj : IsSmooth S L Prod.snd)
    (hd : 5 ≤ d) (u : HandleData.Sphere 2 → N) (hu : IsSmoothEmbedding L T u)
    (v : C(Disk 2,N)) (hv : ∀ x : HandleData.Sphere 2, v ⟨x.val,x.property.le⟩ = u x)
    (ψ : V 2 × V r → N) (chart : openProduct (ambient id) (charts T) ψ)
    (origin : ψ (0,0) = v ⟨0,by simp⟩)
    (start : IsSmoothEmbedding L T (fun x => ψ (x.val,0))) :
    ∃ φ : V 2 × V r → N, openProduct (ambient id) (charts T) φ ∧
      ∀ x : HandleData.Sphere 2, φ (x.val,0) = u x := by
  obtain ⟨f,h₀,h₁⟩ := smoothCylinder proj u hu.1 v hv ψ chart.1.continuous origin start.1
  let B : Body d := { X := N, kind := .euclidean, smooth := T }
  have sep (t : I) (h : t ≠ 0) (k : t ≠ 1) (x y : HandleData.Sphere 2) :
      slices (t,x) ≠ slices (0,y) ∧ slices (t,x) ≠ slices (1,y) :=
    ⟨fun e => h (Subtype.ext (congrArg Prod.fst e)),
     fun e => k (Subtype.ext (congrArg Prod.fst e))⟩
  have a : IsSmoothEmbedding L T (fun x => f.val (slices (0,x))) := by
    rw [show (fun x => f.val (slices (0,x))) = (fun x => ψ (x.val,0)) from funext h₀]
    exact start
  have b : IsSmoothEmbedding L T (fun x => f.val (slices (1,x))) := by
    rw [show (fun x => f.val (slices (1,x))) = u from funext h₁]
    exact hu
  obtain ⟨φ,c,e⟩ := sweepChart (B := B) hs (intrinsicBoundary_euclidean T) hl hd slices
    hp sep f a b ψ chart (fun x => (h₀ x).symm)
  exact ⟨φ,c,fun x => (e x).trans (h₁ x)⟩


open ProductData Filter RegularLevels

/-- The projection is a smooth left inverse, so every time slice is immersive. -/
private theorem sliceEmbedding (hl : IsClosedManifold L)
    (proj : IsSmooth S L Prod.snd) (t : I)
    (sm : IsSmooth L S (fun x => slices (t,x))) :
    IsSmoothEmbedding L S (fun x => slices (t,x)) := by
  let := hl.1
  apply ProperEmbedding.compact_injective_immersion L S _ sm (fun _ _ e => congrArg Prod.snd e)
  intro x
  obtain ⟨c,hc,hx⟩ := L.smoothStructure.property.1.1 x
  obtain ⟨a,ha,hy⟩ := S.smoothStructure.property.1.1 (slices (t,x))
  apply (MapClasses.chart_invariants L S _ (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top sm)
    x c a hc ha hx hy).2.1.mpr
  have eq := FiniteRegularity.chartDerivative_comp ⊤ le_top c a c (fun x => slices (t,x))
    Prod.snd x hx (sm x).1 ((sm x).2 c hc a ha hx hy) ((proj _).2 a ha c hc hy hx)
  change FiniteRegularityData.chartDerivative c c id x = _ at eq
  rw [FiniteRegularity.chartDerivative_id c x hx] at eq
  intro v w h
  exact (show v = w by
    have e := congrArg (fun D : ModelData.Euclidean 1 →L[ℝ] ModelData.Euclidean 1 => D v) eq
    have e' := congrArg (fun D : ModelData.Euclidean 1 →L[ℝ] ModelData.Euclidean 1 => D w) eq
    exact e.trans ((congrArg (FiniteRegularityData.chartDerivative a c Prod.snd (slices (t,x))) h).trans e'.symm))

set_option maxHeartbeats 800000 in
theorem cylinderStructure (L : Manifold 1 .euclidean (HandleData.Sphere 2))
    (hl : IsClosedManifold L) :
    ∃ S : Manifold 2 .euclidean Cylinder, IsEmbeddingIsotopy L S slices ∧ IsSmooth S L Prod.snd := by
  let e : ℝ ≃L[ℝ] ModelData.Euclidean 1 := ContinuousLinearEquiv.ofFinrankEq (by simp [ModelData.Euclidean])
  let c : ModelChart 1 .euclidean ℝ :=
    (e.toHomeomorph.trans (Homeomorph.Set.univ _).symm).toOpenPartialHomeomorph
  let D := singleChartManifold c rfl
  obtain ⟨C⟩ := exists_euclidean_productCoordinates 1 1
  obtain ⟨S,_,hS⟩ := exists_product_smoothManifold D L C
  have mem (a) (ha : a ∈ L.smoothStructure.val) :
      productChart C c a ∈ S.smoothStructure.val := by
    rw [hS]
    exact subset_maximalExtension (productAtlas_isContDiffAtlas C _ _ _
      D.smoothStructure.property.1 L.smoothStructure.property.1)
      ⟨c,singleChartManifold_chart_mem c rfl,a,ha,rfl⟩
  have src (a : ModelChart 1 .euclidean (HandleData.Sphere 2)) (p : Cylinder)
      (h : p.2 ∈ a.source) : p ∈ (productChart C c a).source := by
    rw [productChart_source]
    exact ⟨trivial,h⟩
  have proj : IsSmooth S L Prod.snd := by
    intro p
    obtain ⟨a,ha,hp⟩ := L.smoothStructure.property.1.1 p.2
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
      L.smoothStructure.property.1 Prod.snd p).mpr
    refine ⟨continuousAt_snd,_,mem a ha,a,ha,src a p hp,hp,univ,isOpen_univ,trivial,
      fun z => (C.linearEquiv.symm z).2,C.linearEquiv.symm.contDiff.snd.contDiffOn,?_⟩
    exact Eventually.of_forall fun y =>
      congrArg Prod.snd (C.linearEquiv.symm_apply_apply ((c y.1).val,(a y.2).val))
  have cont : Continuous slices := by unfold slices; fun_prop
  refine ⟨S,⟨⟨cont,?_⟩,?_⟩,proj⟩
  · intro z a ha b hb hx hy
    obtain ⟨U,ho,hu,G,hg,eq⟩ :=
      (manifoldContDiff_id ⊤ _ S.smoothStructure.property.1 (slices z)).2
        _ (mem a ha) b hb (src a (slices z) hx) hy
    let J := fun p : ℝ × Euclidean 1 => C.linearEquiv (e p.1,p.2)
    have cj : ContDiff ℝ (⊤ : ℕ∞) J :=
      C.linearEquiv.contDiff.comp ((e.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    exact ⟨J ⁻¹' U,ho.preimage cj.continuous,hu,G ∘ J,hg.comp cj.contDiffOn (fun _ h => h),
      eq.comp_tendsto (cont.continuousAt (x := z))⟩
  · intro t
    apply sliceEmbedding hl proj
    intro x
    obtain ⟨a,ha,hx⟩ := L.smoothStructure.property.1.1 x
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ L.smoothStructure.property.1
      S.smoothStructure.property.1 _ x).mpr
    exact ⟨(cont.comp (continuous_const.prodMk continuous_id)).continuousAt,
      a,ha,_,mem a ha,hx,src a (slices (t,x)) hx,univ,isOpen_univ,trivial,
      fun y => C.linearEquiv (e t.val,y),
      (C.linearEquiv.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffOn,
      Eventually.of_forall fun _ => rfl⟩

end Cylinder

section Plots
open SmoothManifolds Filter
variable {X : Type} {N : Type u} [TopologicalSpace X] [TopologicalSpace N]
  {S : Manifold 1 .euclidean X} {T : Manifold d .euclidean N} {f : X → N}

/-- Recover the source coordinate on a subset of the target coordinate
space. The arbitrary subset quantifier in matchesAt matters here. -/
private theorem recoverCoordinate (emb : IsEmbedding f)
    (plots : ∀ z, matchesAt (charts S) (charts T) f z)
    {x : X} {a b} (ha : a ∈ S.smoothStructure.val) (hb : b ∈ T.smoothStructure.val)
    (hx : x ∈ a.source) (hy : f x ∈ b.source) :
    ∃ G : ModelData.Euclidean d → ModelData.Euclidean 1,
      DifferentiableAt ℝ G (b (f x)).val ∧
      (fun y => G (b (f y)).val) =ᶠ[𝓝 x] fun y => (a y).val := by
  let U := f ⁻¹' b.source
  let i : U → ModelData.Euclidean d := fun y => (b (f y.val)).val
  have ci : Continuous i := continuous_iff_continuousAt.mpr fun y =>
    continuousAt_subtype_val.comp ((b.continuousAt y.property).comp (f := f ∘ (Subtype.val : U → X))
      (emb.continuous.comp continuous_subtype_val).continuousAt)
  have inj : Function.Injective i := fun y z e =>
    Subtype.ext (emb.injective (b.injOn y.property z.property (Subtype.ext e)))
  let e := Equiv.ofInjective i inj
  let p : range i → X := Subtype.val ∘ e.symm
  let z := e ⟨x,hy⟩
  have eq (w) : (b (f (p w))).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
  have m (w) : f (p w) ∈ b.source := (e.symm w).property
  have cp : Continuous (f ∘ p) := by
    let j := fun w => b (f (p w))
    have cj : Continuous j := IsInducing.subtypeVal.continuous_iff.mpr
      (continuous_subtype_val.congr fun w => (eq w).symm)
    exact (b.continuousOn_invFun.comp_continuous cj (fun w => b.map_source (m w))).congr
      (fun w => b.left_inv (m w))
  have test : charts T (range i) (f ∘ p) z :=
    (DGlue.testChart T hb _ _ z (m z)).mpr ⟨cp.continuousAt,univ,isOpen_univ,trivial,
      id,contDiffOn_id,Eventually.of_forall fun w => (eq w).symm⟩
  have src := (plots _ d _ p z rfl).mpr test
  have pe (y : U) : p (e y) = y.val := congrArg Subtype.val (e.symm_apply_apply y)
  obtain ⟨V,ho,hv,G,dG,hG⟩ := src.2 a ha (by rw [show p z = x from pe _]; exact hx)
  refine ⟨G,(dG.contDiffAt (ho.mem_nhds hv)).differentiableAt (by simp),?_⟩
  have ce : Continuous e := IsInducing.subtypeVal.continuous_iff.mpr ci
  have ev := (ce.continuousAt (x := (⟨x,hy⟩ : U))).eventually hG
  rw [IsInducing.subtypeVal.nhds_eq_comap,Filter.eventually_comap] at ev
  filter_upwards [ev,(b.open_source.preimage emb.continuous).mem_nhds hy] with y he h
  exact (he ⟨y,h⟩ rfl).trans (congrArg (fun t => (a t).val) (pe ⟨y,h⟩))

theorem circleEmbedding (emb : IsEmbedding f)
    (plots : ∀ z, matchesAt (charts S) (charts T) f z) :
    IsSmoothEmbedding S T f := by
  have sm : IsSmooth S T f := by
    intro x
    refine ⟨emb.continuous.continuousAt,?_⟩
    intro a ha b hb hx hy
    have src : charts S (ModelData.modelSet 1 .euclidean) a.symm (a x) :=
      (DGlue.testChart S ha _ _ _ (a.map_target (a.map_source hx))).mpr
        ⟨a.symm.continuousAt (a.map_source hx),univ,isOpen_univ,trivial,id,contDiffOn_id,
          (a.open_target.eventually_mem (a.map_source hx)).mono fun y h =>
            congrArg Subtype.val (a.right_inv h).symm⟩
    have dst := (plots _ 1 _ a.symm (a x) rfl).mp src
    obtain ⟨U,ho,hu,F,dF,hF⟩ := dst.2 b hb (by simpa [Function.comp_apply,a.left_inv hx] using hy)
    refine ⟨U,ho,hu,F,dF,?_⟩
    filter_upwards [(a.continuousAt hx).eventually hF,a.open_source.eventually_mem hx] with y he h
    exact he.trans (congrArg (fun t => (b (f t)).val) (a.left_inv h))
  refine ⟨sm,emb.injective,?_,emb.toHomeomorph,fun _ => rfl⟩
  intro x
  obtain ⟨a,ha,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨b,hb,hy⟩ := T.smoothStructure.property.1.1 (f x)
  apply (MapClasses.chart_invariants S T f (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top sm)
    x a b ha hb hx hy).2.1.mpr
  obtain ⟨G,dG,hG⟩ := recoverCoordinate emb plots ha hb hx hy
  obtain ⟨F,dF,hF⟩ := FiniteRegularity.chartDerivative_exists ⊤ le_top a b f x
    ((sm x).2 a ha b hb hx hy)
  have diff : DifferentiableAt ℝ G (F (a x).val) := hF.eq_of_nhds.symm ▸ dG
  have inv := FiniteRegularity.extension_independence a (fun t => (a t).val) x hx _ _
    ⟨G ∘ F,diff.hasFDerivAt.comp _ dF,(hF.fun_comp G).trans hG⟩
    ⟨id,hasFDerivAt_id _,.rfl⟩
  have left : Function.LeftInverse (fderiv ℝ G (F (a x).val))
      (FiniteRegularityData.chartDerivative a b f x) := fun v =>
    congrArg (fun D : ModelData.Euclidean 1 →L[ℝ] ModelData.Euclidean 1 => D v) inv
  exact left.injective

end Plots

section Level
open SmoothManifolds RegularLevels Filter
variable {X : Type u} [TopologicalSpace X] {i : ModelKind}

/- Intrinsic plots of a regular scalar fiber in the interior. -/
set_option maxHeartbeats 900000 in
theorem fiberPlots (S : Manifold (d+1) i X) (h : X → ℝ) (t : ℝ)
    (ch : Continuous h)
    (ext : ∀ x, ∃ c g, IsChartExtension S h x c g ∧
      (h x = t → fderiv ℝ g (c x).val ≠ 0))
    (bd : ∀ x, h x = t → x ∉ boundary S) :
    ∃ T : Manifold d .euclidean (level h t),
      ∀ x, matchesAt (charts T) (charts S) Subtype.val x := by
  let e : ℝ ≃L[ℝ] ModelData.Euclidean 1 := ContinuousLinearEquiv.ofFinrankEq (by simp [ModelData.Euclidean])
  let b : ModelChart 1 .euclidean ℝ :=
    (e.toHomeomorph.trans (Homeomorph.Set.univ _).symm).toOpenPartialHomeomorph
  let R := singleChartManifold b rfl
  have hb : b ∈ R.smoothStructure.val := singleChartManifold_chart_mem b rfl
  have sm : IsSmooth S R h := by
    intro x
    obtain ⟨c,g,⟨hc,hx,U,ho,hu,dg,eg⟩,_⟩ := ext x
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
      R.smoothStructure.property.1 h x).mpr
    exact ⟨ch.continuousAt,c,hc,b,hb,hx,trivial,U,ho,hu,e ∘ g,
      e.contDiff.comp_contDiffOn dg,eg.fun_comp e⟩
  have reg : MapClassData.IsRegularValue S R h t := by
    intro x eq
    obtain ⟨c,g,⟨hc,hx,U,ho,hu,dg,eg⟩,ne⟩ := ext x
    apply (MapClasses.chart_invariants S R h (manifoldContDiff_of_le ⊤ 1 _ _ _ le_top sm)
      x c b hc hb hx trivial).2.2.mpr
    let A := fderiv ℝ g (c x).val
    have de : FiniteRegularityData.chartDerivative c b h x = e.toContinuousLinearMap.comp A :=
      FiniteRegularity.coordinateDerivative_eq c _ x hx _
        ⟨e ∘ g,e.hasFDerivAt.comp _
          ((dg.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt,eg.fun_comp e⟩
    rw [de]
    obtain ⟨v,hv⟩ : ∃ v, A v ≠ 0 := by
      by_contra! z
      exact ne eq (ContinuousLinearMap.ext z)
    intro y
    refine ⟨(e.symm y / A v) • v,?_⟩
    change e (A (_ • v)) = y
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv,e.apply_symm_apply]
  obtain ⟨B,hB⟩ := BoundaryRegularLevels.natural_boundary_exists S
  obtain ⟨P,hP,bP,_⟩ := BoundaryRegularLevels.regular_fiber_structure S R h B hB
    (intrinsicBoundary_euclidean R) sm t reg (fun x hx => (bd _ hx x.property).elim)
  have emp : IsBoundaryless P := bP.trans (eq_empty_iff_forall_notMem.mpr
    (fun x => bd x.val x.property))
  obtain ⟨T,hPT,hTP⟩ := exists_boundaryless_euclidean_smoothManifold P emp
  let Y : Body d := {X := level h t,kind := i,smooth := P}
  let Z : Body d := {X := level h t,kind := .euclidean,smooth := T}
  let W : Body (d+1) := {X := X,kind := i,smooth := S}
  have m := (Surgery.Strip.embeddingPlots (A := Y) (B := W) (i := Subtype.val) hP).2
  refine ⟨T,?_⟩
  intro x n s f z hz
  exact Iff.trans ⟨fun h => CollarMotion.smoothPlot (A := Z) (B := Y) hTP h,
    fun h => CollarMotion.smoothPlot (A := Y) (B := Z) hPT h⟩ (m x n s f z hz)

theorem interiorLevel {t : ℝ} (ht : t ∈ Ioo 0 1) (reg : regular C H.h t t) :
    ∃ T : Manifold d .euclidean (level H.h t),
      ∀ x, matchesAt (charts T) (charts C.W.smooth) Subtype.val x := by
  apply fiberPlots C.W.smooth H.h t
  · exact continuous_iff_continuousAt.mpr fun x => (continuous_apply (0 : Fin 1)).continuousAt.comp (H.morse.1 x).1
  · intro x
    obtain ⟨c,hc,hx⟩ := C.W.smooth.smoothStructure.property.1.1 x
    obtain ⟨U,ho,hu,G,dG,eG⟩ := (H.morse.1 x).2 c hc hx
    let g := fun z => G z 0
    have hg : IsChartExtension C.W.smooth H.h x c g :=
      ⟨hc,hx,U,ho,hu,(contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).comp_contDiffOn dG,
       eG.mono fun _ e => congrFun e 0⟩
    exact ⟨c,g,hg,fun e bad => reg x ⟨e.ge,e.le⟩ ⟨c,g,hg,bad⟩⟩
  · intro x e hx
    rw [← C.ends,← H.bottom,← H.top] at hx
    exact hx.elim (fun h => ht.1.ne (h.symm.trans e)) (fun h => ht.2.ne (e.symm.trans h))

end Level

section Coordinates
open SmoothManifolds Filter RegularLevels
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Type*}
  {s : Set (ModelData.Euclidean n)} {p : s → X} {x : s} {j : X → E}

theorem mapAmbientOn (h : ambient j s p x) (g : E → F) {O : Set E}
    (ho : IsOpen O) (m : j (p x) ∈ O) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g O) :
    ambient (g ∘ j) s p x := by
  obtain ⟨U,o,u,f,df,e⟩ := h
  exact ⟨_,df.continuousOn.isOpen_inter_preimage o ho,⟨u,
    show f x.val ∈ O from (show f x.val = j (p x) from e.eq_of_nhds).symm ▸ m⟩,
    g ∘ f,hg.comp_inter df,e.fun_comp g⟩

theorem mapAmbient (h : ambient j s p x) (g : E → F)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ambient (g ∘ j) s p x :=
  mapAmbientOn h g isOpen_univ trivial hg.contDiffOn

theorem circleStructure :
    ∃ L : Manifold 1 .euclidean (HandleData.Sphere 2), IsClosedManifold L ∧
      ∀ x, matchesAt (ambient Subtype.val) (charts L) id x := by
  let e : V 2 ≃L[ℝ] ModelData.Euclidean 2 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [V,ModelData.Euclidean])
  let a : ModelChart 2 .euclidean (V 2) :=
    (e.toHomeomorph.trans (Homeomorph.Set.univ _).symm).toOpenPartialHomeomorph
  let A := singleChartManifold a rfl
  have ha : a ∈ A.smoothStructure.val := singleChartManifold_chart_mem a rfl
  let h : V 2 → ℝ := fun x => ‖x‖^2
  have ext (x : V 2) : ∃ c g, IsChartExtension A h x c g ∧
      (h x = 1 → fderiv ℝ g (c x).val ≠ 0) := by
    refine ⟨a,h ∘ e.symm,⟨ha,trivial,univ,isOpen_univ,trivial,
      (e.symm.contDiff.norm_sq ℝ).contDiffOn,
      Eventually.of_forall fun y => congrArg h (e.symm_apply_apply y)⟩,?_⟩
    intro hx bad
    change fderiv ℝ (h ∘ e.symm) (e x) = 0 at bad
    have der : fderiv ℝ h x = 0 := by
      have dh : ContDiff ℝ (⊤ : ℕ∞) h := contDiff_norm_sq ℝ
      have eq := fderiv_comp x ((dh.comp e.symm.contDiff).differentiable (by simp) _) e.differentiableAt
      rw [show (h ∘ e.symm) ∘ e = h from funext fun y => congrArg h (e.symm_apply_apply y),bad] at eq
      exact eq
    unfold h at der hx
    rw [fderiv_norm_sq_apply] at der
    have q := DFunLike.congr_fun der x
    simp [hx] at q
  have m : ∀ x, matchesAt (ambient id) (charts A) id x := by
    intro z k s p x _
    refine Iff.trans ?_ (DGlue.testChart A ha _ _ _ (show id (p x) ∈ a.source from trivial)).symm
    constructor
    · intro hp
      refine ⟨?_,mapAmbient hp e e.contDiff⟩
      obtain ⟨U,o,m,f,df,q⟩ := hp
      exact ((df.continuousOn.continuousAt (o.mem_nhds m)).comp continuousAt_subtype_val).congr q
    · rintro ⟨_,q⟩
      have b := mapAmbient q e.symm e.symm.contDiff
      change ambient (e.symm ∘ e) s p x at b
      rwa [show e.symm ∘ e = id from funext e.symm_apply_apply] at b
  have emb : ∃ L : Manifold 1 .euclidean (level h 1),
      ∀ x, matchesAt (charts L) (charts A) Subtype.val x :=
    fiberPlots A h 1 (by unfold h; fun_prop) ext
      (fun x _ => by rw [show boundary A = ∅ from intrinsicBoundary_euclidean A]; simp)
  have equal : level h 1 = {x : V 2 | ‖x‖ = 1} := by
    ext x
    change ‖x‖^2 = 1 ↔ ‖x‖ = 1
    constructor
    · intro k; nlinarith [norm_nonneg x]
    · intro k; rw [k]; norm_num
  rw [equal] at emb
  obtain ⟨L,hL⟩ := emb
  refine ⟨L,⟨?_,intrinsicBoundary_euclidean L⟩,?_⟩
  · have comp : IsCompact {x : V 2 | ‖x‖ = 1} := by
      rw [show {x : V 2 | ‖x‖ = 1} = Metric.sphere 0 1 from ?_]
      · exact isCompact_sphere _ _
      ext x; simp
    exact isCompact_iff_compactSpace.mp comp
  · intro z k s p x _
    exact (m _ k s (Subtype.val ∘ p) x rfl).trans (hL _ k s p x rfl).symm


open Real in
theorem boxChart (a : ModelData.Euclidean d) {O : Set (ModelData.Euclidean d)}
    (ho : O ∈ 𝓝 a) :
    ∃ B : ModelData.Euclidean d → ModelData.Euclidean d,
      IsOpenEmbedding B ∧ B 0 = a ∧ (∀ x, B x ∈ O) ∧
      ContDiff ℝ (⊤ : ℕ∞) B ∧
      ∃ D : ModelData.Euclidean d → ModelData.Euclidean d,
        Function.LeftInverse D B ∧ ContDiffOn ℝ (⊤ : ℕ∞) D (range B) := by
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp ho
  let c := ε / π
  have hc : 0 < c := by unfold c; positivity
  let F : ModelData.Euclidean d → ModelData.Euclidean d := fun x i => arctan (x i)
  let B := fun x => a + c • F x
  have op : IsOpenEmbedding F :=
    IsOpenEmbedding.piMap (A := fun _ : Fin d => ℝ) (B := fun _ => ℝ)
      (f := fun _ => arctan) (fun _ => tanPartialHomeomorph.symm.isOpenEmbedding rfl)
  let D : ModelData.Euclidean d → ModelData.Euclidean d :=
    fun x i => tan ((x i - a i) / c)
  have div (x i) : (B x i - a i) / c = arctan (x i) := by
    simp [B,F,hc.ne']
  refine ⟨B,(Homeomorph.addLeft a).isOpenEmbedding.comp
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenEmbedding.comp op),?_,?_,?_,D,?_,?_⟩
  · have f0 : F 0 = 0 := funext fun _ => arctan_zero
    simp [B,f0]
  · intro x
    apply sub
    rw [Metric.mem_ball,dist_eq_norm,show B x - a = c • F x by simp [B],
      norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    have hF : ‖F x‖ ≤ π/2 := by
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ π/2)).mpr
      intro i
      rw [Real.norm_eq_abs]
      exact (abs_lt.mpr (arctan_mem_Ioo (x i))).le
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hF hc.le)
    rw [show c * (π/2) = ε/2 by unfold c; field_simp]
    linarith
  · have df : ContDiff ℝ (⊤ : ℕ∞) F :=
      contDiff_pi.mpr fun i => Real.contDiff_arctan.comp (contDiff_apply ℝ (fun _ : Fin d => ℝ) i)
    unfold B
    fun_prop
  · intro x
    funext i
    exact (congrArg Real.tan (div x i)).trans (tan_arctan _)
  · apply contDiffOn_pi.mpr
    intro i x hx
    obtain ⟨y,rfl⟩ := hx
    have t : ContDiffAt ℝ (⊤ : ℕ∞) Real.tan ((B y i - a i) / c) :=
      Real.contDiffAt_tan.mpr (by rw [div]; exact (cos_arctan_pos _).ne')
    exact (t.comp (B y) (f := fun x : ModelData.Euclidean d => (x i - a i) / c)
      (by fun_prop)).contDiffWithinAt


set_option maxHeartbeats 800000 in
theorem centeredChart {N : Type u} [TopologicalSpace N] {r : ℕ}
    (T : Manifold d .euclidean N) (dim : d = 2+r) (y : N) :
    ∃ ψ : V 2 × V r → N, openProduct (ambient id) (charts T) ψ ∧ ψ (0,0) = y := by
  let e : (V 2 × V r) ≃L[ℝ] ModelData.Euclidean d :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [V,ModelData.Euclidean,Module.finrank_prod,dim])
  obtain ⟨c,hc,hy⟩ := T.smoothStructure.property.1.1 y
  let i := Homeomorph.Set.univ (ModelData.Euclidean d)
  let a := c.trans i.toOpenPartialHomeomorph
  have src : y ∈ a.source := ⟨hy,trivial⟩
  obtain ⟨B,op,zero,sub,db,D,left,dd⟩ := boxChart (a y) (a.open_target.mem_nhds (a.map_source src))
  let F := B ∘ e
  let ψ := a.symm ∘ F
  have opF : IsOpenEmbedding F := op.comp e.toHomeomorph.isOpenEmbedding
  have opψ : IsOpenEmbedding ψ := by
    let z : V 2 × V r → a.target := fun w => ⟨F w,sub _⟩
    have oz : IsOpenEmbedding z := a.open_target.isOpenEmbedding_subtypeVal.of_comp z opF
    exact a.symm.isOpenEmbedding_restrict.comp oz
  have readBack (w) : (c (ψ w)).val = F w := a.right_inv (sub (e w))
  refine ⟨ψ,⟨opψ,?_⟩,?_⟩
  · intro w n s p x hx
    have h : ψ (p x) ∈ c.source := (a.map_target (sub (e (p x)))).1
    refine Iff.trans ?_ (DGlue.testChart T hc s (ψ ∘ p) x h).symm
    have eq : (fun z => (c z).val) ∘ (ψ ∘ p) = F ∘ p := funext fun z => readBack _
    constructor
    · intro hp
      have cp : ContinuousAt p x := by
        obtain ⟨U,o,m,f,df,q⟩ := hp
        exact ((df.continuousOn.continuousAt (o.mem_nhds m)).comp continuousAt_subtype_val).congr q
      refine ⟨opψ.continuous.continuousAt.comp cp,?_⟩
      obtain ⟨U,o,m,f,df,q⟩ := mapAmbient hp F (db.comp e.contDiff)
      exact ⟨U,o,m,f,df,eq.symm ▸ (show (fun z : s => f z.val) =ᶠ[𝓝 x] F ∘ p from q)⟩
    · rintro ⟨_,h⟩
      have hp : ambient F s p x := by
        obtain ⟨U,o,m,f,df,q⟩ := h
        rw [eq] at q
        exact ⟨U,o,m,f,df,q⟩
      have b := mapAmbientOn hp D op.isOpen_range (mem_range_self (e (p x))) dd
      have k := mapAmbient b e.symm e.symm.contDiff
      have inv : e.symm ∘ D ∘ F = id := funext fun z =>
        (congrArg e.symm (left (e z))).trans (e.symm_apply_apply _)
      rwa [inv] at k
  · change a.symm (B (e 0)) = y
    rw [map_zero,zero,a.left_inv src]

end Coordinates

/-- Transport a centered product chart by an ambient isotopy of circles.
The image of its flat unit disk spans the given parametrized loop, and the
remaining coordinate directions give its full normal framing. -/
theorem spanningChart : spanningChartType.{u} := by
  apply ofInterior
  intro d r C H t dim hd ht reg u emb sm v hv
  obtain ⟨T,hT⟩ := interiorLevel ht reg
  obtain ⟨L,hl,hL⟩ := circleStructure
  obtain ⟨S,hp,proj⟩ := cylinderStructure L hl
  obtain ⟨ψ,chart,origin⟩ := centeredChart T dim (v ⟨0,by simp⟩)
  have hu : IsSmoothEmbedding L T u := by
    apply circleEmbedding emb
    intro z n s p x hx
    exact (hL z n s p x hx).symm.trans
      ((sm z n s p x hx).trans (hT _ n s (u ∘ p) x rfl).symm)
  let j := fun x : HandleData.Sphere 2 => (x.val,(0 : V r))
  have ej : IsEmbedding j := IsEmbedding.of_comp (by unfold j; fun_prop)
    continuous_fst IsEmbedding.subtypeVal
  have init : IsSmoothEmbedding L T (ψ ∘ j) := by
    apply circleEmbedding (chart.1.toIsEmbedding.comp ej)
    intro z n s p x hx
    refine (hL z n s p x hx).symm.trans (Iff.trans ?_
      (chart.2 _ n s (j ∘ p) x rfl))
    constructor
    · intro h
      exact mapAmbient h (fun y => (y,(0 : V r))) (contDiff_id.prodMk contDiff_const)
    · intro h
      exact mapAmbient h Prod.fst contDiff_fst
  obtain ⟨φ,hφ,e⟩ := cylinderChart (SmoothManifolds.intrinsicBoundary_euclidean S)
    hl hp proj hd u hu v hv ψ chart origin init
  refine ⟨φ,⟨hφ.1,?_⟩,e⟩
  intro z n s p x hx
  exact (hφ.2 z n s p x hx).trans (hT _ n s (φ ∘ p) x rfl)

end IndexGeometry.TOP08.TestSpanningChart
