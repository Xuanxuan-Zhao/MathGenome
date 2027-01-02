import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EnergyCommute
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EnergyHorizontal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EnergyVertical
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EnergyDensity

noncomputable section
open scoped Manifold ContDiff Topology ComplexConjugate
open MeasureTheory Set Filter
namespace IndexGeometry.GEO12.EnergyCommute
open CompactProduct LiftBundleGeometry LiftAveraging EnergyHorizontal Sobolev
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

local instance meas (M : Manifold) : MeasurableSpace M := borel M
local instance bor (M : Manifold) : BorelSpace M := ⟨rfl⟩

variable {K : CompactGroup} {F X M : Manifold} {P : Principal K X}
  {r : BaseAction K F} {Z : Associated P r M}
  {E : SmoothBundle X ℂ} {V : SmoothBundle F ℂ} {L : LinearAction r V}

def Sep (C : Coeff Z E L) (i : Fin P.n) (u : E.sections) (v : V.sections)
    (s : C.total.sections) : Prop :=
  (∀ m ∉ Z.region i, s.val m = 0) ∧
  ∀ x (hx : x ∈ P.U i) y, Pure C i x hx y (s.val _) (u.val x) (v.val y)

lemma sep_unique {C : Coeff Z E L} {i : Fin P.n} {u : E.sections} {v : V.sections}
    {s t : C.total.sections} (hs : Sep C i u v s) (ht : Sep C i u v t) : s = t := by
  apply Subtype.ext
  funext m
  by_cases hm : m ∈ Z.region i
  · obtain ⟨x,y,hx,rfl⟩ : ∃ x y, x ∈ P.U i ∧ Z.enter i (x,y) = m :=
      ⟨_,_,hm,Results.enter_leave Z i m hm⟩
    apply (columns C i x hx y y).injective
    funext l
    rw [columns_apply,columns_apply,hs.2 x hx y,ht.2 x hx y]
  · rw [hs.1 m hm,ht.1 m hm]

variable {d : BundleData}

lemma ver_zero (p : Lift d) (i : Fin d.P.n) (s : d.D.total.sections)
    (hs : ∀ m ∉ d.Z.region i, s.val m = 0) :
    ∀ m ∉ d.Z.region i, (p.ver s).val m = 0 := by
  intro m hm
  obtain ⟨q,y,rfl⟩ : ∃ q y, d.Z.pair q y = m := ⟨_,_,d.Z.onto m⟩
  unfold Associated.region at hm
  rw [mem_preimage,d.Z.proj] at hm
  apply (d.W.rows (d.P.π q) q y).injective
  funext j
  obtain ⟨v,hv,he⟩ := p.actions.2 s q (d.P.π q) j
  have hz : v = 0 := by
    apply Subtype.ext
    funext z
    rw [hv,hs _ (by simpa [Associated.region,d.Z.proj] using hm),map_zero]
    rfl
  rw [← he,hz,map_zero,map_zero]
  rfl

lemma ver_sep (p : Lift d) {i : Fin d.P.n} {s : d.D.total.sections}
    {u : d.E.sections} {v : d.V.sections} (hs : Sep d.D i u v s) :
    Sep d.W i u (d.B v) (p.ver s) := by
  refine ⟨ver_zero p i s hs.1,?_⟩
  intro x hx y
  apply pure_of_rows _ _ _ _ _ _ _ _ x
  intro j
  obtain ⟨w,hw,he⟩ := p.actions.2 s (d.P.sec i x) x j
  have e : w = d.E.coord x x (u.val x) j • v := by
    apply Subtype.ext
    funext z
    exact (hw z).trans (pure_rows _ _ _ _ _ _ _ _ (hs.2 x hx z) x j)
  refine (he y).symm.trans ?_
  rw [e,map_smul]
  rfl


local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ :=
  ⟨ContMDiff.clm_apply (ContMDiff.clm_apply
    (contMDiff_const (c := ContinuousLinearMap.mul ℝ ℂ)) contMDiff_fst) contMDiff_snd⟩

def Supported (i : Fin P.n) (u : E.sections) :=
  ∀ x ∉ P.U i, ∀ᶠ z in 𝓝 x, u.val z = 0

lemma sep_exists (C : Coeff Z E L) (i : Fin P.n) (u : E.sections) (v : V.sections)
    (hu : Supported (P := P) i u) : ∃ s, Sep C i u v s := by
  classical
  have aux (m : M) : ∃ w : C.total.fiber m, (m ∉ Z.region i → w = 0) ∧
      ∀ x (hx : x ∈ P.U i) y (e : m = Z.enter i (x,y)),
        Pure C i x hx y (e ▸ w) (u.val x) (v.val y) := by
    by_cases hm : m ∈ Z.region i
    · obtain ⟨x,y,hx,rfl⟩ : ∃ x y, x ∈ P.U i ∧ Z.enter i (x,y) = m :=
        ⟨_,_,hm,Results.enter_leave Z i m hm⟩
      refine ⟨(C.rows x (P.sec i x) y).symm (fun k => E.coord x x (u.val x) k • v.val y),
        fun h => (h hm).elim,?_⟩
      intro a ha b e
      have ex := congrArg Z.base e
      rw [Results.enter_base Z i x hx,Results.enter_base Z i a ha] at ex
      subst a
      have ey : y = b := Z.inj (P.sec i x) e
      subst b
      apply pure_of_rows _ _ _ _ _ _ _ _ x
      intro k
      exact congrFun ((C.rows x (P.sec i x) y).apply_symm_apply (fun j => E.coord x x (u.val x) j • v.val y)) k
    · refine ⟨0,fun _ => rfl,?_⟩
      intro x hx y e
      exact (hm (by rw [e]; change Z.base _ ∈ P.U i; rwa [Results.enter_base Z i x hx])).elim
  choose s hs using aux
  have pure (x) (hx : x ∈ P.U i) y : Pure C i x hx y (s _) (u.val x) (v.val y) :=
    (hs _).2 x hx y rfl
  refine ⟨⟨s,?_⟩,fun m => (hs m).1,pure⟩
  intro c j
  apply contMDiffOn_of_locally_contMDiffOn
  intro m _
  by_cases hm : m ∈ Z.region i
  · let a := Z.base m
    let b := Z.read i m
    let U := Z.region i ∩ Z.leave i ⁻¹' (E.patch a ×ˢ V.patch b)
    have ho : IsOpen U := (Results.leave_smooth Z i).continuousOn.isOpen_inter_preimage
      (Results.region_open Z i) ((E.opened a).prod (V.opened b))
    refine ⟨U,ho,⟨hm,E.covers a,V.covers b⟩,?_⟩
    let S := (univ ∩ C.total.patch c) ∩ U
    let B := fun (p : X × F) w => C.total.coord c _ ((C.frame a b (P.sec i p.1) p.2).symm w) j
    have hl : ContMDiffOn M.model (X.model.prod F.model) ∞ (Z.leave i) S :=
      (Results.leave_smooth Z i).mono fun _ h => h.2.1
    have hb (w) : ScalarOn M S (fun z => B (Z.leave i z) w) := by
      apply ((Results.compatible Z C i a b c).2 w j).comp hl
      intro z hz
      refine ⟨hz.2.1,hz.2.2.1,hz.2.2.2,?_⟩
      rw [Results.enter_leave Z i z hz.2.1]
      exact hz.1.2
    let D := fun (k : Fin E.rank) (l : Fin V.rank) =>
      (Pi.single k (Pi.single l (1 : ℂ)) : Fin E.rank → Fin V.rank → ℂ)
    let W := fun (p : X × F) k l => E.coord a p.1 (u.val p.1) k * V.coord b p.2 (v.val p.2) l
    have he (x) (hx : x ∈ P.U i) y :
        C.total.coord c _ (s (Z.enter i (x,y))) j =
          ∑ k, ∑ l, W (x,y) k l * B (x,y) (D k l) := by
      have hw : C.frame a b (P.sec i x) y (s _) = W (x,y) := by
        funext k l
        change V.coord b y (rows C i x y a (s _) k) l = _
        rw [pure_rows _ _ _ _ _ _ _ _ (pure x hx y),map_smul]
        rfl
      have de : W (x,y) = ∑ k, ∑ l, W (x,y) k l • D k l := by
        funext k l
        simp only [D,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,ite_apply,Pi.zero_apply]
        simp
      have h : C.total.coord c _ (s (Z.enter i (x,y))) j = B (x,y) (W (x,y)) := by
        simp only [B,← hw,LinearEquiv.symm_apply_apply]
        rfl
      rw [h]
      conv_lhs => arg 2; rw [de]
      simp only [B,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine ContMDiffOn.congr (f := fun z => ∑ k, ∑ l,
      W (Z.leave i z) k l * B (Z.leave i z) (D k l)) ?_ ?_
    · exact contMDiffOn_finsetSum fun k _ => contMDiffOn_finsetSum fun l _ =>
        (((u.property a k).comp (contMDiff_fst.comp_contMDiffOn hl) (fun _ h => ⟨trivial,h.2.2.1⟩)).mul
          ((v.property b l).comp (contMDiff_snd.comp_contMDiffOn hl) (fun _ h => ⟨trivial,h.2.2.2⟩))).mul (hb _)
    · intro z hz
      exact (congrArg (fun t => C.total.coord c t (s t) j)
        (Results.enter_leave Z i z hz.2.1).symm).trans (he (Z.base z) hz.2.1 (Z.read i z))
  · obtain ⟨U,hU,ho,hm'⟩ := mem_nhds_iff.mp
      (Z.baseSmooth.continuous.continuousAt.eventually (hu _ hm))
    refine ⟨U,ho,hm',ContMDiffOn.congr (contMDiffOn_const (c := (0 : ℂ))) ?_⟩
    intro z hz
    have h : s z = 0 := by
      by_cases hr : z ∈ Z.region i
      · have h0 : u.val (Z.base z) = 0 := hU hz.2
        obtain ⟨x,y,hx,rfl⟩ : ∃ x y, x ∈ P.U i ∧ Z.enter i (x,y) = z :=
          ⟨_,_,hr,Results.enter_leave Z i z hr⟩
        rw [Results.enter_base Z i x hx] at h0
        apply (columns C i x hx y y).injective
        funext l
        rw [columns_apply,pure x hx y,h0,smul_zero,map_zero]
        rfl
      exact (hs z).1 hr
    simp [h]

def scale (f : X → ℝ) (hf : ScalarOn X univ f) (u : E.sections) : E.sections :=
  ⟨fun x => (f x : ℂ) • u.val x,by
    intro a j
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    have hc : ScalarOn X univ (fun z => (f z : ℂ)) :=
      ContMDiffOn.clm_apply (contMDiffOn_const (c := Complex.ofRealCLM)) hf
    exact (hc.mono inter_subset_left).mul (u.property a j)⟩

def cut (P : Principal K X) (i : Fin P.n) (u : E.sections) :=
  scale (P.φ i) (P.scalar i) u

lemma cut_supp (P : Principal K X) (i : Fin P.n) (u : E.sections) :
    Supported (P := P) i (cut P i u) := by
  intro x hx
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (fun h => P.supp i h) hx)] with z hz
  change P.φ i z = 0 at hz
  simp [cut,scale,hz]

lemma hor_sep {i : Fin d.P.n} {u : d.E.sections} {v : d.V.sections}
    {s : d.D.total.sections} {t : d.H.total.sections}
    (hs : Sep d.D i u v s)
    (ht : Sep d.H i (cut d.P i (d.A (cut d.P i u))) v t) :
    HorizontalFormula d d.A s t i := by
  refine ⟨ht.1,?_⟩
  intro y b l
  refine ⟨d.V.coord b y (v.val y) l • cut d.P i u,?_,?_⟩
  · intro x hx
    change d.V.coord b y (v.val y) l • (cut d.P i u).val x = _
    rw [(cut_supp d.P i u x hx).self_of_nhds,smul_zero]
  · intro x hx
    rw [hs.2 x hx y,ht.2 x hx y,map_smul]
    constructor <;> exact smul_comm _ _ _

lemma realize (x : X) (w : E.fiber x) (U : Set X) (hU : U ∈ 𝓝 x) :
    ∃ u : E.sections, u.val x = w ∧ ∀ z ∉ U, ∀ᶠ t in 𝓝 z, u.val t = 0 := by
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := X.model) x).mem_iff.mp
    (inter_mem hU ((E.opened x).mem_nhds (E.covers x)))
  let u := fun z => (b z : ℂ) • (E.coord x z).symm (E.coord x x w)
  have hz (z) (h : z ∉ tsupport b) : ∀ᶠ t in 𝓝 z, u t = 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with t ht
    change b t = 0 at ht
    simp [u,ht]
  have hu : E.SectionOn univ u := by
    intro a j z h
    apply ContMDiffAt.contMDiffWithinAt
    by_cases he : z ∈ tsupport b
    · have ht := (E.transition a x (E.coord x x w) j z ⟨h.2,(hb he).2⟩).contMDiffAt
        (((E.opened a).inter (E.opened x)).mem_nhds ⟨h.2,(hb he).2⟩)
      have hc : ContMDiffAt X.model 𝓘(ℝ, ℂ) ∞ (fun t => (b t : ℂ)) z :=
        ContMDiffAt.clm_apply (contMDiffAt_const (c := Complex.ofRealCLM)) b.contMDiffAt
      simp only [u,map_smul,Pi.smul_apply,smul_eq_mul]
      exact hc.mul ht
    · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hz z he] with t ht
      simp [ht]
  exact ⟨⟨u,hu⟩,by simp [u],fun z h => hz z (fun e => h (hb e).1)⟩

section
variable {C : Coeff Z E L} {i : Fin P.n} {δ : PositiveDensity M}
    (hM : Closed M) (μ : DensityMeasure δ) (g : C.total.Metric)
include hM

lemma detect (s : C.total.sections)
    (orth : ∀ (u : E.sections) (v : V.sections) (t : C.total.sections),
      Sep C i u v t → l2Pair μ g univ s.val t.val = 0)
    (u : E.sections) (v : V.sections) (t : C.total.sections) (ht : Sep C i u v t)
    (x : X) (hx : x ∈ P.U i) (y : F) :
    (point g s t (Z.enter i (x,y))).re ≤ 0 := by
  by_contra! hp
  have hc := Complex.continuous_re.comp (pointCont g s t)
  have he := (Results.enter_smooth Z i).continuousOn.continuousAt
    (((P.opened i).prod isOpen_univ).mem_nhds (show (x,y) ∈ P.U i ×ˢ univ from ⟨hx,trivial⟩))
  obtain ⟨A,hA,B,hB,hpos⟩ := mem_prod_iff.mp (show
      {p : X × F | 0 < (point g s t (Z.enter i p)).re} ∈ 𝓝 x ×ˢ 𝓝 y by
    rw [← nhds_prod_eq]
    exact (hc.continuousAt.comp he).preimage_mem_nhds (Ioi_mem_nhds hp))
  obtain ⟨a,_,ha⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := X.model) x).mem_iff.mp
    (inter_mem hA ((P.opened i).mem_nhds hx))
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := F.model) y).mem_iff.mp hB
  let U := scale a a.contMDiff.contMDiffOn u
  let W := scale b b.contMDiff.contMDiffOn v
  have hU : Supported (P := P) i U := by
    intro z hz
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
      (show z ∉ tsupport a from fun e => hz (ha e).2)] with q hq
    change a q = 0 at hq
    simp [U,scale,hq]
  obtain ⟨w,hw⟩ := sep_exists C i U W hU
  have value (z) (hz : z ∈ P.U i) (q : F) :
      (point g s w (Z.enter i (z,q))).re =
        (a z * b q) * (point g s t (Z.enter i (z,q))).re := by
    have ew : w.val (Z.enter i (z,q)) =
        ((a z * b q : ℝ) : ℂ) • t.val (Z.enter i (z,q)) := by
      apply (columns C i z hz q q).injective
      rw [map_smul]
      funext j
      rw [Pi.smul_apply,columns_apply,columns_apply,hw.2 z hz q,ht.2 z hz q]
      simp only [U,W,scale,map_smul,Pi.smul_apply,Complex.ofReal_mul,smul_eq_mul,smul_smul]
      ring_nf
    rw [point,ew,← realMove,g.linear,Complex.re_ofReal_mul]
    rfl
  have hn : 0 ≤ fun m => (point g s w m).re := by
    intro m
    change 0 ≤ (point g s w m).re
    by_cases hm : m ∈ Z.region i
    · obtain ⟨z,q,hz,rfl⟩ : ∃ z q, z ∈ P.U i ∧ Z.enter i (z,q) = m :=
        ⟨_,_,hm,Results.enter_leave Z i m hm⟩
      rw [value z hz q]
      by_cases ha' : a z = 0
      · simp [ha']
      by_cases hb' : b q = 0
      · simp [hb']
      exact mul_nonneg (mul_nonneg a.nonneg b.nonneg) (le_of_lt
        (hpos (show (z,q) ∈ A ×ˢ B from ⟨(ha (subset_tsupport _ ha')).1,hb (subset_tsupport _ hb')⟩)))
    · rw [point,hw.1 m hm,zeroR,Complex.zero_re]
  letI := EnergyDensity.positive_open hM δ μ
  have hi := pointInt g hM μ s w
  have pos := integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp (pointCont g s w)) hi.re hn
    (show (point g s w (Z.enter i (x,y))).re ≠ 0 by rw [value x hx y]; simpa using hp.ne')
  have eq := orth U W w hw
  rw [l2Pair,Measure.restrict_univ] at eq
  have er := integral_re hi
  change (∫ m, (point g s w m).re ∂μ.μ) = (∫ m, point g s w m ∂μ.μ).re at er
  change (∫ m, point g s w m ∂μ.μ) = 0 at eq
  rw [eq,Complex.zero_re] at er
  exact pos.ne' er

lemma separate (s t : C.total.sections)
    (hs : ∀ m ∉ Z.region i, s.val m = 0) (ht : ∀ m ∉ Z.region i, t.val m = 0)
    (pair : ∀ (u : E.sections) (v : V.sections) (w : C.total.sections),
      Sep C i u v w → l2Pair μ g univ s.val w.val = l2Pair μ g univ t.val w.val) :
    s = t := by
  let f := s - t
  have orth (u : E.sections) (v : V.sections) (w : C.total.sections) (hw : Sep C i u v w) :
      l2Pair μ g univ f.val w.val = 0 := by
    have eq := pair u v w hw
    have en : point g f w = point g s w - point g t w := by
      funext z
      exact map_sub (AddMonoidHom.mk' (fun a => g.h z a (w.val z)) (fun a b => g.add z a b _))
        (s.val z) (t.val z)
    simp only [l2Pair,Measure.restrict_univ] at eq ⊢
    change (∫ z, point g f w z ∂μ.μ) = 0
    rw [en,integral_sub' (pointInt g hM μ s w) (pointInt g hM μ t w)]
    exact sub_eq_zero.mpr eq
  apply Subtype.ext
  funext m
  by_cases hm : m ∈ Z.region i
  · obtain ⟨x,y,hx,rfl⟩ : ∃ x y, x ∈ P.U i ∧ Z.enter i (x,y) = m :=
      ⟨_,_,hm,Results.enter_leave Z i m hm⟩
    apply sub_eq_zero.mp
    change f.val (Z.enter i (x,y)) = 0
    by_contra hn
    have hp : 0 < (g.h _ (f.val _) (f.val (Z.enter i (x,y)))).re := g.positive _ _ hn
    let R := columns C i x hx y y
    let z := f.val (Z.enter i (x,y))
    let part := fun j => R.symm (fun l => (Pi.single j 1 : Fin V.rank → ℂ) l • R z j)
    have hpart (j) : (g.h _ z (part j)).re ≤ 0 := by
      obtain ⟨u,hu,hU⟩ := realize (E := E) x (R z j) _ ((P.opened i).mem_nhds hx)
      obtain ⟨v,hv,_⟩ := realize (E := V) y (basisVector V y j) univ univ_mem
      obtain ⟨w,hw⟩ := sep_exists C i u v hU
      have e : w.val (Z.enter i (x,y)) = part j := by
        apply R.injective
        funext l
        change columns C i x hx y y _ l = R (R.symm _) l
        rw [columns_apply,hw.2 x hx y,hu,hv,LinearEquiv.apply_symm_apply]
        simp [basisVector]
      rw [← e]
      exact detect hM μ g f orth u v w hw x hx y
    have ez : z = ∑ j, part j := expand_fiber R z
    change 0 < (g.h _ z z).re at hp
    have eq := congrArg (g.h _ z) ez
    rw [sumR] at eq
    rw [eq,Complex.re_sum] at hp
    exact hp.not_ge (Finset.sum_nonpos fun j _ => hpart j)
  · rw [hs m hm,ht m hm]
end

lemma flipPair {E T : SmoothBundle M ℂ} {δ : PositiveDensity M} {μ : DensityMeasure δ}
    {g : E.Metric} {l : T.Metric} {a b : E.sections} {s t : T.sections}
    (e : l2Pair μ g univ a.val b.val = l2Pair μ l univ s.val t.val) :
    l2Pair μ g univ b.val a.val = l2Pair μ l univ t.val s.val := by
  rw [← OrderChange.conjugatePair μ g a b,← OrderChange.conjugatePair μ l s t,e]

theorem commute : Spec.commute := by
  intro d c hc p δ μ prod u v h k hu hv hh hk
  obtain ⟨H,J⟩ := EnergyHorizontal.localized c hc p μ prod u v h k hu hv hh hk
  obtain ⟨B,D⟩ := EnergyVertical.adjunction c hc p μ prod u v h k hu hv hh hk
  have hm := Results.closed d.Z d.hX d.hF
  constructor
  · intro y
    obtain ⟨s,es,hs⟩ := p.mp.actions.1 (p.mm.ver y)
    obtain ⟨r,er,hr⟩ := p.mm.actions.1 y
    rw [es,er,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply separate (C := d.D) (i := i) hm μ u (s i) (p.pm.ver (r i))
      (hs i).1 (ver_zero p.pm i (r i) (hr i).1)
    intro a b w hw
    obtain ⟨t,ht⟩ := sep_exists d.H i (cut d.P i (d.A (cut d.P i a))) b (cut_supp _ _ _)
    have ht' := hor_sep (d := d) hw ht
    have hj := hor_sep (d := c.pm) (ver_sep p.pp hw) (ver_sep p.mp ht)
    exact (flipPair (H i w (p.mm.ver y) t (s i) ht' (hs i))).symm.trans <|
      (D y t).trans <| (J i y (p.pp.ver w) (r i) (p.mp.ver t) (hr i) hj).symm.trans <|
        flipPair (B w (r i))
  · intro y
    obtain ⟨s,es,hs⟩ := p.pp.actions.1 (p.pm.ver y)
    obtain ⟨r,er,hr⟩ := p.pm.actions.1 y
    rw [es,er,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply separate (C := d.H) (i := i) hm μ h (s i) (p.mm.ver (r i))
      (hs i).1 (ver_zero p.mm i (r i) (hr i).1)
    intro a b w hw
    obtain ⟨t,ht⟩ := sep_exists d.D i (cut d.P i (c.a.op (cut d.P i a))) b (cut_supp _ _ _)
    have ht' := hor_sep (d := c.mp) hw ht
    have hj := hor_sep (d := c.mm) (ver_sep p.mp hw) (ver_sep p.pp ht)
    exact (H i (p.pm.ver y) w (s i) t (hs i) ht').trans <|
      (flipPair (B t y)).symm.trans <|
        (flipPair (J i (p.mp.ver w) y (p.pp.ver t) (r i) hj (hr i))).trans <|
          (D (r i) w).symm

end IndexGeometry.GEO12.EnergyCommute
