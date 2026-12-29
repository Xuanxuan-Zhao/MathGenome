import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_DENOM
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Radical
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Algebra.Polynomial.Roots
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_NULLSTELLENSATZ
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.IntegralWeak
noncomputable section
open CategoryTheory TopologicalSpace TopCat.Presheaf Filter Topology Set
universe u
namespace FourVolumes.AN05
namespace WeakLimit
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{u}} (A : ComplexSpace X) {x : X}

lemma eval_exists (x : X) : ∃ v : LocalAnalyticRing A x →+* ℂ,
    ∀ t, IsLocalRing.residue _ t = constantResidue A x (v t) := by
  obtain ⟨n,e,h⟩ := A.cover x
  obtain ⟨v,_,_,hc,hz,_⟩ := (SpaceCharts.chartAlgebra e ⟨x,h⟩).2
  refine ⟨v,fun t => ?_⟩
  have eq := residue_res A (homOfLE (show e.domain ≤ ⊤ from le_top)) x h (A.scalar ⊤ (v t))
  rw [A.natural] at eq
  refine Eq.trans ?_ eq
  change IsLocalRing.residue (LocalAnalyticRing A x) t =
    IsLocalRing.residue (LocalAnalyticRing A x) (germ A.ring.obj e.domain x h (A.scalar _ (v t)))
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  apply (hz _).mp
  erw [map_sub, hc, sub_self]

def ev (x : X) := (eval_exists A x).choose

lemma ev_eq {v : LocalAnalyticRing A x →+* ℂ}
    (hz : ∀ t, v t = 0 ↔ ¬IsUnit t)
    (U : Opens X) (hx : x ∈ U)
    (hc : ∀ c, v (germ A.ring.obj U x hx (A.scalar U c)) = c) (t : LocalAnalyticRing A x) :
    ev A x t = v t := by
  apply (constantResidue A x).injective
  refine ((eval_exists A x).choose_spec t).symm.trans ?_
  have eq := residue_res A (homOfLE (show U ≤ ⊤ from le_top)) x hx (A.scalar ⊤ (v t))
  rw [A.natural] at eq
  refine Eq.trans ?_ eq
  change IsLocalRing.residue (LocalAnalyticRing A x) t =
    IsLocalRing.residue (LocalAnalyticRing A x) (germ A.ring.obj U x hx (A.scalar _ (v t)))
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  apply (hz _).mp
  rw [map_sub, hc, sub_self]

open Classical in
def valAt (U : Opens X) (s : Scalars A.ring U) (y : X) : ℂ :=
  if hy : y ∈ U then ev A y (germ A.ring.obj U y hy s) else 0

lemma val_mem {U : Opens X} (s : Scalars A.ring U) (hx : x ∈ U) :
    valAt A U s x = ev A x (germ A.ring.obj U x hx s) := by simp [valAt,hx]

lemma val_cont {U : Opens X} (s : Scalars A.ring U) (hx : x ∈ U) :
    ContinuousAt (valAt A U s) x := by
  obtain ⟨n,e,h⟩ := A.cover x
  obtain ⟨V,f,hf,W,i,j,hw,H⟩ := SpaceCharts.sectionExtension e ⟨x,h⟩ U hx s
  let a : W := ⟨x,hw⟩
  let k : W → e.domain := fun y => ⟨y.val,i y.property⟩
  have he : valAt A U s ∘ (Subtype.val : W → X) = f ∘ e.coord ∘ k := by
    funext y
    obtain ⟨hy,ey⟩ := H y
    obtain ⟨v,_,hv,hc,hz,_⟩ := (SpaceCharts.chartAlgebra e (k y)).2
    simp only [Function.comp_apply, val_mem A s (j y.property), ey]
    exact (ev_eq A (x := y.val) (v := v) hz _ (i y.property) hc _).trans (hv _)
  have ct : ContinuousAt (valAt A U s ∘ (Subtype.val : W → X)) a := by
    rw [he]
    exact ((powerDifferentiable hf).continuousOn.continuousAt
      (V.isOpen.mem_nhds (H a).choose)).comp (f := e.coord ∘ k)
        (e.embedding.continuous.comp (show Continuous k from continuous_subtype_val.subtype_mk _)).continuousAt
  change Tendsto (valAt A U s ∘ Subtype.val) (𝓝 a) (𝓝 (valAt A U s x)) at ct
  rw [← tendsto_map'_iff] at ct
  exact ct.mono_left (W.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq a).ge

abbrev near (x : X) := 𝓝[(regularLocus A : Set X)] x

abbrev value {U : Opens X} (s : weakSections A U) := valAt A (regPart A U) s.val

abbrev wg (U : Opens X) (hx : x ∈ U) : weakSections A U →+* weakStalk A x :=
  (germ (weakSheaf A).obj U x hx).hom

variable {A} {U V : Opens X}

lemma onReg (h : x ∈ U) : ∀ᶠ y in near A x, y ∈ regPart A U :=
  (U.isOpen.eventually_mem h).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin

lemma resVal (i : V ⟶ U) (s : weakSections A U) (hx : x ∈ V) :
    value A (weakRestriction A i s) =ᶠ[near A x] value A s := by
  filter_upwards [onReg (A := A) hx] with y hy
  unfold value
  rw [val_mem _ _ hy, val_mem _ s.val ((regIncl A i).le hy)]
  exact congrArg (ev A y) (germ_res_apply A.ring.obj (regIncl A i) y hy s.val)

lemma sameVal (hx : x ∈ U) (hy : x ∈ V) (s : weakSections A U) (t : weakSections A V)
    (h : wg A U hx s = wg A V hy t) : value A s =ᶠ[near A x] value A t := by
  obtain ⟨W,hw,i,j,e⟩ := germ_eq (weakSheaf A).obj x hx hy s t h
  change weakRestriction A i s = weakRestriction A j t at e
  exact (resVal i s hw).symm.trans (e ▸ resVal j t hw : value A (weakRestriction A i s) =ᶠ[_] _)

variable (A x)
/-- A weak germ has a representative converging to z along the chosen finer filter. -/
def HasVal (L : Filter X) (w : weakStalk A x) (z : ℂ) : Prop :=
  ∃ (U : Opens X) (hx : x ∈ U) (s : weakSections A U),
    wg A U hx s = w ∧ Tendsto (value A s) L (𝓝 z)

variable {A x} {L : Filter X} {w t : weakStalk A x} {z b : ℂ}
lemma HasVal.rep (h : HasVal A x L w z) (hl : L ≤ near A x)
    (hx : x ∈ U) (s : weakSections A U) (e : wg A U hx s = w) :
    Tendsto (value A s) L (𝓝 z) := by
  obtain ⟨V,hv,r,hr,ht⟩ := h
  exact ht.congr' ((sameVal hv hx r s (hr.trans e.symm)).filter_mono hl)

lemma HasVal.ops (h : HasVal A x L w z) (k : HasVal A x L t b) (hl : L ≤ near A x) :
    HasVal A x L (w+t) (z+b) ∧ HasVal A x L (w*t) (z*b) := by
  obtain ⟨U,hu,s,rfl,hs⟩ := h
  obtain ⟨V,hv,r,rfl,hr⟩ := k
  let i := Opens.infLELeft U V
  let j := Opens.infLERight U V
  have hw : x ∈ U ⊓ V := ⟨hu,hv⟩
  let a := weakRestriction A i s
  let d := weakRestriction A j r
  have ea : wg A _ hw a = wg A U hu s := germ_res_apply (weakSheaf A).obj i x hw s
  have ed : wg A _ hw d = wg A V hv r := germ_res_apply (weakSheaf A).obj j x hw r
  have ta : Tendsto (value A a) L (𝓝 z) := hs.congr' ((resVal i s hw).symm.filter_mono hl)
  have td : Tendsto (value A d) L (𝓝 b) := hr.congr' ((resVal j r hw).symm.filter_mono hl)
  constructor
  · refine ⟨_,hw,a+d,by rw [map_add,ea,ed],(ta.add td).congr' ?_⟩
    filter_upwards [(onReg (A := A) hw).filter_mono hl] with y hy
    simp only [value, val_mem A _ hy]
    exact (map_add ((ev A y).comp (germ A.ring.obj _ y hy).hom) a.val d.val).symm
  · refine ⟨_,hw,a*d,by rw [map_mul,ea,ed],(ta.mul td).congr' ?_⟩
    filter_upwards [(onReg (A := A) hw).filter_mono hl] with y hy
    simp only [value, val_mem A _ hy]
    exact (map_mul ((ev A y).comp (germ A.ring.obj _ y hy).hom) a.val d.val).symm

lemma constantVal {i : LocalAnalyticRing A x →+* weakStalk A x}
    (hi : IsWeakRestriction A x i) (hl : L ≤ near A x) (r : LocalAnalyticRing A x) :
    HasVal A x L (i r) (ev A x r) := by
  obtain ⟨V,hv,s,hs⟩ := exists_germ_eq A.ring.obj (x := x) r
  obtain ⟨f,hf,he⟩ := hi V hv s
  refine ⟨V,hv,f,he.symm.trans (congrArg i hs),?_⟩
  have t := (val_cont A s hv).tendsto.mono_left (hl.trans nhdsWithin_le_nhds)
  rw [val_mem A s hv, hs] at t
  apply t.congr'
  filter_upwards [(onReg (A := A) hv).filter_mono hl] with y hy
  unfold value
  rw [hf, val_mem _ _ hy, val_mem _ s hy.1]
  exact congrArg (ev A y) (germ_res_apply A.ring.obj (homOfLE inf_le_left) y hy s).symm

open Polynomial in
lemma root {i : LocalAnalyticRing A x →+* weakStalk A x}
    (hi : IsWeakRestriction A x i) (hl : L ≤ near A x) [L.NeBot]
    (h : HasVal A x L w z) (p : Polynomial (LocalAnalyticRing A x))
    (hp : p.eval₂ i w = 0) : (p.map (ev A x)).eval z = 0 := by
  have aux (q : Polynomial (LocalAnalyticRing A x)) :
      HasVal A x L (q.eval₂ i w) (q.eval₂ (ev A x) z) := by
    induction q using Polynomial.induction_on with
    | C a => simpa only [eval₂_C] using constantVal hi hl a
    | add a b ha hb => rw [eval₂_add, eval₂_add]; exact (ha.ops hb hl).1
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, eval₂_mul_X, eval₂_mul_X]
      exact (ih.ops h hl).2
  have hq := aux p
  rw [hp] at hq
  obtain ⟨V,hv,s,hs,ht⟩ := hq
  have h0 := constantVal hi hl 0
  rw [map_zero, map_zero] at h0
  rw [eval_map]
  exact tendsto_nhds_unique ht (h0.rep hl hv s hs)

/-- Restrict to a filter realizing each cluster value. Specialization of the same
monic polynomial works for all these filters. -/
lemma cluster_finite (hiw : Expected.integralWeak.{u}) (red : SpaceReduced A)
    (hx : x ∈ U) (s : weakSections A U) :
    {c | MapClusterPt c (near A x) (value A s)}.Finite := by
  obtain ⟨i,j,hi,_,hj,hij,H,_⟩ := hiw A red x
  let w := wg A U hx s
  obtain ⟨p,hm,hp⟩ := (H (j w)).mp ⟨w,rfl⟩
  have hp' : p.eval₂ i w = 0 := by
    apply hj
    rw [Polynomial.hom_eval₂, hij, map_zero]
    exact hp
  apply (Polynomial.finite_setOfPred_isRoot (hm.map (ev A x)).ne_zero).subset
  intro c hc
  let L := comap (value A s) (𝓝 c) ⊓ near A x
  have : L.NeBot := neBot_inf_comap_iff_map'.mpr hc
  exact root hi (show L ≤ near A x from inf_le_right)
    ⟨U,hx,s,rfl,tendsto_comap.mono_left inf_le_left⟩ p hp'

lemma val_residue (s : weakSections A U) (h : x ∈ regPart A U) :
    sectionResidue A _ x h s.val = constantResidue A x (value A s x) := by
  unfold value
  rw [val_mem _ _ h]
  exact (eval_exists A x).choose_spec _

lemma constant_weak (hx : x ∈ U) (c : ℂ) (s : weakSections A U)
    (h : s.val = A.scalar _ c) : ∀ᶠ y in near A x, value A s y = c := by
  filter_upwards [onReg (A := A) hx] with y hy
  apply (constantResidue A y).injective
  rw [← val_residue s hy,h]
  have e := residue_res A (homOfLE (show regPart A U ≤ ⊤ from le_top)) y hy (A.scalar ⊤ c)
  rw [A.natural] at e
  exact e

lemma nonempty_near (hiw : Expected.integralWeak.{u}) (red : SpaceReduced A) (x : X) :
    (near A x).NeBot := by
  obtain ⟨i,_,_,inj,_⟩ := hiw A red x
  by_contra hn
  have h : ∀ᶠ y in 𝓝 x, y ∈ (regularLocus A : Set X) → False :=
    eventually_nhdsWithin_iff.mp (show ∀ᶠ _ in near A x, False by
      rw [not_neBot.mp hn]; simp)
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp h
  let V : Opens X := ⟨W,ho⟩
  have he : (0 : weakSections A V) = 1 := by
    apply Subtype.ext
    apply section_ext A.ring (regPart A V)
    exact fun y hy => (hw hy.1 hy.2).elim
  apply zero_ne_one (α := LocalAnalyticRing A x)
  apply inj
  rw [map_zero,map_one,← map_zero (wg A V hx),← map_one (wg A V hx),he]

lemma glue_indicator (V : Opens X) (P : X → Prop) [DecidablePred P]
    (h : ∀ y ∈ V, ∀ᶠ z in 𝓝 y, P z ↔ P y) :
    ∃ s : Scalars A.ring V, ∀ y, ∀ hy : y ∈ V,
      (germ A.ring.obj V y hy).hom s = if P y then 1 else 0 := by
  let D : Bool → Opens X := fun b =>
    ⟨{y | y ∈ V ∧ decide (P y) = b}, isOpen_iff_mem_nhds.mpr fun y hy => by
      filter_upwards [V.isOpen.eventually_mem hy.1,h y hy.1] with z hz he
      exact ⟨hz,by rw [show decide (P z) = decide (P y) by simp [he], hy.2]⟩⟩
  let i : ∀ b, D b ⟶ V := fun _ => homOfLE (fun _ hy => hy.1)
  let t : ∀ b, Scalars A.ring (D b) := fun b => if b then 1 else 0
  have cov : V ≤ iSup D := fun y hy => Opens.mem_iSup.mpr ⟨decide (P y),hy,rfl⟩
  have comp : IsCompatible A.ring.obj D t := by
    intro b c
    by_cases he : b = c
    · subst c
      rw [Subsingleton.elim (Opens.infLELeft (D b) (D b)) (Opens.infLERight (D b) (D b))]
    apply section_ext A.ring (D b ⊓ D c)
    exact fun y hy => (he (hy.1.2.symm.trans hy.2.2)).elim
  obtain ⟨s,hs,_⟩ := TopCat.Sheaf.existsUnique_gluing' A.ring D V i cov t comp
  refine ⟨s,fun y hy => ?_⟩
  have hd : y ∈ D (decide (P y)) := ⟨hy,rfl⟩
  have e := germ_res_apply A.ring.obj (i _) y hd s
  rw [hs] at e
  refine e.symm.trans ?_
  change (germ A.ring.obj _ y hd).hom (t _) = _
  by_cases hp : P y <;> simp [t,hp]

/-- A locally constant indicator on the nearby regular part gives an idempotent
in the weak stalk. Over a domain it embeds in a field, so it is constant as a germ. -/
lemma dichotomy (hiw : Expected.integralWeak.{u}) (red : SpaceReduced A)
    [dom : _root_.IsDomain (LocalAnalyticRing A x)] (P : X → Prop) [DecidablePred P]
    (h : ∀ᶠ y in near A x, ∀ᶠ z in 𝓝 y, P z ↔ P y) :
    (∀ᶠ y in near A x, P y) ∨ (∀ᶠ y in near A x, ¬P y) := by
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  let V : Opens X := ⟨W,ho⟩
  let R := regPart A V
  obtain ⟨s,hs⟩ := glue_indicator (A := A) R P (fun y hy => hw hy.1 hy.2)
  have bound : WeakBound A V s := by
    intro y hy _
    refine ⟨V,1,hy,fun z _ hz => ?_⟩
    change ∃ c : ℂ, IsLocalRing.residue (LocalAnalyticRing A z)
      ((germ A.ring.obj R z hz).hom s) = constantResidue A z c ∧ ‖c‖ ≤ 1
    rw [hs]
    split
    · exact ⟨1,(map_one (IsLocalRing.residue (LocalAnalyticRing A z))).trans (map_one _).symm,by simp⟩
    · exact ⟨0,(map_zero (IsLocalRing.residue (LocalAnalyticRing A z))).trans (map_zero _).symm,by simp⟩
  let t : weakSections A V := ⟨s,bound⟩
  have idemp : t * t = t := by
    apply Subtype.ext
    change s * s = s
    apply section_ext A.ring R
    intro y hy
    change (germ A.ring.obj R y hy).hom (s*s) = (germ A.ring.obj R y hy).hom s
    rw [map_mul,hs]
    split <;> simp
  obtain ⟨_,j,_,_,hj,_⟩ := hiw A red x
  let g := wg A V hx
  have eq : j (g t) * j (g t) = j (g t) := by rw [← map_mul,← map_mul,idemp]
  have e : j (g t) = 0 ∨ j (g t) = 1 := by
    by_cases hz : j (g t) = 0
    · exact Or.inl hz
    exact Or.inr (mul_left_cancel₀ hz (eq.trans (mul_one _).symm))
  have hv : ∀ᶠ y in near A x, value A t y = if P y then 1 else 0 := by
    filter_upwards [onReg (A := A) (U := V) hx] with y hy
    change valAt A R s y = _
    rw [val_mem A s hy]
    change ev A y ((germ A.ring.obj R y hy).hom s) = _
    rw [hs]
    split
    · exact map_one (ev A y)
    · exact map_zero (ev A y)
  rcases e with e|e
  · right
    have he : g t = g 0 := hj (by rw [e,map_zero,map_zero])
    have H := (sameVal hx hx t 0 he).trans (constant_weak hx 0 (0 : weakSections A V)
      (by rw [map_zero]; rfl))
    filter_upwards [hv,H] with y hy heq
    exact fun hp => one_ne_zero (α := ℂ) (by simpa [hp,heq] using hy.symm)
  · left
    have he : g t = g 1 := hj (by rw [e,map_one,map_one])
    have H := (sameVal hx hx t 1 he).trans (constant_weak hx 1 (1 : weakSections A V)
      (by rw [map_one]; rfl))
    filter_upwards [hv,H] with y hy heq
    by_contra hp
    simp [hp,heq] at hy

lemma bounded (hx : x ∈ U) (s : weakSections A U) :
    ∃ K : Set ℂ, IsCompact K ∧ ∀ᶠ y in near A x, value A s y ∈ K := by
  by_cases h : RegularPoint A x
  · refine ⟨Metric.closedBall (value A s x) 1, isCompact_closedBall _ _,?_⟩
    exact ((val_cont A s.val (x := x) ⟨hx,h⟩).tendsto.mono_left nhdsWithin_le_nhds)
      (Metric.closedBall_mem_nhds _ one_pos)
  obtain ⟨V,M,hv,H⟩ := s.property x hx h
  refine ⟨Metric.closedBall 0 M,isCompact_closedBall _ _,?_⟩
  filter_upwards [onReg (A := A) hx,onReg (A := A) hv] with y hy hy'
  obtain ⟨c,hc,hb⟩ := H y hy'.1 hy
  have he := (constantResidue A y).injective ((val_residue s hy).symm.trans hc)
  rwa [Metric.mem_closedBall,dist_zero_right,he]

lemma unique_cluster (hiw : Expected.integralWeak.{u}) (red : SpaceReduced A)
    [dom : _root_.IsDomain (LocalAnalyticRing A x)]
    (hx : x ∈ U) (s : weakSections A U) {a b : ℂ}
    (ha : MapClusterPt a (near A x) (value A s))
    (hb : MapClusterPt b (near A x) (value A s)) : a = b := by
  classical
  by_contra hab
  obtain ⟨r,⟨hr,hr'⟩,hn⟩ := (Ioo_infinite (dist_pos.mpr (Ne.symm hab))).exists_notMem_finite
    ((cluster_finite hiw red hx s).image (fun z => dist z a))
  obtain ⟨K,hK,hk⟩ := bounded hx s
  have avoid : ∀ᶠ y in near A x, dist (value A s y) a ≠ r :=
    hK.adherence_nhdset (f := map (value A s) (near A x)) (le_principal_iff.mpr hk)
      (t := {z | dist z a ≠ r}) (isOpen_ne_fun (by fun_prop) continuous_const)
      (fun c _ hc e => hn ⟨c,hc,e⟩)
  let P := fun y => dist (value A s y) a < r
  have localP : ∀ᶠ y in near A x, ∀ᶠ z in 𝓝 y, P z ↔ P y := by
    filter_upwards [avoid,onReg (A := A) hx] with y hy hY
    have ct : ContinuousAt (fun z => dist (value A s z) a) y :=
      (val_cont A s.val hY).dist continuousAt_const
    rcases lt_or_gt_of_ne hy with h|h
    · exact (ct.eventually (gt_mem_nhds h)).mono fun _ hz => iff_of_true hz h
    · exact (ct.eventually (lt_mem_nhds h)).mono fun _ hz => iff_of_false (not_lt_of_ge hz.le)
        (not_lt_of_ge h.le)
  rcases dichotomy hiw red P localP with h|h
  · obtain ⟨y,hy,hy'⟩ := ((hb.frequently (p := fun z => r < dist z a)
      ((continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hr'))).and_eventually h).exists
    exact (not_lt_of_ge hy.le) hy'
  · obtain ⟨y,hy,hy'⟩ := ((ha.frequently (Metric.ball_mem_nhds a hr)).and_eventually h).exists
    exact hy' hy

/-- Identify the translated equations with the chart germ and use reducedness
to remove the radical from the analytic Nullstellensatz. -/
lemma domain_of_chart (prime : Expected.germPrimeCorrespondence) (red : SpaceReduced A)
    {n : ℕ} (e : AnalyticChart A.toLocalComplexSheaf n) (hx : x ∈ e.domain)
    (S : OriginGerm n) (irr : IrreducibleGerm S)
    (rep : RepresentsGerm S {z | z + e.coord ⟨x,hx⟩ ∈ Set.range e.coord}) :
    _root_.IsDomain (LocalAnalyticRing A x) := by
  let y : e.domain := ⟨x,hx⟩
  let a := e.coord y
  let G := fun i => translateGerm a 0 (ambientGerm (e.eqn i) e.ambient.isOpen
    (e.holo i) a (e.inside y))
  let g := fun i (z : Cn n) => e.eqn i (z+a)
  let J := Ideal.span (Set.range G)
  obtain ⟨T,hT,_⟩ := (finiteZeroGerm J).1
  have hrep := ((finiteZeroGerm J).2 T hT).1 G g rfl (by
    intro i
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => show e.eqn i (z-0+a) = g i z by simp [g])
  have st : S = T := by
    apply Subtype.ext
    exact rep.symm.trans (Eq.trans (Germ.coe_eq.mpr (by
      have ha : ∀ᶠ z : Cn n in 𝓝 0, z+a ∈ e.ambient :=
        (continuous_id.add continuous_const).continuousAt.eventually
          (e.ambient.isOpen.eventually_mem (by simpa [a] using e.inside y))
      filter_upwards [ha] with z hz
      change (z+a ∈ Set.range e.coord) = (∀ i, e.eqn i (z+a) = 0)
      rw [e.image]
      exact propext ⟨fun h => h.2,fun h => ⟨hz,h⟩⟩)) hrep)
  obtain ⟨E,_⟩ := (SpaceCharts.chartAlgebra e y).1
  have hr : J.IsRadical := by
    intro u hu
    obtain ⟨k,hk⟩ := Ideal.mem_radical_iff.mp hu
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply E.injective
    rw [map_zero]
    have : IsReduced (analyticStalk A.ring y.val) := red x
    apply IsNilpotent.eq_zero
    exact ⟨k,by rw [← map_pow,← map_pow,Ideal.Quotient.eq_zero_iff_mem.mpr hk,map_zero]⟩
  have eq := analyticRadical J T hT
  rw [← st,hr.radical] at eq
  have hJ : J.IsPrime := eq ▸ (prime.1 S).mp irr
  have hd : _root_.IsDomain (Rn n ⧸ J) := inferInstance
  exact E.toMulEquiv.isDomain_iff.mp hd

end WeakLimit
open WeakLimit

theorem weakUniqueLimit_conditional (prime : Expected.germPrimeCorrespondence)
    (hiw : Expected.integralWeak.{u}) : Expected.weakUniqueLimit.{u} := by
  intro X A red x irr U hx s
  have dom : _root_.IsDomain (LocalAnalyticRing A x) := by
    rcases irr with hd | ⟨n,e,h,S,hS,hrep⟩
    · exact hd
    exact domain_of_chart prime red e h S hS hrep
  have nb := nonempty_near hiw red x
  obtain ⟨K,hK,hk⟩ := bounded hx s
  obtain ⟨a,_,ha⟩ := hK.exists_mapClusterPt (f := near A x) (u := value A s)
    (le_principal_iff.mpr hk)
  have ht : Tendsto (value A s) (near A x) (𝓝 a) :=
    hK.tendsto_nhds_of_unique_mapClusterPt hk (fun _ _ hb => unique_cluster hiw red hx s hb ha)
  refine ⟨a,?_,?_⟩
  · intro ε hε
    have H := eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp ht ε hε)
    filter_upwards [H] with y hy
    exact fun h => ⟨_,val_residue s h,hy h.2⟩
  · intro b hb
    refine tendsto_nhds_unique (f := value A s) ?_ ht
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [onReg (A := A) hx,(hb ε hε).filter_mono nhdsWithin_le_nhds] with y hy h
    obtain ⟨c,hc,hd⟩ := h hy
    rwa [(constantResidue A y).injective ((val_residue s hy).symm.trans hc)]

end FourVolumes.AN05

universe v8_closure_6d56e030ce0cbaec_u0
theorem _root_.«FourVolumes».«AN05».«weakUniqueLimit» : _root_.«FourVolumes».«AN05».«Expected».«weakUniqueLimit».{v8_closure_6d56e030ce0cbaec_u0} :=
  @_root_.«FourVolumes».«AN05».«weakUniqueLimit_conditional».{v8_closure_6d56e030ce0cbaec_u0} (@_root_.«FourVolumes».«AN05».«germPrimeCorrespondence») (@_root_.«FourVolumes».«AN05».«integralWeak».{v8_closure_6d56e030ce0cbaec_u0})
