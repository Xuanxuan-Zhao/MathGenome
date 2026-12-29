import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_DENOM
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_IDEAL
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_NULLSTELLENSATZ
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GraphClosure
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Identity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_NOETHERIAN
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import Mathlib.RingTheory.Noetherian.Basic

noncomputable section
open Filter Topology TopologicalSpace
universe u
namespace FourVolumes.AN05.GraphModel
variable {X : TopCat.{u}} {A : ComplexSpace X} {U : Opens X} {r : ℕ}

lemma centralFiber (limit : Expected.weakUniqueLimit.{u})
    (red : SpaceReduced A) (x : X) (hx : x ∈ U)
    (irr : _root_.IsDomain (LocalAnalyticRing A x) ∨
      ∃ (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n) (hx : x ∈ e.domain)
        (S : OriginGerm n), IrreducibleGerm S ∧
          RepresentsGerm S {z | z + e.coord ⟨x,hx⟩ ∈ Set.range e.coord})
    (f : Fin r → weakSections A U) (Y : Set (U × Cn r))
    (dense : Y = closure (RegularGraph A U f))
    (onto : ∀ y : U, ∃ w, (y,w) ∈ Y) :
    ∃! w, (⟨x,hx⟩,w) ∈ Y := by
  have coord (i : Fin r) : ∃ c, ∀ w, (⟨x,hx⟩,w) ∈ Y → w i = c := by
    obtain ⟨c,hc,_⟩ := limit A red x irr U hx (f i)
    refine ⟨c,fun w hw => ?_⟩
    rw [dense, mem_closure_iff_nhdsWithin_neBot] at hw
    let L := 𝓝[RegularGraph A U f] ((⟨x,hx⟩ : U),w)
    have : L.NeBot := hw
    have ht : Tendsto (fun p : U × Cn r => p.2 i) L (𝓝 (w i)) :=
      ((continuous_apply i).comp continuous_snd).continuousWithinAt
    apply tendsto_nhds_unique ht
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have base : Tendsto (fun p : U × Cn r => p.1.val) L (𝓝 x) :=
      (continuous_subtype_val.comp continuous_fst).continuousWithinAt
    filter_upwards [base.eventually (hc ε hε), show ∀ᶠ p in L, p ∈ RegularGraph A U f
      from self_mem_nhdsWithin] with p hp hmem
    obtain ⟨hy,he⟩ := hmem
    obtain ⟨b,hb,lt⟩ := hp hy
    exact (congrArg (fun z => dist z c)
      ((constantResidue A p.1.val).injective ((he i).symm.trans hb))).trans_lt lt
  obtain ⟨w,hw⟩ := onto ⟨x,hx⟩
  refine ⟨w,hw,fun v hv => funext fun i => ?_⟩
  obtain ⟨c,hc⟩ := coord i
  exact (hc v hv).trans (hc w hw).symm

lemma monicBound {d : ℕ} (hd : 0 < d) (a : Fin d → ℂ) (w : ℂ)
    (e : w ^ d + ∑ j, a j * w ^ j.val = 0) :
    ‖w‖ ≤ max 1 (∑ j, ‖a j‖) := by
  rcases le_total ‖w‖ 1 with h|h
  · exact le_max_of_le_left h
  apply le_max_of_le_right
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le h) (d-1))
  rw [← pow_succ', Nat.sub_add_cancel hd, ← norm_pow, eq_neg_of_add_eq_zero_left e,
    norm_neg, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by omega)) (norm_nonneg _)

lemma finiteRoots {d : ℕ} (hd : 0 < d) (a : Fin d → ℂ) :
    Set.Finite {w : ℂ | w ^ d + ∑ j, a j * w ^ j.val = 0} := by
  let P := Polynomial.X ^ d + ∑ j, Polynomial.C (a j) * Polynomial.X ^ j.val
  have ev (w : ℂ) : P.eval w = w ^ d + ∑ j, a j * w ^ j.val := by
    simp [P, Polynomial.eval_finsetSum]
  have ne : P ≠ 0 := by
    intro h
    let M := max 1 (∑ j, ‖a j‖)
    have hm : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
    have b := monicBound hd a ((M+1 : ℝ) : ℂ) (by rw [← ev,h,Polynomial.eval_zero])
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at b
    exact (lt_add_one M).not_ge b
  exact (Polynomial.finite_setOfPred_isRoot ne).subset fun w hw => (ev w).trans hw

def equations (h : U → ℂ) (g : Fin r → U → ℂ) (d : Fin r → ℕ)
    (a : ∀ i, Fin (d i) → U → ℂ) : Set (U × Cn r) :=
  {p | ∀ i, h p.1 * p.2 i = g i p.1 ∧
    (p.2 i) ^ d i + ∑ j : Fin (d i), a i j p.1 * (p.2 i) ^ j.val = 0}

variable {h : U → ℂ} {g : Fin r → U → ℂ} {d : Fin r → ℕ}
  {a : ∀ i, Fin (d i) → U → ℂ}

lemma closedEquations (ch : Continuous h) (cg : ∀ i, Continuous (g i))
    (ca : ∀ i j, Continuous (a i j)) : IsClosed (equations h g d a) := by
  unfold equations
  simp only [Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun i => (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) continuous_const)

lemma finiteEquations [T2Space X] (hd : ∀ i, 0 < d i)
    (ca : ∀ i j, Continuous (a i j)) (Y : Set (U × Cn r))
    (cl : IsClosed Y) (sub : Y ⊆ equations h g d a) : FiniteOver U Y := by
  constructor
  · intro K hK
    choose M hM using fun i j => hK.exists_bound_of_continuousOn (ca i j).continuousOn
    let D := fun i => Metric.closedBall (0 : ℂ) (max 1 (∑ j, M i j))
    have hc := hK.prod (isCompact_pi_infinite (s := D) fun i => isCompact_closedBall _ _)
    refine hc.of_isClosed_subset (cl.inter (hK.isClosed.preimage continuous_fst)) ?_
    rintro ⟨y,w⟩ ⟨hy,hk⟩
    refine ⟨hk, fun i => ?_⟩
    simp only [D, Metric.mem_closedBall, dist_zero_right]
    exact (monicBound (hd i) (fun j => a i j y) (w i) (sub hy i).2).trans
      (max_le_max le_rfl (Finset.sum_le_sum fun j _ => hM i j y hk))
  · intro y
    exact (Set.Finite.pi' (fun i => finiteRoots (hd i) (fun j => a i j y))).subset
      fun w hw i => (sub hw i).2

lemma closureSurjective [T2Space X] [WeaklyLocallyCompactSpace U]
    (dense : Dense {y : U | h y ≠ 0})
    (fin : FiniteOver U (closure (FractionGraph U h g))) :
    ∀ y : U, ∃ w, (y,w) ∈ closure (FractionGraph U h g) := by
  intro y
  obtain ⟨K,hK,hk⟩ := exists_compact_mem_nhds y
  have mem : y ∈ Prod.fst '' (closure (FractionGraph U h g) ∩ Prod.fst ⁻¹' K) := by
    apply ((fin.1 K hK).image continuous_fst).isClosed.closure_subset
    rw [mem_closure_iff_nhds]
    intro W hw
    obtain ⟨z,⟨hz,hzK⟩,hne⟩ := mem_closure_iff_nhds.mp (dense y) _ (inter_mem hw hk)
    exact ⟨z,hz,(z,fun i => g i z / h z),⟨subset_closure ⟨hne,fun _ => rfl⟩,hzK⟩,rfl⟩
  obtain ⟨⟨z,w⟩,⟨hw,_⟩,rfl⟩ := mem
  exact ⟨w,hw⟩



lemma stalkNoetherian (A : ComplexSpace X) (x : X) :
    IsNoetherianRing (LocalAnalyticRing A x) := by
  obtain ⟨n,e,hx⟩ := A.cover x
  let y : e.domain := ⟨x,hx⟩
  let : IsNoetherianRing (Rn n) := (isNoetherianRing_iff_ideal_fg _).mpr (germNoetherian n)
  exact isNoetherianRing_of_surjective (Rn n) (LocalAnalyticRing A x)
    ((e.proj y).comp (translateGerm 0 (e.coord y)))
    ((e.onto y).comp (SpaceCharts.translate_onto _ _))

lemma generatorsFromDenominator {R S : Type*} [CommRing R] [Ring S] [IsNoetherianRing R]
    (i : R →+* S) (b : S) (reg : IsRightRegular b) (den : ∀ t : S, ∃ a, i a = t * b) :
    ∃ (k : ℕ) (v : Fin k → S), ∀ t : S, ∃ a : Fin k → R, t = ∑ j, i (a j) * v j := by
  let I : Ideal R := {
    carrier := {a | ∃ t, i a = t * b}
    zero_mem' := ⟨0,by simp⟩
    add_mem' := by
      rintro a c ⟨s,hs⟩ ⟨t,ht⟩
      exact ⟨s+t,by rw [map_add,hs,ht,add_mul]⟩
    smul_mem' := by
      rintro a c ⟨s,hs⟩
      exact ⟨i a * s,by rw [smul_eq_mul,map_mul,hs,mul_assoc]⟩ }
  obtain ⟨k,u,hu⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    ((isNoetherianRing_iff_ideal_fg _).mp (inferInstance : IsNoetherianRing R) I)
  have hv (j : Fin k) : ∃ t, i (u j) = t * b :=
    show u j ∈ I from hu ▸ Submodule.subset_span (Set.mem_range_self j)
  choose v hv using hv
  refine ⟨k,v,fun t => ?_⟩
  obtain ⟨c,hc⟩ := den t
  have cm : c ∈ I := ⟨t,hc⟩
  rw [← hu] at cm
  obtain ⟨a,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp cm
  refine ⟨a,reg ?_⟩
  change t * b = (∑ j, i (a j) * v j) * b
  simp only [← hc,map_sum,map_mul,hv,Finset.sum_mul,mul_assoc]

open TopCat.Presheaf CategoryTheory

lemma commonRepresentatives (O : Rings X) (x : X) (v : Fin r → analyticStalk O x) :
    ∃ (V : Opens X) (hx : x ∈ V) (s : Fin r → Scalars O V),
      ∀ i, germ O.obj V x hx (s i) = v i := by
  choose W hw t ht using fun i => exists_germ_eq O.obj (v i)
  have ev : ∀ᶠ z in 𝓝 x, ∀ i, z ∈ W i :=
    eventually_all.mpr fun i => (W i).isOpen.mem_nhds (hw i)
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp ev
  let D : Opens X := ⟨V,ho⟩
  let inc : ∀ i, D ⟶ W i := fun i => homOfLE (show D ≤ W i from fun _ hz => hV hz i)
  exact ⟨D,hx,fun i => O.obj.map (inc i).op (t i),fun i =>
    (germ_res_apply O.obj (inc i) x hx (t i)).trans (ht i)⟩

lemma weakGenerators (x : X) (i : LocalAnalyticRing A x →+* weakStalk A x)
    (hi : IsWeakRestriction A x i) (inj : Function.Injective i)
    (b : weakStalk A x) (reg : IsRightRegular b)
    (den : ∀ t : weakStalk A x, ∃ a, i a = t * b) :
    ∃ (V : Opens X) (hx : x ∈ V) (k : ℕ) (f : Fin k → weakSections A V),
      Generates A V x hx f := by
  let := stalkNoetherian A x
  obtain ⟨k,v,hv⟩ := generatorsFromDenominator i b reg den
  obtain ⟨V,hx,s,hs⟩ := commonRepresentatives (weakSheaf A) x v
  refine ⟨V,hx,k,s,i,hi,inj,fun t => ?_⟩
  obtain ⟨a,ha⟩ := hv t
  exact ⟨a,by rw [ha]; exact Finset.sum_congr rfl fun j _ => congrArg (i (a j) * ·) (hs j).symm⟩


def graphOn (s : Set U) (F : U → Cn r) : Set (U × Cn r) :=
  {p | p.1 ∈ s ∧ p.2 = F p.1}

lemma graphSubset {s t : Set U} {F G : U → Cn r}
    (os : IsOpen s) (dt : Dense t) (cf : ContinuousOn F s)
    (eq : ∀ y ∈ s, y ∈ t → F y = G y) :
    graphOn s F ⊆ closure (graphOn t G) := by
  rintro ⟨y,w⟩ ⟨hy,hw⟩
  change w = F y at hw
  subst w
  have ht : ContinuousAt (fun z => (z,F z)) y :=
    continuousAt_id.prodMk ((cf y hy).continuousAt (os.mem_nhds hy))
  refine closure_mono ?_ (mem_closure_image (f := fun z => (z,F z)) ht (os.inter_closure ⟨hy,dt y⟩))
  rintro _ ⟨z,⟨hs,hz⟩,rfl⟩
  exact ⟨hz,eq z hs hz⟩

lemma graphRestrict {s : Set U} {F : U → Cn r} (os : IsOpen s) (cf : ContinuousOn F s) :
    graphOn s F = {p | p ∈ closure (graphOn s F) ∧ p.1 ∈ s} := by
  refine Set.Subset.antisymm (fun _ hp => ⟨subset_closure hp,hp.1⟩) ?_
  rintro p ⟨hp,hs⟩
  rw [mem_closure_iff_nhdsWithin_neBot] at hp
  refine ⟨hs,?_⟩
  have ct : ContinuousAt (F ∘ Prod.fst : U × Cn r → Cn r) p :=
    ((cf _ hs).continuousAt (os.mem_nhds hs)).comp continuousAt_fst
  exact tendsto_nhds_unique_of_eventuallyEq
    (continuous_snd.continuousWithinAt (s := graphOn s F) (x := p))
    ct.continuousWithinAt (eventually_mem_nhdsWithin.mono fun _ hq => hq.2)

lemma graphComparison {f : Fin r → weakSections A U} (F : U → Cn r)
    (cf : ContinuousOn F {y | RegularPoint A y.val})
    (dr : Dense {y : U | RegularPoint A y.val})
    (rep : ∀ y : U, ∀ hy : y.val ∈ regPart A U, ∀ i,
      sectionResidue A _ y.val hy (f i).val = constantResidue A y.val (F y i))
    (ch : Continuous h) (cg : ∀ i, Continuous (g i))
    (dh : Dense {y : U | h y ≠ 0})
    (eq : ∀ y : U, RegularPoint A y.val → ∀ i, h y * F y i = g i y) :
    closure (FractionGraph U h g) = closure (RegularGraph A U f) ∧
    RegularGraph A U f = {p | p ∈ closure (FractionGraph U h g) ∧ RegularPoint A p.1.val} := by
  let S : Set U := {y | RegularPoint A y.val}
  let T : Set U := {y | h y ≠ 0}
  let G : U → Cn r := fun y i => g i y / h y
  have os : IsOpen S := (regularLocus A).isOpen.preimage continuous_subtype_val
  have ot : IsOpen T := isOpen_ne_fun ch continuous_const
  have cG : ContinuousOn G T :=
    continuousOn_pi.mpr fun i => (cg i).continuousOn.div ch.continuousOn fun _ hy => hy
  have e (y : U) (hs : y ∈ S) (ht : y ∈ T) : F y = G y :=
    funext fun i => (eq_div_iff ht).mpr ((mul_comm _ _).trans (eq y hs i))
  have fr : FractionGraph U h g = graphOn T G := by
    ext p
    exact and_congr_right fun _ => funext_iff.symm
  have rg : RegularGraph A U f = graphOn S F := by
    ext p
    constructor
    · rintro ⟨hy,hw⟩
      exact ⟨hy.2,funext fun i => (constantResidue A p.1.val).injective
        ((hw i).symm.trans (rep p.1 hy i))⟩
    · rintro ⟨hy,hw⟩
      exact ⟨⟨p.1.property,hy⟩,fun i => by rw [hw]; exact rep _ _ _⟩
  have ce : closure (graphOn T G) = closure (graphOn S F) :=
    Set.Subset.antisymm
      (closure_minimal (graphSubset ot dr cG (fun y ht hs => (e y hs ht).symm)) isClosed_closure)
      (closure_minimal (graphSubset os dh cf e) isClosed_closure)
  rw [rg,fr,ce]
  exact ⟨rfl,graphRestrict os cf⟩

/-- From the local equations on the regular locus, recover the two
descriptions of the closure and the complete fiber assertions. -/
lemma modelProperties (limit : Expected.weakUniqueLimit.{u})
    (red : SpaceReduced A) (x : X) (hx : x ∈ U)
    (irr : _root_.IsDomain (LocalAnalyticRing A x) ∨
      ∃ (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n) (hx : x ∈ e.domain)
        (S : OriginGerm n), IrreducibleGerm S ∧
          RepresentsGerm S {z | z + e.coord ⟨x,hx⟩ ∈ Set.range e.coord})
    {f : Fin r → weakSections A U} (F : U → Cn r)
    (cf : ContinuousOn F {y | RegularPoint A y.val})
    (dr : Dense {y : U | RegularPoint A y.val})
    (rep : ∀ y : U, ∀ hy : y.val ∈ regPart A U, ∀ i,
      sectionResidue A _ y.val hy (f i).val = constantResidue A y.val (F y i))
    (ch : Continuous h) (cg : ∀ i, Continuous (g i))
    (dh : Dense {y : U | h y ≠ 0})
    (hd : ∀ i, 0 < d i) (ca : ∀ i j, Continuous (a i j))
    (eq : ∀ y : U, RegularPoint A y.val → (y,F y) ∈ equations h g d a) :
    let Z := equations h g d a
    let Y := closure (FractionGraph U h g)
    FiniteOver U Z ∧ Y ⊆ Z ∧
    FractionGraph U h g = {p | p ∈ Z ∧ h p.1 ≠ 0} ∧
    Y = closure (RegularGraph A U f) ∧
    RegularGraph A U f = {p | p ∈ Y ∧ RegularPoint A p.1.val} ∧
    FiniteOver U Y ∧ (∀ y : U, ∃ w, (y,w) ∈ Y) ∧ (∃! w, (⟨x,hx⟩,w) ∈ Y) := by
  let := A.hausdorff
  let := SpaceCharts.compactCharts A
  let := U.isOpen.locallyCompactSpace
  intro Z Y
  obtain ⟨ce,rg⟩ := graphComparison F cf dr rep ch cg dh
    (fun y hy i => (eq y hy i).1)
  have cl : IsClosed Z := closedEquations ch cg ca
  have sub : Y ⊆ Z := by
    rw [show Y = _ from ce]
    apply closure_minimal _ cl
    rintro ⟨y,w⟩ ⟨hy,hw⟩
    have e : w = F y := funext fun i => (constantResidue A y.val).injective
      ((hw i).symm.trans (rep y hy i))
    subst w
    exact eq y hy.2
  have fin := finiteEquations hd ca Y isClosed_closure sub
  have onto := closureSurjective dh fin
  refine ⟨finiteEquations hd ca Z cl Set.Subset.rfl, sub, ?_, ce,rg,fin,onto,
    centralFiber limit red x hx irr f Y ce onto⟩
  ext p
  exact ⟨fun hp => ⟨sub (subset_closure hp),hp.1⟩,
    fun hp => ⟨hp.2,fun i => (eq_div_iff hp.2).mpr ((mul_comm _ _).trans (hp.1 i).1)⟩⟩

lemma multiplicationIntoBase (x : X) (hx : x ∈ U) (s : Scalars A.ring U)
    (i : LocalAnalyticRing A x →+* weakStalk A x) (hi : IsWeakRestriction A x i)
    (den : ∀ (V : Opens X), x ∈ V → ∀ f : weakSections A V,
      ∃ (W : Opens X) (_ : x ∈ W) (l : W ≤ U) (j : W ≤ V) (g : Scalars A.ring W),
        A.ring.obj.map (homOfLE (show regPart A W ≤ W from inf_le_left)).op g =
          A.ring.obj.map (homOfLE (show regPart A W ≤ U from inf_le_left.trans l)).op s *
            (weakRestriction A (homOfLE j) f).val) :
    ∀ t : weakStalk A x, ∃ a, i a = t * i (germ A.ring.obj U x hx s) := by
  intro t
  obtain ⟨V,hv,f,rfl⟩ := exists_germ_eq (weakSheaf A).obj t
  obtain ⟨W,hw,l,j,g,hg⟩ := den V hv f
  obtain ⟨b,hb,eb⟩ := hi W hw g
  obtain ⟨c,hc,ec⟩ := hi W hw (A.ring.obj.map (homOfLE l).op s)
  refine ⟨germ A.ring.obj W x hw g,?_⟩
  rw [eb,← germ_res_apply A.ring.obj (homOfLE l) x hw s,ec,
    ← germ_res_apply (weakSheaf A).obj (homOfLE j) x hw f]
  refine Eq.trans ?_ (map_mul (germ (weakSheaf A).obj W x hw).hom ((weakSheaf A).obj.map (homOfLE j).op f) c)
  apply congrArg (germ (weakSheaf A).obj W x hw)
  apply Subtype.ext
  change b.val = (weakRestriction A (homOfLE j) f).val * c.val
  rw [hb,hg,hc,A.comm _ (weakRestriction A (homOfLE j) f).val,
    ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  rfl

lemma regularInWeakRing (x : X) (i : LocalAnalyticRing A x →+* weakStalk A x)
    (j : weakStalk A x →+* meromorphicStalk A x) (inj : Function.Injective j)
    (e : j.comp i = algebraMap (LocalAnalyticRing A x) (meromorphicStalk A x))
    (b : LocalAnalyticRing A x) (hb : IsRegular b) : IsRightRegular (i b) := by
  have unit : IsUnit (j (i b)) := by
    rw [← RingHom.comp_apply,e]
    exact IsLocalization.map_units (meromorphicStalk A x)
      (⟨b,hb.mem_nonZeroDivisors⟩ : nonZeroDivisors (LocalAnalyticRing A x))
  intro s t eq
  apply inj
  apply unit.isRegular.right
  change j s * j (i b) = j t * j (i b)
  rw [← map_mul,← map_mul]
  exact congrArg j eq


section Branches
open private eqOnBall from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Identity
open Metric Set
variable {n : ℕ} {Z D : Set (Cn n)} {H : Cn n → ℂ}

/-- A relatively open zero patch propagates across any regular chart centered
at a limit of such patches. The closure here is taken in ambient space. -/
lemma spreadZero (hz : Z ⊆ D) (hH : DifferentiableOn ℂ H D)
    {x : Cn n} {k : ℕ} (reg : ReducedRegularAt Z x k)
    (lim : x ∈ closure (Z ∩ interior {y | y ∈ Z → H y = 0})) :
    x ∈ interior {y | y ∈ Z → H y = 0} := by
  obtain ⟨hx,U,V,F,G,hu,hF,hG,mF,mG,l,_⟩ := reg
  have hv := mF (show x ∈ U ∩ Z from ⟨hu,hx⟩)
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hG.1 _ hv
  have nb : ∀ᶠ z in 𝓝 x, z ∈ U ∧ F z ∈ ball (F x) r :=
    (hF.1.eventually_mem hu).and ((((holomorphicMapIff hF.1).mp hF).differentiableAt (hF.1.mem_nhds hu)).continuousAt
      (ball_mem_nhds _ hr))
  obtain ⟨y,⟨yu,yb⟩,yz,yi⟩ := mem_closure_iff_nhds.mp lim _ nb
  have eg : G (F y) = y := l ⟨yu,yz⟩
  have cg : Tendsto G (𝓝 (F y)) (𝓝 y) := by
    simpa only [eg] using (((holomorphicMapIff hG.1).mp hG).differentiableAt (hG.1.mem_nhds (sub yb))).continuousAt.tendsto
  have localEq : H ∘ G =ᶠ[𝓝 (F y)] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds yb, cg (mem_interior_iff_mem_nhds.mp yi)]
      with z hb he
    exact he (mG (sub hb)).2
  have diff : DifferentiableOn ℂ (H ∘ G) (ball (F x) r) :=
    hH.comp (((holomorphicMapIff hG.1).mp hG).mono sub)
      (fun z h => hz (mG (sub h)).2)
  have eq := eqOnBall diff (differentiableOn_const 0) yb localEq
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [nb] with z h
  intro hZ
  have e : H (G (F z)) = 0 := eq h.2
  rwa [l ⟨h.1,hZ⟩] at e

lemma denseComplement (hd : IsOpen D) (hz : Z ⊆ D) (hH : DifferentiableOn ℂ H D)
    (conn : IsConnected {x | ∃ k, ReducedRegularAt Z x k})
    {d : ℕ} (dense : Z ⊆ closure {x | ReducedRegularAt Z x d})
    (nonzero : ∃ y ∈ Z, H y ≠ 0) : Z ⊆ closure (Z \ {x | H x = 0}) := by
  let R := {x | ∃ k, ReducedRegularAt Z x k}
  let W := interior {y | y ∈ Z → H y = 0}
  let V := (closure (Z ∩ W))ᶜ
  have rd : Z ⊆ closure R := dense.trans (closure_mono fun _ h => ⟨d,h⟩)
  have rz : R ⊆ Z := by rintro _ ⟨_,h⟩; exact h.1
  obtain ⟨y,hy,ne⟩ := nonzero
  have ny : ∀ᶠ z in 𝓝 y, H z ≠ 0 :=
    (hH.continuousOn.continuousAt (hd.mem_nhds (hz hy))).eventually
      (isOpen_ne.eventually_mem ne)
  have cover : R ⊆ W ∪ V := by
    rintro z ⟨k,hk⟩
    by_cases h : z ∈ closure (Z ∩ W)
    · exact Or.inl (spreadZero hz hH hk h)
    exact Or.inr h
  have hit : (R ∩ V).Nonempty := by
    obtain ⟨z,hr,hn⟩ := ((mem_closure_iff_frequently.mp (rd hy)).and_eventually ny).exists
    refine ⟨z,hr,fun cl => hn ?_⟩
    obtain ⟨k,hk⟩ := hr
    exact (show z ∈ {w | w ∈ Z → H w = 0} from
      interior_subset (spreadZero hz hH hk cl)) hk.1
  refine rd.trans (closure_minimal ?_ isClosed_closure)
  intro z hr
  by_contra h
  have hw : z ∈ W := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with w hw
    exact fun hz' => by_contra fun hn => hw (subset_closure ⟨hz',hn⟩)
  obtain ⟨t,ht,tw,tv⟩ := conn.isPreconnected W V isOpen_interior
    isClosed_closure.isOpen_compl cover ⟨z,hr,hw⟩ hit
  exact tv (subset_closure ⟨rz ht,tw⟩)

/-- Pullback by the translation sending a to b. -/
def move (a b : Cn n) (y : Cn n) := y - a + b

lemma moveDiff (a b : Cn n) : Differentiable ℂ (move a b) := by
  unfold move
  fun_prop

lemma moveTendsto (a b : Cn n) : Tendsto (move a b) (𝓝 a) (𝓝 b) := by
  simpa [move] using ((moveDiff a b).continuous.tendsto a)

lemma analyticPreimage {m : ℕ} {F : Cn m → Cn n} (hf : Differentiable ℂ F)
    (hz : IsAnalyticSubset D Z) : IsAnalyticSubset (F ⁻¹' D) (F ⁻¹' Z) := by
  refine ⟨hz.1.preimage hf.continuous,preimage_mono hz.2.1,fun y hy => ?_⟩
  obtain ⟨W,o,h,l,k,f,hf',e⟩ := hz.2.2 _ hy
  refine ⟨F ⁻¹' W,o.preimage hf.continuous,h,preimage_mono l,k,fun i => f i ∘ F,
    fun i => (holomorphicIff (o.preimage hf.continuous)).mpr ?_,fun _ h' => e _ h'⟩
  exact (powerDifferentiable (hf' i)).comp hf.differentiableOn (mapsTo_preimage F W)

def recenter (a b : Cn n) (S : AnalyticSetGerm b) : AnalyticSetGerm a :=
  ⟨S.val.compTendsto (move a b) (moveTendsto a b),by
    obtain ⟨V,Y,hv,hy,e⟩ := S.property
    refine ⟨_,_,show a ∈ move a b ⁻¹' V by simpa [move] using hv,
      analyticPreimage (moveDiff a b) hy,?_⟩
    rw [← e]
    rfl⟩

lemma recenterRep (a : Cn n) {b : Cn n} {S : AnalyticSetGerm b}
    (rep : RepresentsGerm S Z) : RepresentsGerm (recenter a b S) (move a b ⁻¹' Z) := by
  change _ = S.val.compTendsto _ (moveTendsto a b)
  rw [← show _ = S.val from rep]
  rfl

lemma recenterCancel (a b : Cn n) (S : AnalyticSetGerm a) :
    recenter a b (recenter b a S) = S := by
  obtain ⟨_,Y,_,_,e⟩ := S.property
  have r := recenterRep a (recenterRep b (show RepresentsGerm S Y from e))
  apply Subtype.ext
  unfold RepresentsGerm at r
  rw [← r,← e,Germ.coe_eq]
  exact Eventually.of_forall fun z => by simp [move]

lemma recenterMono (a b : Cn n) : Monotone (recenter a b) := by
  intro S T h
  obtain ⟨_,Y,_,_,e⟩ := S.property
  obtain ⟨_,W,_,_,f⟩ := T.property
  change S.val ≤ T.val at h
  change S.val.compTendsto _ (moveTendsto a b) ≤ T.val.compTendsto _ (moveTendsto a b)
  rw [← e,← f] at h ⊢
  exact (moveTendsto a b).eventually (show ∀ᶠ z in 𝓝 b, z ∈ Y → z ∈ W from h)

def recenterIso (a b : Cn n) : AnalyticSetGerm b ≃o AnalyticSetGerm a where
  toFun := recenter a b
  invFun := recenter b a
  left_inv := recenterCancel b a
  right_inv := recenterCancel a b
  map_rel_iff' := by
    intro S T
    change recenter a b S ≤ recenter a b T ↔ S ≤ T
    exact ⟨fun h => by simpa only [recenterCancel] using recenterMono b a h,fun h => recenterMono a b h⟩

lemma recenterIrred (a b : Cn n) (S : AnalyticSetGerm b) (h : IrreducibleGerm S) :
    IrreducibleGerm (recenter a b S) := by
  have inv : (recenter a b S).val.compTendsto _ (moveTendsto b a) = S.val :=
    congrArg Subtype.val (recenterCancel b a S)
  constructor
  · intro e
    apply h.1
    rw [← inv,e]
    rfl
  intro T W ht hw e
  have lt (U : AnalyticSetGerm a) (hu : U < recenter a b S) : recenter b a U < S := by
    rw [← recenterCancel b a S]
    exact (recenterIso b a).strictMono hu
  apply h.2 _ _ (lt T ht) (lt W hw)
  rw [← inv,← e]
  obtain ⟨_,_,_,_,t⟩ := T.property
  obtain ⟨_,_,_,_,w⟩ := W.property
  change Germ.map₂ Or (T.val.compTendsto _ (moveTendsto b a)) (W.val.compTendsto _ (moveTendsto b a)) = _
  rw [← t,← w]
  rfl

lemma recenterBranch (a b : Cn n) {S T : AnalyticSetGerm b} (h : GermBranch S T) :
    GermBranch (recenter a b S) (recenter a b T) := by
  refine ⟨recenterIrred a b T h.1,recenterMono a b h.2.1,fun W iw tw ws => ?_⟩
  have e := h.2.2 (recenter b a W) (recenterIrred b a W iw)
    (by simpa only [recenterCancel] using recenterMono b a tw)
    (by simpa only [recenterCancel] using recenterMono b a ws)
  simpa only [recenterCancel] using congrArg (recenter a b) e

lemma closureLocal {a : Cn n} {P Q : Set (Cn n)}
    (h : ∀ᶠ z in 𝓝 a, z ∈ P → z ∈ Q) :
    ∀ᶠ z in 𝓝 a, z ∈ closure P → z ∈ closure Q := by
  filter_upwards [eventually_eventually_nhds.mpr h] with z hz
  intro hp
  exact mem_closure_iff_frequently.mpr
    (((mem_closure_iff_frequently.mp hp).and_eventually hz).mono fun _ k => k.2 k.1)

lemma closedLocal {a : Cn n} {S : AnalyticSetGerm a} (rep : RepresentsGerm S Z) :
    ∀ᶠ z in 𝓝 a, z ∈ closure Z → z ∈ Z := by
  obtain ⟨V,Y,hv,hy,e⟩ := S.property
  have eq := Germ.coe_eq.mp (rep.trans e.symm)
  obtain ⟨W,o,hw,_,k,f,hf,eqn⟩ := hy.2.2 _ hv
  filter_upwards [o.eventually_mem hw,eventually_eventually_nhds.mpr eq,eq] with z hz he he'
  intro hc
  apply (iff_of_eq he').mpr
  apply (eqn z hz).mpr
  intro i
  by_contra h
  have ne : ∀ᶠ t in 𝓝 z, f i t ≠ 0 :=
    ((powerDifferentiable (hf i)).continuousOn.continuousAt (o.mem_nhds hz)).eventually
      (isOpen_ne.eventually_mem h)
  obtain ⟨w,⟨⟨hne,heq⟩,hw'⟩,hwz⟩ := mem_closure_iff_nhds.mp hc _
    ((ne.and he).and (o.eventually_mem hz))
  exact hne ((eqn w hw').mp ((iff_of_eq heq).mp hwz) i)

def retained {a : Cn n} (S : AnalyticSetGerm a) (B : Set (Cn n)) :=
  {T : AnalyticSetGerm a | GermBranch S T ∧
    ¬ T.val ≤ ((fun z => z ∈ B) : Germ (𝓝 a) Prop)}

lemma retentionOrigin {S : OriginGerm n} (rep : RepresentsGerm S Z)
    (hd : IsOpen D) (h0 : (0 : Cn n) ∈ D) (hH : DifferentiableOn ℂ H D) :
    let B := {z | H z = 0}
    ∃ T : OriginGerm n, RepresentsGerm T (closure (Z \ B)) ∧
      (retained S B).Finite ∧ IsLUB (retained S B) T := by
  intro B
  let L := {T | GermBranch S T}
  obtain ⟨fin,lub,_⟩ := (uniqueBranches S).1
  have small : (retained S B).Finite := fin.subset fun _ h => h.1
  have reps (T : OriginGerm n) : ∃ W, RepresentsGerm T W ∧
      (T ∈ retained S B → W ⊆ closure (W \ B)) := by
    by_cases ht : T ∈ retained S B
    · obtain ⟨d,_,_,r⟩ := connectedRegularRepresentatives T ht.1.1
      obtain ⟨U,W,_,sub,an,ew,conn,dense,_⟩ := r D (hd.mem_nhds h0)
      refine ⟨W,ew,fun _ => denseComplement hd (an.2.1.trans sub) hH conn dense ?_⟩
      by_contra hn
      apply ht.2
      unfold RepresentsGerm at ew
      rw [← ew]
      exact Eventually.of_forall fun z hz => by_contra fun he => hn ⟨z,hz,he⟩
    obtain ⟨_,Y,_,_,e⟩ := T.property
    exact ⟨Y,e,fun h => (ht h).elim⟩
  choose W w dense using reps
  let Y := ⋃ T ∈ retained S B, W T
  obtain ⟨T,et⟩ := GermGeometry.finiteUnion small W (fun t _ => w t)
  refine ⟨T,?_,small,(GermGeometry.lub_iff_union small W (fun t _ => w t)).mpr et⟩
  have allRep := (GermGeometry.lub_iff_union fin W (fun t _ => w t)).mp lub
  have eq := Germ.coe_eq.mp (rep.trans allRep.symm)
  have sub : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ Z \ B → z ∈ Y := by
    have cut : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ t ∈ L, t ∉ retained S B → z ∈ W t → z ∈ B := by
      apply (eventually_all_finite fin).mpr
      intro t ht
      by_cases h : t ∈ retained S B
      · exact Eventually.of_forall fun _ hn => (hn h).elim
      have l : t.val ≤ ((fun z => z ∈ B) : Germ (𝓝 (0 : Cn n)) Prop) :=
        by_contra fun e => h ⟨ht,e⟩
      rw [← show _ = t.val from w t] at l
      exact (show ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ W t → z ∈ B from l).mono fun _ hz _ => hz
    filter_upwards [eq,cut] with z e c
    rintro ⟨hz,hn⟩
    obtain ⟨t,ht,hw⟩ := mem_iUnion₂.mp ((iff_of_eq e).mp hz)
    exact mem_iUnion₂.mpr ⟨t,by_contra fun h => hn (c t ht h hw),hw⟩
  have sub' : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ Y → z ∈ closure (Z \ B) := by
    have incl : ∀ᶠ z in 𝓝 (0 : Cn n), ∀ t ∈ retained S B, z ∈ W t → z ∈ closure (Z \ B) := by
      apply (eventually_all_finite small).mpr
      intro t ht
      have le : t.val ≤ S.val := ht.1.2.1
      rw [← show _ = t.val from w t,← show _ = S.val from rep] at le
      have m : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ W t → z ∈ Z := le
      have v : ∀ᶠ z in 𝓝 (0 : Cn n), z ∈ W t \ B → z ∈ Z \ B :=
        m.mono fun _ h k => ⟨h k.1,k.2⟩
      exact (closureLocal v).mono fun _ h hz => h (dense t ht hz)
    filter_upwards [incl] with z h
    intro hz
    obtain ⟨t,ht,hw⟩ := mem_iUnion₂.mp hz
    exact h t ht hw
  unfold RepresentsGerm
  rw [← show _ = T.val from et, Germ.coe_eq]
  filter_upwards [closureLocal sub,closedLocal et,sub'] with z h1 h2 h3
  exact propext ⟨fun h => h2 (h1 h),h3⟩


lemma recenterRetained (a b : Cn n) (S : AnalyticSetGerm b) (B : Set (Cn n))
    {T : AnalyticSetGerm b} (h : T ∈ retained S B) :
    recenter a b T ∈ retained (recenter a b S) (move a b ⁻¹' B) := by
  refine ⟨recenterBranch a b h.1,fun le => h.2 ?_⟩
  obtain ⟨_,W,_,_,e⟩ := T.property
  have r := recenterRep a (show RepresentsGerm T W from e)
  unfold RepresentsGerm at r
  rw [← r] at le
  rw [← e]
  have l : ∀ᶠ z in 𝓝 a, move a b z ∈ W → move a b z ∈ B := le
  exact (show ∀ᶠ z in 𝓝 b, z ∈ W → z ∈ B by
    filter_upwards [(moveTendsto b a).eventually l] with z hz
    simpa [move] using hz)

lemma undoMove (a b : Cn n) (B : Set (Cn n)) :
    move b a ⁻¹' (move a b ⁻¹' B) = B := by
  ext z
  simp [move]

lemma retentionAt {a : Cn n} {S : AnalyticSetGerm a} (rep : RepresentsGerm S Z)
    (hd : IsOpen D) (ha : a ∈ D) (hH : DifferentiableOn ℂ H D) :
    let B := {z | H z = 0}
    ∃ T : AnalyticSetGerm a, RepresentsGerm T (closure (Z \ B)) ∧
      (retained S B).Finite ∧ IsLUB (retained S B) T := by
  intro B
  let M := move 0 a
  have cont : Continuous M := (moveDiff 0 a).continuous
  have op : IsOpenMap M := by
    intro V hv
    have e : M '' V = move a 0 ⁻¹' V := by
      ext z
      constructor
      · rintro ⟨y,h,rfl⟩
        simpa [M,move] using h
      · exact fun h => ⟨move a 0 z,h,by simp [M,move]⟩
    exact e.symm ▸ hv.preimage (moveDiff a 0).continuous
  have mem : (0 : Cn n) ∈ M ⁻¹' D := by simpa [M,move] using ha
  have diff : DifferentiableOn ℂ (H ∘ M) (M ⁻¹' D) :=
    hH.comp (moveDiff 0 a).differentiableOn (mapsTo_preimage M D)
  obtain ⟨T,t,fin,lub⟩ := retentionOrigin (recenterRep 0 rep) (hd.preimage cont) mem diff
  change RepresentsGerm T (closure (M ⁻¹' (Z \ B))) at t
  rw [← op.preimage_closure_eq_closure_preimage cont] at t
  have t' := recenterRep a t
  unfold M at t'
  rw [undoMove] at t'
  let E := recenterIso a 0
  have e : E '' retained (recenter 0 a S) (M ⁻¹' B) = retained S B := by
    ext R
    constructor
    · rintro ⟨W,hw,rfl⟩
      have he := recenterRetained a 0 (recenter 0 a S) (move 0 a ⁻¹' B) hw
      rw [recenterCancel,undoMove] at he
      exact he
    · intro hr
      exact ⟨recenter 0 a R,recenterRetained 0 a S B hr,recenterCancel a 0 R⟩
  refine ⟨E T,t',?_⟩
  rw [← e]
  exact ⟨fin.image E,E.isLUB_image'.mpr lub⟩

lemma retainedCongr {a : Cn n} {S : AnalyticSetGerm a} {B C : Set (Cn n)}
    (rep : RepresentsGerm S Z) (eq : ∀ᶠ z in 𝓝 a, z ∈ Z → (z ∈ B ↔ z ∈ C)) :
    retained S B = retained S C := by
  ext T
  refine and_congr_right fun ht => not_congr ?_
  obtain ⟨_,W,_,_,e⟩ := T.property
  have sub : T.val ≤ S.val := ht.2.1
  rw [← e,← show _ = S.val from rep] at sub
  rw [← e]
  change (∀ᶠ z in 𝓝 a, z ∈ W → z ∈ B) ↔ (∀ᶠ z in 𝓝 a, z ∈ W → z ∈ C)
  have le : ∀ᶠ z in 𝓝 a, z ∈ W → z ∈ Z := sub
  exact ⟨fun h => ((h.and le).and eq).mono fun _ k hw => (k.2 (k.1.2 hw)).mp (k.1.1 hw),
    fun h => ((h.and le).and eq).mono fun _ k hw => (k.2 (k.1.2 hw)).mpr (k.1.1 hw)⟩

lemma analyticOfGerms (o : IsOpen D) (sub : Z ⊆ D)
    (localRep : ∀ a ∈ D, ∃ T : AnalyticSetGerm a, RepresentsGerm T Z) :
    IsAnalyticSubset D Z := by
  refine ⟨o,sub,fun a ha => ?_⟩
  obtain ⟨T,hT⟩ := localRep a ha
  obtain ⟨V,Y,hv,hy,e⟩ := T.property
  obtain ⟨W,ow,hw,_,k,f,hf,eqn⟩ := hy.2.2 _ hv
  obtain ⟨N,l,on',hn⟩ := _root_.mem_nhds_iff.mp (Germ.coe_eq.mp (hT.trans e.symm))
  have oo := (ow.inter o).inter on'
  refine ⟨_,oo,⟨⟨hw,ha⟩,hn⟩,fun _ h => h.1.2,k,f,
    fun i => (holomorphicIff oo).mpr ((powerDifferentiable (hf i)).mono
      fun _ h => h.1.1),fun z hz => ?_⟩
  exact (iff_of_eq (l hz.2)).trans (eqn z hz.1.1)

/-- Local component selection in the ambient chart. The defining function for
the deleted locus need only be given on the analytic set by local lifts. -/
lemma analyticRemoval {B Y : Set (Cn n)} (an : IsAnalyticSubset D Z)
    (eq : Y = Z ∩ closure (Z \ B))
    (lifts : ∀ a ∈ Z, ∃ (V : Set (Cn n)) (F : Cn n → ℂ), IsOpen V ∧ a ∈ V ∧
      DifferentiableOn ℂ F V ∧ ∀ᶠ z in 𝓝 a, z ∈ Z → (z ∈ B ↔ F z = 0)) :
    IsAnalyticSubset D Y ∧ ∀ a ∈ Z, ∃ S T : AnalyticSetGerm a,
      RepresentsGerm S Z ∧ RepresentsGerm T Y ∧ (retained S B).Finite ∧ IsLUB (retained S B) T := by
  have result (a : Cn n) (ha : a ∈ D) : ∃ S T : AnalyticSetGerm a,
      RepresentsGerm S Z ∧ RepresentsGerm T Y ∧ (retained S B).Finite ∧ IsLUB (retained S B) T := by
    let S : AnalyticSetGerm a :=
      ⟨((fun z => z ∈ Z) : Germ (𝓝 a) Prop),D,Z,ha,an,rfl⟩
    have rep : RepresentsGerm S Z := rfl
    obtain ⟨V,F,o,hv,d,e⟩ : ∃ (V : Set (Cn n)) (F : Cn n → ℂ), IsOpen V ∧ a ∈ V ∧
        DifferentiableOn ℂ F V ∧ ∀ᶠ z in 𝓝 a, z ∈ Z → (z ∈ B ↔ F z = 0) := by
      by_cases h : a ∈ Z
      · exact lifts a h
      have out : a ∉ closure Z := fun k => h ((closedLocal rep).self_of_nhds k)
      refine ⟨univ,fun _ => 0,isOpen_univ,mem_univ _,differentiableOn_const _,?_⟩
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds out] with z hz
      exact fun h' => (hz (subset_closure h')).elim
    let C := {z | F z = 0}
    obtain ⟨T,t,fin,lub⟩ := retentionAt rep o hv d
    have same : retained S B = retained S C := retainedCongr rep e
    refine ⟨S,T,rep,?_,same.symm ▸ fin,same.symm ▸ lub⟩
    have forward : ∀ᶠ z in 𝓝 a, z ∈ Z \ B → z ∈ Z \ C :=
      e.mono fun z he k => ⟨k.1,fun c => k.2 ((he k.1).mpr c)⟩
    have back : ∀ᶠ z in 𝓝 a, z ∈ Z \ C → z ∈ Z \ B :=
      e.mono fun z he k => ⟨k.1,fun b => k.2 ((he k.1).mp b)⟩
    unfold RepresentsGerm at t ⊢
    rw [eq,← t,Germ.coe_eq]
    filter_upwards [closureLocal forward,closureLocal back,closedLocal rep] with z hf hb hc
    exact propext ⟨fun k => hf k.2,fun k => ⟨hc (closure_mono sdiff_subset k),hb k⟩⟩
  refine ⟨analyticOfGerms an.1 (eq ▸ ?_) ?_,fun a ha => result a (an.2.1 ha)⟩
  · exact inter_subset_left.trans an.2.1
  · intro a ha
    obtain ⟨_,T,_,t,_⟩ := result a ha
    exact ⟨T,t⟩


lemma embeddedRemoval {P : Type*} [TopologicalSpace P] {c : P → Cn n}
    (emb : IsEmbedding c) {M E : Set P} (cl : IsClosed M) (an : IsAnalyticSubset D (c '' M))
    (lifts : ∀ p ∈ M, ∃ (V : Set (Cn n)) (F : Cn n → ℂ), IsOpen V ∧ c p ∈ V ∧
      DifferentiableOn ℂ F V ∧ ∀ q ∈ M, c q ∈ V → (q ∈ E ↔ F (c q) = 0)) :
    IsAnalyticSubset D (c '' closure (M \ E)) ∧
    ∀ p ∈ M, ∃ S T : AnalyticSetGerm (c p), RepresentsGerm S (c '' M) ∧
      RepresentsGerm T (c '' closure (M \ E)) ∧
      (retained S (c '' E)).Finite ∧ IsLUB (retained S (c '' E)) T := by
  have eq : c '' closure (M \ E) = (c '' M) ∩ closure (c '' M \ c '' E) := by
    rw [emb.closure_eq_preimage_closure_image,image_preimage_eq_inter_range,
      image_sdiff emb.injective]
    apply Subset.antisymm
    · rintro a ⟨ha,⟨p,rfl⟩⟩
      have hp : p ∈ closure M := by
        rw [emb.closure_eq_preimage_closure_image]
        exact closure_mono sdiff_subset ha
      exact ⟨mem_image_of_mem _ (cl.closure_subset hp),ha⟩
    · exact fun _ hx => ⟨hx.2,image_subset_range _ _ hx.1⟩
  have lift : ∀ a ∈ c '' M, ∃ (V : Set (Cn n)) (F : Cn n → ℂ), IsOpen V ∧ a ∈ V ∧
      DifferentiableOn ℂ F V ∧ ∀ᶠ z in 𝓝 a, z ∈ c '' M → (z ∈ c '' E ↔ F z = 0) := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨V,F,o,h,d,l⟩ := lifts p hp
    refine ⟨V,F,o,h,d,?_⟩
    filter_upwards [o.eventually_mem h] with z hz
    rintro ⟨q,hq,rfl⟩
    exact (emb.injective.mem_set_image).trans (l q hq hz)
  obtain ⟨hy,r⟩ := analyticRemoval an eq lift
  exact ⟨hy,fun p hp => r _ (mem_image_of_mem _ hp)⟩

end Branches

section Ambient
open Set
variable {m n : ℕ} {P : Type*} {c : P → Cn n}

def Liftable (c : P → Cn n) (f : P → ℂ) : Prop :=
  ∀ p : P, ∃ (W : Set (Cn n)) (F : Cn n → ℂ), IsOpen W ∧ c p ∈ W ∧
    DifferentiableOn ℂ F W ∧ ∀ q, c q ∈ W → f q = F (c q)

lemma Liftable.continuous [TopologicalSpace P] {f : P → ℂ}
    (l : Liftable c f) (hc : Continuous c) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨W,F,o,h,d,e⟩ := l p
  exact ((d.continuousOn.continuousAt (o.mem_nhds h)).comp hc.continuousAt).congr
    ((hc.continuousAt.eventually (o.eventually_mem h)).mono fun q hq => (e q hq).symm)

def baseCoord (e : AnalyticChart A.toLocalComplexSheaf m) (l : U ≤ e.domain)
    (y : U) := e.coord ⟨y.val,l y.property⟩

lemma baseEmbedding (e : AnalyticChart A.toLocalComplexSheaf m) (l : U ≤ e.domain) :
    IsEmbedding (baseCoord e l) := by
  have em : IsEmbedding (fun y : U => (⟨y.val,l y.property⟩ : e.domain)) :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal
  exact e.embedding.comp em

lemma projectedResidue (e : AnalyticChart A.toLocalComplexSheaf m)
    (y : e.domain) (b : germRing (e.coord y)) :
    IsLocalRing.residue (LocalAnalyticRing A y.val) (e.proj y b) =
      constantResidue A y.val (germValue (e.coord y) b) := by
  obtain ⟨v,_,ev,co,unit,_⟩ := (SpaceCharts.chartAlgebra e y).2
  let t := germValue (e.coord y) b
  have eq : germ A.ring.obj ⊤ y.val trivial (A.scalar ⊤ t) =
      germ A.ring.obj e.domain y.val y.property (A.scalar e.domain t) := by
    rw [← germ_res_apply A.ring.obj (homOfLE (show e.domain ≤ ⊤ from le_top)) y.val y.property,
      A.natural]
  change _ = IsLocalRing.residue (LocalAnalyticRing A y.val)
    (germ A.ring.obj ⊤ y.val trivial (A.scalar ⊤ t))
  rw [eq,← sub_eq_zero]
  refine (map_sub (IsLocalRing.residue (LocalAnalyticRing A y.val)) (e.proj y b)
    (germ A.ring.obj e.domain y.val y.property (A.scalar e.domain t))).symm.trans ?_
  apply (IsLocalRing.residue_eq_zero_iff (R := LocalAnalyticRing A y.val) _).mpr
  apply (unit (e.proj y b - germ A.ring.obj e.domain y.val y.property (A.scalar e.domain t))).mp
  rw [map_sub,ev,co,sub_eq_zero]

set_option maxHeartbeats 500000 in
lemma liftValues (e : AnalyticChart A.toLocalComplexSheaf m) (l : U ≤ e.domain)
    {s : Scalars A.ring U} {f : U → ℂ} (hf : Values A U s f) :
    Liftable (baseCoord e l) f := by
  intro p
  obtain ⟨V,F,hF,W,_,i,hp,h⟩ := SpaceCharts.sectionExtension e
    ⟨p.val,l p.property⟩ U p.property s
  have ow : IsOpen {q : U | q.val ∈ W} := W.isOpen.preimage continuous_subtype_val
  obtain ⟨N,o,eq⟩ := (baseEmbedding e l).isInducing.isOpen_iff.mp ow
  have pn : baseCoord e l p ∈ N := show p ∈ baseCoord e l ⁻¹' N by rw [eq]; exact hp
  refine ⟨V ∩ N,F,V.isOpen.inter o,⟨(h ⟨p.val,hp⟩).choose,pn⟩,
    (powerDifferentiable hF).mono inter_subset_left,fun q hq => ?_⟩
  have qw : q.val ∈ W := show q ∈ {z : U | z.val ∈ W} by rw [← eq]; exact hq.2
  obtain ⟨hy,ey⟩ := h ⟨q.val,qw⟩
  apply (constantResidue A q.val).injective
  rw [← hf q]
  change IsLocalRing.residue (LocalAnalyticRing A q.val)
    (germ A.ring.obj U q.val (i qw) s) = _
  rw [ey]
  exact projectedResidue (A := A) e ⟨q.val,l q.property⟩ (ambientGerm F V.isOpen hF _ hy)


lemma analyticCut {ι : Type} [Fintype ι] {D : Set (Cn n)}
    (an : IsAnalyticSubset D (range c)) (f : ι → P → ℂ)
    (hf : ∀ i, Liftable c (f i)) :
    IsAnalyticSubset D (c '' {p | ∀ i, f i p = 0}) := by
  classical
  refine ⟨an.1,(image_subset_range _ _).trans an.2.1,fun a ha => ?_⟩
  obtain ⟨W,o,hw,l,k,g,hg,eq⟩ := an.2.2 a ha
  by_cases h : a ∈ range c
  · obtain ⟨p,rfl⟩ := h
    choose V F ov v d e using fun i => hf i p
    let N := W ∩ ⋂ i, V i
    have op : IsOpen N := o.inter (isOpen_iInter_of_finite ov)
    have sub : N ⊆ W := inter_subset_left
    have sv (i) : N ⊆ V i := fun _ h => mem_iInter.mp h.2 i
    let E := Fintype.equivFin (Fin k ⊕ ι)
    let G : (Fin k ⊕ ι) → Cn n → ℂ := Sum.elim g F
    refine ⟨N,op,⟨hw,mem_iInter.mpr v⟩,sub.trans l,_,fun i => G (E.symm i),?_,?_⟩
    · intro i
      apply (holomorphicIff op).mpr
      change DifferentiableOn ℂ (G (E.symm i)) N
      cases E.symm i with
      | inl j => exact (powerDifferentiable (hg j)).mono sub
      | inr j => exact (d j).mono (sv j)
    · intro z hz
      have re : (∀ i, G (E.symm i) z = 0) ↔ ∀ j, G j z = 0 :=
        ⟨fun t j => by simpa using t (E j), fun t i => t (E.symm i)⟩
      refine Iff.trans ?_ re.symm
      constructor
      · rintro ⟨q,hq,rfl⟩ (j|j)
        · exact (eq _ hz.1).mp (mem_range_self q) j
        · exact (e j q (sv j hz)).symm.trans (hq j)
      · intro he
        obtain ⟨q,rfl⟩ := (eq _ hz.1).mpr (fun j => he (.inl j))
        exact ⟨q,fun j => (e j q (sv j hz)).trans (he (.inr j)),rfl⟩
  have ex : ∃ j, g j a ≠ 0 := by_contra fun ne => h ((eq a hw).mpr fun j =>
    by_contra fun hj => ne ⟨j,hj⟩)
  obtain ⟨j,hj⟩ := ex
  have oo := (powerDifferentiable (hg j)).continuousOn.isOpen_inter_preimage o
    (isOpen_ne (x := (0 : ℂ)))
  refine ⟨_,oo,⟨hw,hj⟩,inter_subset_left.trans l,k,g,fun i =>
    (holomorphicIff oo).mpr ((powerDifferentiable (hg i)).mono inter_subset_left),?_⟩
  intro z hz
  exact ⟨fun hm => (eq z hz.1).mp (image_subset_range _ _ hm),
    fun he => False.elim (hz.2 (he j))⟩

def joinCoord (c : P → Cn m) (p : P × Cn r) := Fin.append (c p.1) p.2

def first (r : ℕ) (z : Cn (m+r)) : Cn m := fun j => z (Fin.castAdd r j)

lemma firstDiff : Differentiable ℂ (first (m := m) r) := by
  unfold first
  fun_prop

lemma joinEmbedding [TopologicalSpace P] {b : P → Cn m} (hb : IsEmbedding b) :
    IsEmbedding (joinCoord (r := r) b) := by
  let J : Cn m × Cn r ≃ₜ Cn (m+r) := {
    toFun := fun p => Fin.append p.1 p.2
    invFun := fun z => (first r z,fun i => z (Fin.natAdd m i))
    left_inv := fun p => Prod.ext (funext (Fin.append_left p.1 p.2))
      (funext (Fin.append_right p.1 p.2))
    right_inv := fun _ => Fin.append_castAdd_natAdd
    continuous_toFun := by
      apply continuous_pi
      intro i
      induction i using Fin.addCases with
      | left j => simp only [Fin.append_left]; fun_prop
      | right j => simp only [Fin.append_right]; fun_prop
    continuous_invFun := by unfold first; fun_prop }
  exact J.isEmbedding.comp (hb.prodMap (Homeomorph.refl (Cn r)).isEmbedding)

lemma joinAnalytic {b : P → Cn m} {D : Set (Cn m)} (an : IsAnalyticSubset D (range b)) :
    IsAnalyticSubset (first r ⁻¹' D) (range (joinCoord (r := r) b)) := by
  have eq : range (joinCoord (r := r) b) = first r ⁻¹' range b := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.1,(funext (Fin.append_left (b p.1) p.2)).symm⟩
    · rintro ⟨p,hp⟩
      refine ⟨(p,fun i => z (Fin.natAdd m i)),?_⟩
      change Fin.append (b p) _ = z
      rw [hp]
      exact Fin.append_castAdd_natAdd
  rw [eq]
  exact analyticPreimage firstDiff an

lemma Liftable.base {b : P → Cn m} {f : P → ℂ} (l : Liftable b f) :
    Liftable (joinCoord (r := r) b) (fun p => f p.1) := by
  intro p
  obtain ⟨W,F,o,h,d,e⟩ := l p.1
  have eq (q : P × Cn r) : first r (joinCoord b q) = b q.1 :=
    funext (Fin.append_left _ _)
  refine ⟨_,F ∘ first r,o.preimage firstDiff.continuous,?_,
    d.comp firstDiff.differentiableOn (mapsTo_preimage _ W),fun q hq => ?_⟩
  · exact show first r (joinCoord b p) ∈ W by rwa [eq]
  · change first r (joinCoord b q) ∈ W at hq
    rw [eq] at hq
    rw [Function.comp_apply,eq]
    exact e _ hq

lemma Liftable.binary {f g : P → ℂ} (hf : Liftable c f) (hg : Liftable c g)
    (op : ℂ → ℂ → ℂ)
    (diff : ∀ (W : Set (Cn n)) (F G : Cn n → ℂ), DifferentiableOn ℂ F W →
      DifferentiableOn ℂ G W → DifferentiableOn ℂ (fun z => op (F z) (G z)) W) :
    Liftable c (fun p => op (f p) (g p)) := by
  intro p
  obtain ⟨V,F,o,h,d,e⟩ := hf p
  obtain ⟨W,G,o',h',d',e'⟩ := hg p
  exact ⟨V ∩ W,_,o.inter o',⟨h,h'⟩,
    diff _ F G (d.mono inter_subset_left) (d'.mono inter_subset_right),
    fun q hq => congrArg₂ op (e q hq.1) (e' q hq.2)⟩

lemma Liftable.mul {f g : P → ℂ} (hf : Liftable c f) (hg : Liftable c g) :
    Liftable c (fun p => f p * g p) :=
  hf.binary hg (· * ·) (fun _ _ _ d d' => d.mul d')

lemma Liftable.sum {ι : Type} [Fintype ι] {f : ι → P → ℂ} (hf : ∀ i, Liftable c (f i)) :
    Liftable c (fun p => ∑ i, f i p) := by
  intro p
  choose W F o h d e using fun i => hf i p
  refine ⟨_,fun z => ∑ i, F i z,isOpen_iInter_of_finite o,mem_iInter.mpr h,?_,?_⟩
  · exact DifferentiableOn.fun_sum fun i _ => (d i).mono (iInter_subset _ _)
  · exact fun q hq => Finset.sum_congr rfl fun i _ => e i q (mem_iInter.mp hq i)

lemma liftPower (b : P → Cn m) (i : Fin r) (k : ℕ) :
    Liftable (joinCoord b) (fun p : P × Cn r => p.2 i ^ k) := by
  intro p
  exact ⟨univ,fun z => z (Fin.natAdd m i) ^ k,isOpen_univ,mem_univ _,by fun_prop,
    fun q _ => by simp [joinCoord]⟩

lemma analyticEquations {b : U → Cn m} {D : Set (Cn m)}
    (an : IsAnalyticSubset D (range b))
    (lh : Liftable b h) (lg : ∀ i, Liftable b (g i)) (la : ∀ i j, Liftable b (a i j)) :
    IsAnalyticSubset (first r ⁻¹' D) (joinCoord b '' equations h g d a) := by
  let L : Fin r → U × Cn r → ℂ := fun i p => h p.1 * p.2 i - g i p.1
  let Q : Fin r → U × Cn r → ℂ := fun i p =>
    (p.2 i) ^ d i + ∑ j : Fin (d i), a i j p.1 * (p.2 i) ^ j.val
  let F : Fin r ⊕ Fin r → U × Cn r → ℂ := Sum.elim L Q
  have eq : equations h g d a = {p | ∀ i, F i p = 0} := by
    ext p
    exact ⟨fun hp i => Sum.rec (fun j => sub_eq_zero.mpr (hp j).1)
      (fun j => (hp j).2) i,fun hp j => ⟨sub_eq_zero.mp (hp (.inl j)),hp (.inr j)⟩⟩
  rw [eq]
  apply analyticCut (joinAnalytic an) F
  rintro (i|i)
  · have lw : Liftable (joinCoord b) (fun p : U × Cn r => p.2 i) := by
      simpa using liftPower b i 1
    exact (lh.base.mul lw).binary (lg i).base (· - ·) (fun _ _ _ u v => u.sub v)
  · have ls := Liftable.sum (fun j : Fin (d i) =>
      (la i j).base.mul (liftPower b i j.val))
    exact (liftPower b i (d i)).binary ls (· + ·) (fun _ _ _ u v => u.add v)


lemma baseAnalytic (e : AnalyticChart A.toLocalComplexSheaf m) (l : U ≤ e.domain) :
    ∃ D, IsAnalyticSubset D (range (baseCoord e l)) := by
  have ow : IsOpen {q : e.domain | q.val ∈ U} := U.isOpen.preimage continuous_subtype_val
  obtain ⟨N,o,eq⟩ := e.embedding.isInducing.isOpen_iff.mp ow
  have hN (q : e.domain) : e.coord q ∈ N ↔ q.val ∈ U :=
    show q ∈ e.coord ⁻¹' N ↔ q.val ∈ U by rw [eq]; rfl
  have ho := e.ambient.isOpen.inter o
  refine ⟨_,ho,?_,fun z hz => ⟨_,ho,hz,Subset.rfl,e.count,e.eqn,
    fun i => (holomorphicIff ho).mpr ((powerDifferentiable (e.holo i)).mono inter_subset_left),
    fun w hw => ?_⟩⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨e.inside _,(hN ⟨p.val,l p.property⟩).mpr p.property⟩
  · constructor
    · rintro ⟨p,rfl⟩
      exact (show baseCoord e l p ∈ {z | z ∈ e.ambient ∧ ∀ i, e.eqn i z = 0} from
        e.image ▸ mem_range_self (⟨p.val,l p.property⟩ : e.domain)).2
    · intro h
      have h' : w ∈ range e.coord := by rw [e.image]; exact ⟨hw.1,h⟩
      obtain ⟨q,rfl⟩ := h'
      exact ⟨⟨q.val,(hN q).mp hw.2⟩,rfl⟩

/-- In any base chart containing U, the fraction graph closure is analytic.
This also records the actual components retained at every point of Z. -/
lemma analyticGraph (e : AnalyticChart A.toLocalComplexSheaf m) (l : U ≤ e.domain)
    {s : Scalars A.ring U} (hs : Values A U s h)
    (hg : ∀ i, ∃ t, Values A U t (g i))
    (ha : ∀ i j, ∃ t, Values A U t (a i j))
    (he : FractionGraph U h g = {p | p ∈ equations h g d a ∧ h p.1 ≠ 0}) :
    let c := joinCoord (r := r) (baseCoord e l)
    let Z := equations h g d a
    let Y := closure (FractionGraph U h g)
    ∃ V : Set (Cn (m+r)), IsAnalyticSubset V (c '' Z) ∧ IsAnalyticSubset V (c '' Y) ∧
      ∀ p ∈ Z, ∃ S T : AnalyticSetGerm (c p),
        RepresentsGerm S (c '' Z) ∧ RepresentsGerm T (c '' Y) ∧
        (retained S (c '' {q | h q.1 = 0})).Finite ∧ IsLUB (retained S (c '' {q | h q.1 = 0})) T := by
  intro c Z Y
  obtain ⟨D,an⟩ := baseAnalytic e l
  have lh := liftValues e l hs
  have lg (i) := liftValues e l (hg i).choose_spec
  have la (i j) := liftValues e l (ha i j).choose_spec
  have az := analyticEquations an lh lg la
  have em := baseEmbedding e l
  have cl : IsClosed Z := closedEquations (lh.continuous em.continuous)
    (fun i => (lg i).continuous em.continuous) (fun i j => (la i j).continuous em.continuous)
  let E : Set (U × Cn r) := {q | h q.1 = 0}
  have hy : Y = closure (Z \ E) := congrArg closure he
  refine ⟨_,az,?_⟩
  rw [hy]
  apply embeddedRemoval (joinEmbedding em) cl az
  intro p _
  obtain ⟨W,F,o,hp,d',eq⟩ := lh.base p
  exact ⟨W,F,o,hp,d',fun q _ hq => iff_of_eq (congrArg (fun t => t = 0) (eq q hq))⟩

end Ambient
section ReducedEquations
open Set
variable {n : ℕ} {Z D : Set (Cn n)}

def VanishesOnGerm (Z : Set (Cn n)) (x : Cn n) (g : germRing x) : Prop :=
  Germ.LiftRel (fun p c => p → c = 0)
    ((fun y => y ∈ Z) : Germ (𝓝 x) Prop) g.val

lemma shiftedVanishing (a x : Cn n) (g : germRing (x-a)) :
    VanishesOnGerm Z x (translateGerm (x-a) x g) ↔
    VanishesOnGerm (move 0 a ⁻¹' Z) (x-a) g := by
  rcases g with ⟨_,f,_,rfl⟩
  change (∀ᶠ z in 𝓝 x, z ∈ Z → f (z-x+(x-a)) = 0) ↔
    ∀ᶠ z in 𝓝 (x-a), move 0 a z ∈ Z → f z = 0
  constructor
  · intro h
    have t : Tendsto (move 0 a) (𝓝 (x-a)) (𝓝 x) := by
      simpa [move] using (moveDiff 0 a).continuous.tendsto (x-a)
    filter_upwards [t.eventually h] with z hz
    simpa [move] using hz
  · intro h
    filter_upwards [(moveTendsto x (x-a)).eventually h] with z hz
    simpa [move] using hz

lemma generatorsAt (gen : Expected.reducedGenerators)
    {a : Cn n} (ha : a ∈ D) (an : IsAnalyticSubset D Z) :
    ∃ (W : Set (Cn n)) (o : IsOpen W) (_ : a ∈ W) (_ : W ⊆ D)
      (k : ℕ) (g : Fin k → Cn n → ℂ) (hg : ∀ i, HolomorphicOn (g i) W),
      ∀ x, ∀ hx : x ∈ W, ∀ b : germRing x, VanishesOnGerm Z x b ↔
        b ∈ Ideal.span (range fun i => ambientGerm (g i) o (hg i) x hx) := by
  let S : AnalyticSetGerm a := ⟨_,D,Z,ha,an,rfl⟩
  obtain ⟨V,o,h,k,f,hf,eq⟩ := gen (recenter 0 a S) _ (recenterRep 0
    (show RepresentsGerm S Z from rfl))
  let p : Cn n → Cn n := fun z => z - a
  have dp : Differentiable ℂ p := by unfold p; fun_prop
  let W := D ∩ p ⁻¹' V
  have ow : IsOpen W := an.1.inter (o.preimage dp.continuous)
  have H (i : Fin k) : HolomorphicOn (f i ∘ p) W :=
    (holomorphicIff ow).mpr ((powerDifferentiable (hf i)).comp dp.differentiableOn
      fun _ hz => hz.2)
  refine ⟨W,ow,⟨ha,show a - a ∈ V by rwa [sub_self]⟩,inter_subset_left,
    k,fun i => f i ∘ p,H,fun x hx b => ?_⟩
  let u := translateGerm (x-a) x
  let G := fun i => ambientGerm (f i) o (hf i) (x-a) hx.2
  let L := fun i => ambientGerm (f i ∘ p) ow (H i) x hx
  have ee : L = u ∘ G := by
    funext i
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact show (f i ∘ p) =ᶠ[𝓝 x] (fun z => f i (z-x+(x-a))) from
      Eventually.of_forall fun z => by simp [p]
  have inj : Function.Injective u :=
    Function.LeftInverse.injective (g := translateGerm x (x-a))
      (SpaceCharts.translate_cancel (x-a) x)
  obtain ⟨b,rfl⟩ := SpaceCharts.translate_onto (x-a) x b
  change VanishesOnGerm Z x (u b) ↔ u b ∈ Ideal.span (range L)
  rw [ee,range_comp,← Ideal.map_span,Ideal.mem_map_iff_of_surjective u
    (SpaceCharts.translate_onto _ _),shiftedVanishing]
  have en : VanishesOnGerm (move 0 a ⁻¹' Z) (x-a) b ↔ b ∈ Ideal.span (range G) :=
    eq _ hx.2 b
  rw [en]
  exact ⟨fun hb => ⟨b,hb,rfl⟩,fun ⟨t,ht,he⟩ => inj he ▸ ht⟩

lemma generatorLocus {x : Cn n} {k : ℕ} (g : Fin k → germRing x)
    (eq : ∀ b : germRing x, VanishesOnGerm Z x b ↔ b ∈ Ideal.span (range g))
    (cl : x ∈ closure Z → x ∈ Z) :
    x ∈ Z ↔ ∀ i, germValue x (g i) = 0 := by
  constructor
  · intro hx i
    have h := (eq (g i)).mpr (Ideal.subset_span (mem_range_self i))
    generalize g i = b at h ⊢
    rcases b with ⟨_,f,_,rfl⟩
    exact (show ∀ᶠ z in 𝓝 x, z ∈ Z → f z = 0 from h).self_of_nhds hx
  · intro h
    by_contra hn
    have out : x ∉ closure Z := fun hx => hn (cl hx)
    have one : VanishesOnGerm Z x 1 := by
      change ∀ᶠ z in 𝓝 x, z ∈ Z → (1 : ℂ) = 0
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds out] with z hz
      exact fun h' => False.elim (hz (subset_closure h'))
    have le : Ideal.span (range g) ≤ RingHom.ker (germValue x) := by
      rw [Ideal.span_le]
      rintro _ ⟨i,rfl⟩
      exact h i
    have bad : germValue x 1 = 0 := le ((eq _).mp one)
    exact one_ne_zero ((map_one (germValue x)).symm.trans bad)

end ReducedEquations

namespace ReducedGraph
open SpaceCharts SpaceCharts.Model
variable {n : ℕ} {Y : TopCat.{u}} (c : Y → Cn n)

/-- The reduced structure consists of scalar functions locally obtained by
restriction from the ambient space. -/
def predicate : TopCat.LocalPredicate (fun _ : Y => ℂ) where
  pred {V} f := ∀ y : V, ∃ a : Rep n, c y.val ∈ a.V ∧
    ∀ᶠ z in 𝓝 y.val, ∀ hz : z ∈ V, f ⟨z,hz⟩ = a.f (c z)
  res i f h y := by
    obtain ⟨a,m,e⟩ := h ⟨y.val,i.le y.property⟩
    exact ⟨a,m,e.mono fun _ he hz => he (i.le hz)⟩
  locality f h y := by
    obtain ⟨W,m,i,k⟩ := h y
    obtain ⟨a,b,e⟩ := k ⟨y.val,m⟩
    exact ⟨a,b,((W.isOpen.eventually_mem m).and e).mono fun _ he _ => he.2 he.1⟩

def functions (V : Opens Y) : Subring (V → ℂ) where
  carrier := {f | (predicate c).pred (U := V) f}
  zero_mem' := fun _ => ⟨constRep 0,trivial,Eventually.of_forall fun _ _ => rfl⟩
  one_mem' := fun _ => ⟨constRep 1,trivial,Eventually.of_forall fun _ _ => rfl⟩
  add_mem' := by
    intro f g h k y
    obtain ⟨a,m,e⟩ := h y
    obtain ⟨b,l,d⟩ := k y
    exact ⟨plus a b,⟨m,l⟩,(e.and d).mono fun _ h' hz =>
      congrArg₂ (· + ·) (h'.1 hz) (h'.2 hz)⟩
  neg_mem' := by
    intro f h y
    obtain ⟨a,m,e⟩ := h y
    exact ⟨minus a,m,e.mono fun _ h' hz => congrArg Neg.neg (h' hz)⟩
  mul_mem' := by
    intro f g h k y
    obtain ⟨a,m,e⟩ := h y
    obtain ⟨b,l,d⟩ := k y
    exact ⟨times a b,⟨m,l⟩,(e.and d).mono fun _ h' hz =>
      congrArg₂ (· * ·) (h'.1 hz) (h'.2 hz)⟩

def presheaf : Y.Presheaf RingCat where
  obj V := RingCat.of (functions c V.unop)
  map {V W} i := RingCat.ofHom ({
    toFun := fun f => ⟨fun y => f.val (i.unop y),(predicate c).res i.unop f.val f.property⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl } : functions c V.unop →+* functions c W.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def holSheaf : Rings Y := ⟨presheaf c,by
  apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget RingCat)).mpr
  exact TopCat.subpresheafToTypes.isSheaf (predicate c)⟩

variable {c} (hc : IsEmbedding c)
include hc

def restrictGerm (hc : IsEmbedding c) (y : Y) : germRing (c y) →+* Germ (𝓝 y) ℂ where
  toFun b := b.val.compTendsto c (hc.continuous.tendsto y)
  map_zero' := rfl
  map_one' := rfl
  map_add' := by rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩; rfl
  map_mul' := by rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩; rfl

lemma restrictZero (y : Y) (b : germRing (c y)) :
    restrictGerm hc y b = 0 ↔ VanishesOnGerm (Set.range c) (c y) b := by
  rcases b with ⟨_,f,_,rfl⟩
  change ((f ∘ c : Y → ℂ) : Germ (𝓝 y) ℂ) =
    ((fun _ : Y => (0 : ℂ)) : Germ (𝓝 y) ℂ) ↔ ∀ᶠ z in 𝓝 (c y), z ∈ Set.range c → f z = 0
  rw [Germ.coe_eq]
  have e := hc.isInducing.nhds_eq_comap y
  constructor
  · intro h
    rw [e] at h
    obtain ⟨W,hw,sub⟩ := h
    filter_upwards [hw] with z hz
    rintro ⟨p,rfl⟩
    exact sub hz
  · exact fun h => ((hc.continuous.tendsto y).eventually h).mono fun z hz =>
      hz (Set.mem_range_self z)

omit hc in
open Classical in
def extend {V : Opens Y} (f : functions c V) (y : Y) :=
  if h : y ∈ V then f.val ⟨y,h⟩ else 0

omit hc in
lemma extendEq {V : Opens Y} (f : functions c V) {y : Y} (hy : y ∈ V) :
    extend f y = f.val ⟨y,hy⟩ := by simp [extend,hy]

omit hc in
def germEval (hc : IsEmbedding c) (y : Y) (V : Opens Y) (hy : y ∈ V) :
    Scalars (holSheaf c) V →+* (restrictGerm hc y).range where
  toFun f := ⟨(extend (c := c) (V := V) f : Germ (𝓝 y) ℂ),by
    change functions c V at f
    obtain ⟨a,m,e⟩ := f.property ⟨y,hy⟩
    refine ⟨atPoint a (c y) m,?_⟩
    apply Germ.coe_eq.mpr
    filter_upwards [e,V.isOpen.eventually_mem hy] with z h hz
    exact ((extendEq f hz).trans (h hz)).symm⟩
  map_zero' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact (V.isOpen.eventually_mem hy).mono fun _ h => extendEq (0 : functions c V) h
  map_one' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact (V.isOpen.eventually_mem hy).mono fun _ h => extendEq (1 : functions c V) h
  map_add' := by
    intro f g
    change functions c V at f g
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [V.isOpen.eventually_mem hy] with z h
    exact (extendEq (f+g) h).trans (congrArg₂ (· + ·) (extendEq f h) (extendEq g h)).symm
  map_mul' := by
    intro f g
    change functions c V at f g
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [V.isOpen.eventually_mem hy] with z h
    exact (extendEq (f*g) h).trans (congrArg₂ (· * ·) (extendEq f h) (extendEq g h)).symm


lemma stalkIso (y : Y) :
    ∃ E : analyticStalk (holSheaf c) y ≃+* (restrictGerm hc y).range, ∀ V h s,
      E (germ (holSheaf c).obj V y h s) = germEval hc y V h s := by
  apply SpaceCharts.stalkPresentation (holSheaf c) y (germEval hc y)
  · intro V W i h s
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [V.isOpen.eventually_mem h] with z hz
    exact (extendEq (V := V) (c := c) ((holSheaf c).obj.map i.op s) hz).trans
      (extendEq (V := W) (c := c) s (i.le hz)).symm
  · intro V h s t eq
    change functions c V at s t
    have e : extend s =ᶠ[𝓝 y] extend t := Germ.coe_eq.mp (congrArg Subtype.val eq)
    obtain ⟨W,l,o,m⟩ := mem_nhds_iff.mp ((V.isOpen.eventually_mem h).and e)
    let j : (⟨W,o⟩ : Opens Y) ⟶ V := homOfLE fun _ hz => (l hz).1
    apply germ_ext (holSheaf c).obj ⟨W,o⟩ m j j
    apply Subtype.ext
    funext z
    obtain ⟨hv,he⟩ := l z.property
    exact (extendEq s hv).symm.trans (he.trans (extendEq t hv))
  · rintro ⟨_,g,rfl⟩
    obtain ⟨a,m,rfl⟩ := repExists g
    let V : Opens Y := ⟨c ⁻¹' a.V,a.V.isOpen.preimage hc.continuous⟩
    let s : functions c V := ⟨fun z => a.f (c z.val),fun z =>
      ⟨a,z.property,Eventually.of_forall fun _ _ => rfl⟩⟩
    refine ⟨V,m,s,?_⟩
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact (V.isOpen.eventually_mem m).mono fun _ h => extendEq s h

def quotientMap (hc : IsEmbedding c) (y : Y) :
    germRing (c y) →+* analyticStalk (holSheaf c) y :=
  (stalkIso hc y).choose.symm.toRingHom.comp (restrictGerm hc y).rangeRestrict

lemma quotientOnto (y : Y) : Function.Surjective (quotientMap hc y) :=
  (stalkIso hc y).choose.symm.surjective.comp (restrictGerm hc y).rangeRestrict_surjective

lemma quotientKer (y : Y) (b : germRing (c y)) :
    quotientMap hc y b = 0 ↔ VanishesOnGerm (Set.range c) (c y) b := by
  change (stalkIso hc y).choose.symm ((restrictGerm hc y).rangeRestrict b) = 0 ↔ _
  rw [map_eq_zero_iff _ (stalkIso hc y).choose.symm.injective,← restrictZero hc]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

lemma quotientRep (y : Y) (V : Opens Y) (hy : y ∈ V) (s : functions c V)
    (g : germRing (c y)) (f : Cn n → ℂ) (e : g.val = (f : Germ (𝓝 (c y)) ℂ))
    (h : ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ V, s.val ⟨z,hz⟩ = f (c z)) :
    germ (holSheaf c).obj V y hy s = quotientMap hc y g := by
  symm
  apply (stalkIso hc y).choose.symm_apply_eq.mpr
  refine Eq.trans ?_ ((stalkIso hc y).choose_spec V hy s).symm
  apply Subtype.ext
  change g.val.compTendsto _ (hc.continuous.tendsto y) = (extend s : Germ (𝓝 y) ℂ)
  rw [e,Germ.coe_compTendsto,Germ.coe_eq]
  filter_upwards [V.isOpen.eventually_mem hy,h] with z hz he
  exact ((extendEq s hz).trans (he hz)).symm

lemma reduced (y : Y) : IsReduced (analyticStalk (holSheaf c) y) := by
  constructor
  rintro x ⟨k,hk⟩
  obtain ⟨g,rfl⟩ := quotientOnto hc y x
  rw [← map_pow,quotientKer hc] at hk
  rw [quotientKer hc]
  rcases g with ⟨_,f,_,rfl⟩
  have e : ∀ᶠ z in 𝓝 (c y), z ∈ Set.range c → f z ^ k = 0 := hk
  exact e.mono fun _ h hz => eq_zero_of_pow_eq_zero (h hz)

lemma localAt (y : Y) : IsLocalRing (analyticStalk (holSheaf c) y) := by
  let := (stalkIso hc y).choose.toRingHom.domain_nontrivial
  exact IsLocalRing.of_surjective' ((quotientMap hc y).comp (translateGerm 0 (c y)))
    ((quotientOnto hc y).comp (translate_onto 0 (c y)))

def localSheaf (hc : IsEmbedding c) : LocalComplexSheaf Y where
  ring := holSheaf c
  comm V := fun (s t : functions c V) => mul_comm s t
  scalar _V := {
    toFun := fun b => ⟨fun _ => b,fun _ =>
      ⟨constRep b,trivial,Eventually.of_forall fun _ _ => rfl⟩⟩
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl }
  natural _ _ := rfl
  localRing := localAt hc

lemma charts (gen : Expected.reducedGenerators) {D : Set (Cn n)}
    (an : IsAnalyticSubset D (Set.range c)) (p : Y) :
    ∃ e : AnalyticChart (localSheaf hc) n, p ∈ e.domain ∧
      ∀ y : e.domain, e.coord y = c y.val ∧
        ∀ (g : germRing (e.coord y)) (b : germRing (c y)),
          HEq g b → e.proj y g = quotientMap hc y.val b := by
  obtain ⟨W,o,m,l,k,g,hg,eq⟩ := generatorsAt gen (an.2.1 (Set.mem_range_self p)) an
  let U : Opens Y := ⟨c ⁻¹' W,o.preimage hc.continuous⟩
  have locus (z : Cn n) (hz : z ∈ W) : z ∈ Set.range c ↔ ∀ i, g i z = 0 := by
    let S : AnalyticSetGerm z := ⟨_,D,Set.range c,l hz,an,rfl⟩
    have cl := (closedLocal (show RepresentsGerm S (Set.range c) from rfl)).self_of_nhds
    exact generatorLocus (fun i => ambientGerm (g i) o (hg i) z hz) (eq z hz) cl
  refine ⟨{
    domain := U
    coord := fun y => c y.val
    embedding := hc.comp IsEmbedding.subtypeVal
    ambient := ⟨W,o⟩
    count := k
    eqn := g
    holo := hg
    image := ?_
    inside := fun y => y.property
    proj := fun y => quotientMap hc y.val
    onto := fun y => quotientOnto hc y.val
    kernel := fun y b => (quotientKer hc y.val b).trans (eq _ y.property b)
    constants := ?_
    sections := ?_ },m,fun y => ⟨rfl,fun g b h => congrArg (quotientMap hc y.val) (eq_of_heq h)⟩⟩
  · ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y.property,(locus _ y.property).mp (Set.mem_range_self _)⟩
    · rintro ⟨hz,h⟩
      obtain ⟨y,rfl⟩ := (locus z hz).mpr h
      exact ⟨⟨y,hz⟩,rfl⟩
  · intro y t b hb
    exact (quotientRep hc y.val U y.property ((localSheaf hc).scalar U t)
      b (fun _ => t) hb (Eventually.of_forall fun _ _ => rfl)).symm
  · intro V f hf y hy
    let L : Opens Y := U ⊓ ⟨c ⁻¹' V,V.isOpen.preimage hc.continuous⟩
    let s : functions c L := ⟨fun z => f (c z.val),fun z =>
      ⟨⟨V,f,hf⟩,z.property.2,Eventually.of_forall fun _ _ => rfl⟩⟩
    exact ⟨L,inf_le_left,s,⟨y.property,hy⟩,fun z => ⟨z.property.2,
      quotientRep hc z.val L z.property s _ f rfl (Eventually.of_forall fun _ _ => rfl)⟩⟩

def graphSpace (hc : IsEmbedding c) (gen : Expected.reducedGenerators) {D : Set (Cn n)}
    (an : IsAnalyticSubset D (Set.range c)) : ComplexSpace Y where
  toLocalComplexSheaf := localSheaf hc
  hausdorff := hc.t2Space
  cover y := ⟨n,(charts hc gen an y).choose,(charts hc gen an y).choose_spec.1⟩

end ReducedGraph

namespace ReducedGraph
open SpaceCharts SpaceCharts.Model
variable {n : ℕ} {Y : TopCat.{u}} {c : Y → Cn n} (hc : IsEmbedding c)

open Opposite
variable {m : ℕ}

structure MapData (c : Y → Cn n) (A : ComplexSpace X) (m : ℕ) where
  π : Y ⟶ X
  e : AnalyticChart A.toLocalComplexSheaf m
  mem : ∀ y, π y ∈ e.domain
  F : Cn n → Cn m
  diff : Differentiable ℂ F
  eq : ∀ y, F (c y) = e.coord ⟨π y,mem y⟩

namespace MapData
variable (L : MapData c A m)

def point (y : Y) : L.e.domain := ⟨L.π y,L.mem y⟩

def ev (y : Y) : analyticStalk A.ring (L.π y) →+* ℂ :=
  (chartAlgebra L.e (L.point y)).2.choose

lemma evProj (y : Y) (g : germRing (L.e.coord (L.point y))) :
    L.ev y (L.e.proj (L.point y) g) = germValue _ g :=
  (chartAlgebra L.e (L.point y)).2.choose_spec.2.1 g

def pre (V : Opens X) : Opens Y := (Opens.map L.π).obj V

def value (V : Opens X) (z : L.pre V) : Scalars A.ring V →+* ℂ :=
  (L.ev z.val).comp (germ A.ring.obj V (L.π z.val) z.property).hom

lemma pullLocal (V : Opens X) (s : Scalars A.ring V) :
    (predicate c).pred (U := L.pre V) (fun z => L.value V z s) := by
  intro y
  obtain ⟨W,f,hf,U,l,i,hy,h⟩ := sectionExtension L.e (L.point y.val) V y.property s
  let a : Rep n := ⟨⟨L.F ⁻¹' W,W.isOpen.preimage L.diff.continuous⟩,f ∘ L.F,
    (holomorphicIff (W.isOpen.preimage L.diff.continuous)).mpr
      ((powerDifferentiable hf).comp L.diff.differentiableOn (Set.mapsTo_preimage _ _))⟩
  refine ⟨a,?_,?_⟩
  · change L.F (c y.val) ∈ W
    rw [L.eq]
    exact (h ⟨_,hy⟩).choose
  · have hu : ∀ᶠ z in 𝓝 y.val, L.π z ∈ U :=
      L.π.hom.continuous.continuousAt.eventually (U.isOpen.eventually_mem hy)
    filter_upwards [hu] with z hz hV
    obtain ⟨mz,ez⟩ := h ⟨L.π z,hz⟩
    change L.ev z (germ A.ring.obj V (L.π z) (i hz) s) = f (L.F (c z))
    refine Eq.trans (congrArg (L.ev z) ez) ?_
    rw [L.eq]
    exact L.evProj z _

def pullApp (V : Opens X) : Scalars A.ring V →+* functions c (L.pre V) where
  toFun s := ⟨fun z => L.value V z s,L.pullLocal V s⟩
  map_zero' := Subtype.ext (funext fun z => map_zero (L.value V z))
  map_one' := Subtype.ext (funext fun z => map_one (L.value V z))
  map_add' a b := Subtype.ext (funext fun z => map_add (L.value V z) a b)
  map_mul' a b := Subtype.ext (funext fun z => map_mul (L.value V z) a b)

def pull : A.ring ⟶ directImage L.π (holSheaf c) :=
  ⟨{ app := fun V => RingCat.ofHom (L.pullApp V.unop)
     naturality := by
       intro V W i
       apply RingCat.hom_ext
       apply RingHom.ext
       intro s
       apply Subtype.ext
       funext z
       exact congrArg (L.ev z.val) (germ_res_apply A.ring.obj i.unop _ z.property s) }⟩

lemma pullScalar (V : Opens X) (t : ℂ) :
    L.pullApp V (A.scalar V t) = (localSheaf hc).scalar (L.pre V) t := by
  apply Subtype.ext
  funext z
  change L.ev z.val (germ A.ring.obj V (L.π z.val) z.property (A.scalar V t)) = t
  have eq (W : Opens X) (hw : L.π z.val ∈ W) :
      germ A.ring.obj W (L.π z.val) hw (A.scalar W t) =
        germ A.ring.obj ⊤ (L.π z.val) trivial (A.scalar ⊤ t) := by
    rw [← germ_res_apply A.ring.obj (homOfLE (show W ≤ ⊤ from le_top)) (L.π z.val) hw,
      A.natural]
  refine Eq.trans (congrArg (L.ev z.val) ((eq V z.property).trans (eq L.e.domain (L.mem z.val)).symm)) ?_
  exact (chartAlgebra L.e (L.point z.val)).2.choose_spec.2.2.1 t

lemma pullGerm (B : ComplexSpace Y) (q : A.ring ⟶ directImage L.π B.ring)
    (y : Y) (V : Opens X) (h : L.π y ∈ V) (s : Scalars A.ring V) :
    analyticPullback B A L.π q y (germ A.ring.obj V _ h s) =
      germ B.ring.obj (L.pre V) y h (q.hom.app (op V) s) := by
  unfold analyticPullback
  refine Eq.trans (congrArg (fun t => stalkPushforward RingCat L.π B.ring.obj y t)
    (stalkFunctor_map_germ_apply V (L.π y) h q.hom s)) ?_
  simpa only [ConcreteCategory.comp_apply] using!
    ConcreteCategory.congr_hom (stalkPushforward_germ RingCat L.π B.ring.obj V y h)
      (q.hom.app (op V) s)


variable (gen : Expected.reducedGenerators) {D : Set (Cn n)}
  (an : IsAnalyticSubset D (Set.range c))

lemma pullProj (y : Y) (g : Cn m → ℂ) (b : germRing (L.e.coord (L.point y)))
    (e : b.val = (g : Germ (𝓝 (L.e.coord (L.point y))) ℂ)) :
    ∃ a : germRing (c y), a.val = (g ∘ L.F : Germ (𝓝 (c y)) ℂ) ∧
      quotientMap hc y a =
        analyticPullback (graphSpace hc gen an) A L.π L.pull y (L.e.proj (L.point y) b) := by
  obtain ⟨r,hr,rfl⟩ := repExists b
  have hr' : L.F (c y) ∈ r.V := by rw [L.eq]; exact hr
  let W : Opens (Cn n) := ⟨L.F ⁻¹' r.V,r.V.isOpen.preimage L.diff.continuous⟩
  have d : HolomorphicOn (r.f ∘ L.F) W :=
    (holomorphicIff W.isOpen).mpr
      ((powerDifferentiable r.H).comp L.diff.differentiableOn (Set.mapsTo_preimage _ _))
  refine ⟨ambientGerm _ W.isOpen d _ hr',?_,?_⟩
  · apply Germ.coe_eq.mpr
    have t : Tendsto L.F (𝓝 (c y)) (𝓝 (L.e.coord (L.point y))) := by
      simpa only [L.eq,point] using L.diff.continuous.tendsto (c y)
    exact (Germ.coe_eq.mp (show (r.f : Germ (𝓝 (L.e.coord (L.point y))) ℂ) = g from e)).comp_tendsto t
  obtain ⟨V,i,s,mv,hs⟩ := L.e.sections r.V r.f r.H (L.point y) hr
  obtain ⟨_,ey⟩ := hs ⟨_,mv⟩
  have eq : germ A.ring.obj V (L.π y) mv s =
      L.e.proj (L.point y) (atPoint r _ hr) := ey
  rw [← eq]
  refine Eq.trans ?_ (L.pullGerm (graphSpace hc gen an) L.pull y V mv s).symm
  symm
  apply quotientRep hc y (L.pre V) mv (L.pullApp V s) _ (r.f ∘ L.F) rfl
  refine Eventually.of_forall fun z hz => ?_
  obtain ⟨h',ez⟩ := hs ⟨L.π z,hz⟩
  change L.ev z (germ A.ring.obj V (L.π z) hz s) = r.f (L.F (c z))
  refine Eq.trans (congrArg (L.ev z) ez) ?_
  rw [L.eq]
  exact L.evProj z _


lemma unitReflect (y : Y) (b : analyticStalk A.ring (L.π y))
    (u : IsUnit (analyticPullback (graphSpace hc gen an) A L.π L.pull y b)) :
    IsUnit b := by
  obtain ⟨b,rfl⟩ := L.e.onto (L.point y) b
  obtain ⟨r,hr,rfl⟩ := repExists b
  obtain ⟨a,ea,eq⟩ := L.pullProj hc gen an y r.f (atPoint r _ hr) rfl
  have ua : IsUnit (quotientMap hc y a) := eq.symm ▸ u
  let v := (Germ.valueRingHom (X := Y) (E := ℂ) (x := y)).comp
    ((restrictGerm hc y).range.subtype.comp (stalkIso hc y).choose.toRingHom)
  have ne := (ua.map v).ne_zero
  have h : v (quotientMap hc y a) = r.f (L.F (c y)) := by
    change Germ.valueRingHom (((stalkIso hc y).choose
      ((stalkIso hc y).choose.symm ((restrictGerm hc y).rangeRestrict a))).val) = _
    rw [RingEquiv.apply_symm_apply]
    change Germ.valueRingHom (a.val.compTendsto c (hc.continuous.tendsto y)) = _
    rw [ea]
    rfl
  rw [h,L.eq] at ne
  apply of_not_not
  intro h'
  have val := ((chartAlgebra L.e (L.point y)).2.choose_spec.2.2.2.1 _).mpr h'
  exact ne ((L.evProj y _).symm.trans val)

lemma transport {p q : Cn n} (e : p = q) (b : germRing q) (g : Cn n → ℂ)
    (hb : b.val = (g : Germ (𝓝 q) ℂ)) :
    ∃ a : germRing p, a.val = (g : Germ (𝓝 p) ℂ) ∧ HEq a b := by
  subst p
  exact ⟨b,hb,HEq.rfl⟩

def morphism (hc : IsEmbedding c) (L : MapData c A m) (gen : Expected.reducedGenerators)
    {D : Set (Cn n)} (an : IsAnalyticSubset D (Set.range c)) :
    HolomorphicMorphism (graphSpace hc gen an) A where
  map := L.π
  pull := L.pull
  scalar := L.pullScalar hc
  localMap := L.unitReflect hc gen an
  representative p := by
    obtain ⟨E,hp,k⟩ := charts hc gen an p
    refine ⟨n,m,E,L.e,hp,?_⟩
    let V := (E.ambient : Set _) ∩ L.F ⁻¹' (L.e.ambient : Set _)
    have o : IsOpen V := E.ambient.isOpen.inter (L.e.ambient.isOpen.preimage L.diff.continuous)
    have coord (y : E.domain) : L.F (E.coord y) = L.e.coord (L.point y.val) :=
      (congrArg L.F (k y).1).trans (L.eq y.val)
    refine ⟨V,L.F,⟨E.inside _,?_⟩,Set.inter_subset_left,
      (holomorphicMapIff o).mpr L.diff.differentiableOn,fun _ h => h.2,
      fun y _ => ⟨L.mem y.val,coord y,fun g b e => ?_⟩⟩
    · exact show L.F (E.coord ⟨p,hp⟩) ∈ L.e.ambient by rw [coord]; exact L.e.inside _
    obtain ⟨a,ha,eq⟩ := L.pullProj hc gen an y.val g b e
    obtain ⟨t,ht,he⟩ := transport (k y).1 a _ ha
    exact ⟨t,ht,((k y).2 t a he).trans eq⟩

end MapData

end ReducedGraph

/-- The graph with its reduced structure, including the sheaf map and
the chart description of the first projection on every ambient germ. -/
lemma reducedProjection (gen : Expected.reducedGenerators)
    {m : ℕ} (e : AnalyticChart A.toLocalComplexSheaf m) (l : U ≤ e.domain)
    {s : Scalars A.ring U} (hs : Values A U s h)
    (hg : ∀ i, ∃ t, Values A U t (g i))
    (ha : ∀ i j, ∃ t, Values A U t (a i j))
    (he : FractionGraph U h g = {p | p ∈ equations h g d a ∧ h p.1 ≠ 0}) :
    let Z := equations h g d a
    let Y := closure (FractionGraph U h g)
    ∃ (B : ComplexSpace (TopCat.of Y)) (ν : HolomorphicMorphism B A),
      SpaceReduced B ∧ Embedded A U Y Z h B ∧ ∀ y : Y, ν.map y = y.val.1.val := by
  intro Z Y
  let c := joinCoord (r := r) (baseCoord e l)
  let b : TopCat.of Y → Cn (m+r) := fun y => c y.val
  obtain ⟨V,az,ay,branches⟩ := analyticGraph e l hs hg ha he
  have em : IsEmbedding b := (joinEmbedding (baseEmbedding e l)).comp IsEmbedding.subtypeVal
  have an : IsAnalyticSubset V (Set.range b) := by
    have eq : Set.range b = c '' Y := Set.range_domRestrict c Y
    rw [eq]
    exact ay
  let L : ReducedGraph.MapData b A m := {
    π := TopCat.ofHom ⟨fun y => y.val.1.val,continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)⟩
    e := e
    mem := fun y => l y.val.1.property
    F := first r
    diff := firstDiff
    eq := fun y => funext (Fin.append_left _ _) }
  refine ⟨ReducedGraph.graphSpace em gen an,L.morphism em gen an,ReducedGraph.reduced em,
    ⟨m,e,l,V,az,ay,?_,branches⟩,fun _ => rfl⟩
  intro y
  obtain ⟨E,hp,k⟩ := ReducedGraph.charts em gen an y
  exact ⟨E,hp,fun z => (k z).1⟩


section Representatives
open SpaceCharts

lemma valueMapExists (A : ComplexSpace X) (x : X) :
    ∃ v : analyticStalk A.ring x →+* ℂ, ∀ b : analyticStalk A.ring x,
    IsLocalRing.residue (LocalAnalyticRing A x) b = constantResidue A x (v b) := by
  obtain ⟨m,e,h⟩ := A.cover x
  let y : e.domain := ⟨x,h⟩
  obtain ⟨v,_,ev,_⟩ := (chartAlgebra e y).2
  refine ⟨v,fun b => ?_⟩
  obtain ⟨g,rfl⟩ := e.onto y b
  exact (projectedResidue (A := A) e y g).trans
    (congrArg (constantResidue A x) (ev g).symm)

def valAt (A : ComplexSpace X) (U : Opens X) (x : U) : Scalars A.ring U →+* ℂ :=
  (valueMapExists A x.val).choose.comp (germ A.ring.obj U x.val x.property).hom

def valFn (A : ComplexSpace X) (U : Opens X) (s : Scalars A.ring U) (x : U) :=
  valAt A U x s

lemma hasValues (A : ComplexSpace X) (U : Opens X) (s : Scalars A.ring U) :
    Values A U s (valFn A U s) :=
  fun y => (valueMapExists A y.val).choose_spec _

lemma regularDense (A : ComplexSpace X)
    (inj : ∀ x : X, ∃ i : LocalAnalyticRing A x →+* weakStalk A x,
      IsWeakRestriction A x i ∧ Function.Injective i) : Dense {x | RegularPoint A x} := by
  intro x
  by_contra h
  let V : Opens X := ⟨(closure {x | RegularPoint A x})ᶜ,isClosed_closure.isOpen_compl⟩
  obtain ⟨i,_,hi⟩ := inj x
  have no (y : X) (hy : y ∈ regPart A V) : False := hy.1 (subset_closure hy.2)
  have eq : (0 : weakSections A V) = 1 := by
    apply Subtype.ext
    exact TopCat.Presheaf.section_ext A.ring _ _ _ (fun y hy => (no y hy).elim)
  have bad : (0 : weakStalk A x) = 1 :=
    (map_zero (germ (weakSheaf A).obj V x h).hom).symm.trans
      ((congrArg (germ (weakSheaf A).obj V x h) eq).trans
        (map_one (germ (weakSheaf A).obj V x h).hom))
  exact zero_ne_one (hi ((map_zero i).trans (bad.trans (map_one i).symm)))

lemma regularValue {s : Scalars A.ring U} {x : X} (hx : x ∈ U) (hr : RegularPoint A x)
    (van : ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ U, valFn A U s ⟨z,hz⟩ = 0) :
    germ A.ring.obj U x hx s = 0 := by
  obtain ⟨k,e,h,ec⟩ := hr
  let y : e.domain := ⟨x,h⟩
  obtain ⟨V,f,hf,W,l,i,hw,ext⟩ := sectionExtension e y U hx s
  obtain ⟨m,eq⟩ := ext ⟨x,hw⟩
  have cover : (e.ambient : Set _) ⊆ Set.range e.coord := by
    rw [e.image]
    exact fun _ hz => ⟨hz,fun j => False.elim (by have := j.isLt; omega)⟩
  have ev : ∀ᶠ z in 𝓝 y, f (e.coord z) = 0 := by
    have t : Tendsto (Subtype.val : e.domain → X) (𝓝 y) (𝓝 x) :=
      continuous_subtype_val.tendsto y
    filter_upwards [t.eventually van,t (W.isOpen.mem_nhds hw)] with z hv hz
    obtain ⟨hV,ez⟩ := ext ⟨z.val,hz⟩
    apply (constantResidue A z.val).injective
    refine (projectedResidue (A := A) e z (ambientGerm f V.isOpen hf _ hV)).symm.trans ?_
    refine (congrArg (IsLocalRing.residue (LocalAnalyticRing A z.val)) ez.symm).trans ?_
    exact (hasValues A U s ⟨z.val,i hz⟩).trans
      (congrArg (constantResidue A z.val) (hv _))
  rw [e.embedding.isInducing.nhds_eq_comap] at ev
  obtain ⟨N,hn,sub⟩ := ev
  have zero : ambientGerm f V.isOpen hf (e.coord y) m = 0 := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [hn,e.ambient.isOpen.mem_nhds (e.inside y)] with z hz ha
    obtain ⟨w,rfl⟩ := cover ha
    exact sub hz
  exact eq.trans ((congrArg (e.proj y) zero).trans (map_zero _))

open Polynomial in
lemma integralEquation {R S T : Type*} [CommRing R] [Ring S] [CommRing T] [Algebra R T]
    [Nontrivial T] (i : R →+* S) (j : S →+* T) (inj : Function.Injective j)
    (comp : j.comp i = algebraMap R T) (b : S) (alg : IsIntegral R (j b)) :
    ∃ d : ℕ, 0 < d ∧ ∃ a : Fin d → R, b ^ d + ∑ k, i (a k) * b ^ k.val = 0 := by
  obtain ⟨p,mp,ep⟩ := alg
  have e : (j b) ^ p.natDegree + ∑ k ∈ Finset.range p.natDegree,
      algebraMap R T (p.coeff k) * (j b) ^ k = 0 := by
    conv at ep => lhs; arg 3; rw [mp.as_sum]
    simpa only [eval₂_add,eval₂_pow,eval₂_X,eval₂_finsetSum,eval₂_mul,eval₂_C] using ep
  have pos : 0 < p.natDegree := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at e
  refine ⟨p.natDegree,pos,fun k => p.coeff k.val,inj ?_⟩
  rw [← comp,← Fin.sum_univ_eq_sum_range] at e
  simpa only [map_add,map_pow,map_sum,map_mul,map_zero,RingHom.comp_apply] using e


lemma nonzeroDense {s : Scalars A.ring U}
    (dr : Dense {y : U | RegularPoint A y.val})
    (h : ∀ y : U, IsRegular (germ A.ring.obj U y.val y.property s : LocalAnalyticRing A y.val)) :
    Dense {y : U | valFn A U s y ≠ 0} := by
  intro x
  by_contra hn
  have ev : ∀ᶠ y in 𝓝 x, valFn A U s y = 0 :=
    (isClosed_closure.isOpen_compl.eventually_mem hn).mono fun y hy =>
      by_contra fun he => hy (subset_closure he)
  obtain ⟨y,hr,zero⟩ := ((mem_closure_iff_frequently.mp (dr x)).and_eventually
    (eventually_eventually_nhds.mpr ev)).exists
  let : IsLocalRing (analyticStalk A.ring y.val) := A.localRing y.val
  refine IsRegular.ne_zero (R := LocalAnalyticRing A y.val) (h y) ?_
  apply regularValue y.property hr
  rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq y]
  exact eventually_map.mpr (zero.mono fun z hz _ => hz)

def weakValue (A : ComplexSpace X) (U : Opens X) (x : regPart A U) :
    weakSections A U →+* ℂ :=
  (valAt A _ x).comp (weakSections A U).subtype

lemma weakResVal {V : Opens X} (l : V ≤ U) (b : weakSections A U)
    (x : X) (hx : x ∈ regPart A V) :
    weakValue A V ⟨x,hx⟩ (weakRestriction A (homOfLE l) b) =
      weakValue A U ⟨x,⟨l hx.1,hx.2⟩⟩ b :=
  congrArg (valueMapExists A x).choose
    (germ_res_apply A.ring.obj (regIncl A (homOfLE l)) x hx b.val)

lemma eventualWeakEq (x : X) (hx : x ∈ U) (b c : weakSections A U)
    (e : germ (weakSheaf A).obj U x hx b = germ (weakSheaf A).obj U x hx c) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ regPart A U,
      weakValue A U ⟨y,hy⟩ b = weakValue A U ⟨y,hy⟩ c := by
  obtain ⟨V,hv,l,k,eq⟩ := germ_eq (weakSheaf A).obj x hx hx b c e
  filter_upwards [V.isOpen.eventually_mem hv] with y h hy
  exact (weakResVal l.le b y ⟨h,hy.2⟩).symm.trans
    ((congrArg (weakValue A V ⟨y,⟨h,hy.2⟩⟩) eq).trans (weakResVal k.le c y ⟨h,hy.2⟩))

lemma ordinaryLift {x : X} (hx : x ∈ U)
    {i : LocalAnalyticRing A x →+* weakStalk A x} (hi : IsWeakRestriction A x i)
    (s : Scalars A.ring U) :
    ∃ b : weakSections A U, germ (weakSheaf A).obj U x hx b =
      i (germ A.ring.obj U x hx s) ∧ ∀ y : regPart A U,
        weakValue A U y b = valFn A U s ⟨y.val,y.property.1⟩ := by
  obtain ⟨b,hb,e⟩ := hi U hx s
  refine ⟨b,e.symm,fun y => ?_⟩
  change valAt A _ y b.val = _
  rw [hb]
  exact congrArg (valueMapExists A y.val).choose
    (germ_res_apply A.ring.obj (homOfLE (show regPart A U ≤ U from inf_le_left))
      y.val y.property s)

lemma spreadEquations {x : X} (hx : x ∈ U)
    {i : LocalAnalyticRing A x →+* weakStalk A x} (hi : IsWeakRestriction A x i)
    (f : weakSections A U) (s g : Scalars A.ring U) {d : ℕ} (a : Fin d → Scalars A.ring U)
    (mul : i (germ A.ring.obj U x hx g) =
      germ (weakSheaf A).obj U x hx f * i (germ A.ring.obj U x hx s))
    (poly : (germ (weakSheaf A).obj U x hx f) ^ d + ∑ k,
        i (germ A.ring.obj U x hx (a k)) * (germ (weakSheaf A).obj U x hx f) ^ k.val = 0) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ regPart A U,
      let z : U := ⟨y,hy.1⟩
      let w := weakValue A U ⟨y,hy⟩ f
      valFn A U s z * w = valFn A U g z ∧
        w ^ d + ∑ k, valFn A U (a k) z * w ^ k.val = 0 := by
  obtain ⟨b,eb,vb⟩ := ordinaryLift hx hi s
  obtain ⟨c,ec,vc⟩ := ordinaryLift hx hi g
  choose t et vt using fun k => ordinaryLift hx hi (a k)
  let G : weakSections A U →+* weakStalk A x := (germ (weakSheaf A).obj U x hx).hom
  have e1 : G c = G (f * b) := by
    rw [map_mul]
    exact ec.trans (mul.trans (congrArg (G f * ·) eb.symm))
  have e2 : G (f ^ d + ∑ k, t k * f ^ k.val) = G 0 := by
    have e (k) : G (t k) = i (germ A.ring.obj U x hx (a k)) := et k
    simp only [map_add,map_pow,map_sum,map_mul,map_zero,e]
    exact poly
  filter_upwards [eventualWeakEq x hx _ _ e1,eventualWeakEq x hx _ _ e2] with y h1 h2 hy
  specialize h1 hy
  specialize h2 hy
  simp only [map_mul,vb,vc] at h1
  simp only [map_add,map_pow,map_sum,map_mul,map_zero,vt] at h2
  exact ⟨(mul_comm _ _).trans h1.symm,h2⟩


lemma valRes {V : Opens X} (l : V ≤ U) (s : Scalars A.ring U) (y : V) :
    valFn A V (A.ring.obj.map (homOfLE l).op s) y = valFn A U s ⟨y.val,l y.property⟩ :=
  congrArg (valueMapExists A y.val).choose (germ_res_apply A.ring.obj
    (homOfLE l) y.val y.property s)

lemma restrictWeakGerm {V : Opens X} (l : V ≤ U) (x : X) (hx : x ∈ V) (b : weakSections A U) :
    germ (weakSheaf A).obj V x hx (weakRestriction A (homOfLE l) b) =
      germ (weakSheaf A).obj U x (l hx) b :=
  germ_res_apply (weakSheaf A).obj (homOfLE l) x hx b

lemma generatesRes {V : Opens X} (l : V ≤ U) (x : X) (hx : x ∈ V)
    (f : Fin r → weakSections A U) (gen : Generates A U x (l hx) f) :
    Generates A V x hx (fun j => weakRestriction A (homOfLE l) (f j)) := by
  obtain ⟨i,hi,inj,span⟩ := gen
  refine ⟨i,hi,inj,fun t => ?_⟩
  obtain ⟨a,eq⟩ := span t
  exact ⟨a,eq.trans (Finset.sum_congr rfl fun j _ =>
    congrArg (i (a j) * ·) (restrictWeakGerm l x hx (f j)).symm)⟩

structure Family (A : ComplexSpace X) (x : X) where
  V : Opens X
  hx : x ∈ V
  m : ℕ
  chart : AnalyticChart A.toLocalComplexSheaf m
  le : V ≤ chart.domain
  k : ℕ
  f : Fin k → weakSections A V
  span : Generates A V x hx f
  s : Scalars A.ring V
  reg : ∀ z : V, IsRegular (germ A.ring.obj V z.val z.property s : LocalAnalyticRing A z.val)
  g : Fin k → Scalars A.ring V
  d : Fin k → ℕ
  pos : ∀ j, 0 < d j
  a : ∀ j, Fin (d j) → Scalars A.ring V
  eq : ∀ y : regPart A V, ∀ j,
    let z : V := ⟨y.val,y.property.1⟩
    let w := weakValue A V y (f j)
    valFn A V s z * w = valFn A V (g j) z ∧
      w ^ d j + ∑ l, valFn A V (a j l) z * w ^ l.val = 0

lemma shrinkFamily {x : X} (hx : x ∈ U) {m : ℕ}
    (e : AnalyticChart A.toLocalComplexSheaf m) (l : U ≤ e.domain)
    (f : Fin r → weakSections A U) (span : Generates A U x hx f)
    (s : Scalars A.ring U)
    (reg : ∀ y : U, IsRegular (germ A.ring.obj U y.val y.property s : LocalAnalyticRing A y.val))
    (g : Fin r → Scalars A.ring U) (d : Fin r → ℕ) (hd : ∀ j, 0 < d j)
    (a : ∀ j, Fin (d j) → Scalars A.ring U)
    (ev : ∀ j, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ regPart A U,
      let z : U := ⟨y,hy.1⟩
      let w := weakValue A U ⟨y,hy⟩ (f j)
      valFn A U s z * w = valFn A U (g j) z ∧
        w ^ d j + ∑ k, valFn A U (a j k) z * w ^ k.val = 0) : Nonempty (Family A x) := by
  obtain ⟨W,sub,o,h⟩ := mem_nhds_iff.mp
    ((U.isOpen.eventually_mem hx).and (eventually_all.mpr ev))
  let V : Opens X := ⟨W,o⟩
  have b : V ≤ U := fun _ hz => (sub hz).1
  let R := A.ring.obj.map (homOfLE b).op
  refine ⟨⟨V,h,m,e,b.trans l,r,_,generatesRes b x h f span,R s,?_,
    fun j => R (g j),d,hd,fun j k => R (a j k),?_⟩⟩
  · intro y
    exact (germ_res_apply A.ring.obj (homOfLE b) y.val y.property s).symm ▸
      reg ⟨y.val,b y.property⟩
  · intro y j
    dsimp only [R]
    simp only [valRes]
    have eq : weakValue A V y (weakRestriction A (homOfLE b) (f j)) = _ :=
      weakResVal b (f j) y.val y.property
    rw [eq]
    exact (sub y.property.1).2 j ⟨b y.property.1,y.property.2⟩

lemma buildFamily {x : X} (hx : x ∈ U) (s : Scalars A.ring U)
    (reg : ∀ y : U, IsRegular (germ A.ring.obj U y.val y.property s : LocalAnalyticRing A y.val))
    (i : LocalAnalyticRing A x →+* weakStalk A x) (hi : IsWeakRestriction A x i)
    (inj : Function.Injective i)
    (j : weakStalk A x →+* meromorphicStalk A x) (hj : Function.Injective j)
    (comp : j.comp i = algebraMap (LocalAnalyticRing A x) (meromorphicStalk A x))
    (integral : ∀ b, IsIntegral (LocalAnalyticRing A x) (j b))
    (den : ∀ t, ∃ b, i b = t * i (germ A.ring.obj U x hx s)) : Nonempty (Family A x) := by
  let := stalkNoetherian A x
  obtain ⟨r,v,span⟩ := generatorsFromDenominator i _
    (regularInWeakRing x i j hj comp _ (reg ⟨x,hx⟩)) den
  choose g hg using fun k => den (v k)
  have eqn (k) := integralEquation i j hj comp (v k) (integral _)
  choose d hd a ha using eqn
  obtain ⟨V,hv,f,hf⟩ := commonRepresentatives (weakSheaf A) x v
  obtain ⟨W,hw,G,hG⟩ := commonRepresentatives A.ring x g
  choose T ht B hB using fun k => commonRepresentatives A.ring x (a k)
  obtain ⟨m,e,he⟩ := A.cover x
  have hT : ∀ᶠ z in 𝓝 x, ∀ k, z ∈ T k := eventually_all.mpr fun k =>
    (T k).isOpen.eventually_mem (ht k)
  obtain ⟨N,L,o,z⟩ := mem_nhds_iff.mp (((U ⊓ V) ⊓ (W ⊓ e.domain)).isOpen.eventually_mem
    (show x ∈ (U ⊓ V) ⊓ (W ⊓ e.domain) from ⟨⟨hx,hv⟩,hw,he⟩) |>.and hT)
  let R : Opens X := ⟨N,o⟩
  have lu : R ≤ U := fun _ h => (L h).1.1.1
  have lv : R ≤ V := fun _ h => (L h).1.1.2
  have lw : R ≤ W := fun _ h => (L h).1.2.1
  have le : R ≤ e.domain := fun _ h => (L h).1.2.2
  have lt (k) : R ≤ T k := fun _ h => (L h).2 k
  let F : Fin r → weakSections A R := fun k => weakRestriction A (homOfLE lv) (f k)
  let S : Scalars A.ring R := A.ring.obj.map (homOfLE lu).op s
  let Q : Fin r → Scalars A.ring R := fun k => A.ring.obj.map (homOfLE lw).op (G k)
  let C : ∀ k, Fin (d k) → Scalars A.ring R :=
    fun k l => A.ring.obj.map (homOfLE (lt k)).op (B k l)
  have vf (k) : germ (weakSheaf A).obj R x z (F k) = v k :=
    (restrictWeakGerm lv x z (f k)).trans (hf k)
  have vq (k) : germ A.ring.obj R x z (Q k) = g k :=
    (germ_res_apply A.ring.obj (homOfLE lw) x z (G k)).trans (hG k)
  have vc (k l) : germ A.ring.obj R x z (C k l) = a k l :=
    (germ_res_apply A.ring.obj (homOfLE (lt k)) x z (B k l)).trans (hB k l)
  refine shrinkFamily (show x ∈ R from z) e le F ⟨i,hi,inj,?_⟩ S ?_ Q d hd C ?_
  · intro t
    obtain ⟨b,hb⟩ := span t
    exact ⟨b,hb.trans (Finset.sum_congr rfl fun k _ => congrArg (i (b k) * ·) (vf k).symm)⟩
  · intro y
    exact (germ_res_apply A.ring.obj (homOfLE lu) y.val y.property s).symm ▸
      reg ⟨y.val,lu y.property⟩
  · intro k
    apply spreadEquations z hi (F k) S (Q k) (C k)
    · have vs : germ A.ring.obj R x z S = germ A.ring.obj U x hx s :=
        germ_res_apply A.ring.obj (homOfLE lu) x z s
      rw [vf,vs,vq]
      exact hg k
    · simp only [vf,vc]
      exact ha k


lemma weakCoordinates {m : ℕ} (e : AnalyticChart A.toLocalComplexSheaf m)
    (l : U ≤ e.domain) (f : Fin r → weakSections A U) :
    ∃ F : U → Cn r, ContinuousOn F {y | RegularPoint A y.val} ∧
      ∀ y : U, ∀ hy : y.val ∈ regPart A U, ∀ i, F y i = weakValue A U ⟨y.val,hy⟩ (f i) := by
  classical
  let F : U → Cn r := fun y i => if hy : y.val ∈ regPart A U then
    weakValue A U ⟨y.val,hy⟩ (f i) else 0
  refine ⟨F,?_,fun y hy i => dite_eq_left hy⟩
  let S := {y : U | RegularPoint A y.val}
  let t : S → regPart A U := fun y => ⟨y.val.val,y.val.property,y.property⟩
  have ct : Continuous t :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have le : regPart A U ≤ e.domain := inf_le_left.trans l
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_pi
  intro i
  have c := ((liftValues e le (hasValues A _ (f i).val)).continuous
    (baseEmbedding e le).continuous).comp ct
  exact c.congr (fun y => (show F y.val i = weakValue A U (t y) (f i) from
    dite_eq_left (t y).property).symm)

lemma graphFromFamily (limit : Expected.weakUniqueLimit.{u})
    (gen : Expected.reducedGenerators) (red : SpaceReduced A) (x : X)
    (irr : _root_.IsDomain (LocalAnalyticRing A x) ∨
      ∃ (n : ℕ) (e : AnalyticChart A.toLocalComplexSheaf n) (hx : x ∈ e.domain)
        (S : OriginGerm n), IrreducibleGerm S ∧
          RepresentsGerm S {z | z + e.coord ⟨x,hx⟩ ∈ Set.range e.coord})
    (dense : Dense {x | RegularPoint A x}) (D : Family A x) :
    ∃ (U : Opens X) (hx : x ∈ U) (r : ℕ) (f : Fin r → weakSections A U)
      (s : Scalars A.ring U) (h : U → ℂ) (g : Fin r → U → ℂ)
      (d : Fin r → ℕ) (a : ∀ i, Fin (d i) → U → ℂ),
      Generates A U x hx f ∧ Values A U s h ∧
      (∀ y : U, IsRegular (germ A.ring.obj U y.val y.property s : LocalAnalyticRing A y.val)) ∧
      Dense {y : U | h y ≠ 0} ∧
      (∀ i, ∃ t, Values A U t (g i)) ∧
      (∀ i, 0 < d i ∧ ∀ j, ∃ t, Values A U t (a i j)) ∧
      let Z : Set (U × Cn r) := {p | ∀ i, h p.1 * p.2 i = g i p.1 ∧
        (p.2 i) ^ d i + ∑ j : Fin (d i), a i j p.1 * (p.2 i) ^ j.val = 0}
      let Y := closure (FractionGraph U h g)
      FiniteOver U Z ∧ Y ⊆ Z ∧
      FractionGraph U h g = {p | p ∈ Z ∧ h p.1 ≠ 0} ∧
      Y = closure (RegularGraph A U f) ∧
      RegularGraph A U f = {p | p ∈ Y ∧ RegularPoint A p.1.val} ∧
      FiniteOver U Y ∧ (∀ y : U, ∃ w, (y,w) ∈ Y) ∧
      (∃! w, (⟨x,hx⟩,w) ∈ Y) ∧
      ∃ (B : ComplexSpace (TopCat.of Y)) (ν : HolomorphicMorphism B A),
        SpaceReduced B ∧ Embedded A U Y Z h B ∧ ∀ y : Y, ν.map y = y.val.1.val := by
  obtain ⟨V,hx,m,e,l,k,f,span,s,reg,g,d,pos,a,eq⟩ := D
  have dr : Dense {y : V | RegularPoint A y.val} :=
    dense.preimage V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  have dh := nonzeroDense dr reg
  obtain ⟨F,cf,ev⟩ := weakCoordinates e l f
  let H := valFn A V s
  let G := fun i => valFn A V (g i)
  let C := fun i j => valFn A V (a i j)
  have rep (y : V) (hy : y.val ∈ regPart A V) (i) :
      sectionResidue A _ y.val hy (f i).val = constantResidue A y.val (F y i) := by
    rw [ev y hy]
    exact hasValues A _ (f i).val ⟨y.val,hy⟩
  have co (t : Scalars A.ring V) := (liftValues e l (hasValues A V t)).continuous
    (baseEmbedding e l).continuous
  have he (y : V) (hr : RegularPoint A y.val) : (y,F y) ∈ equations H G d C := by
    intro i
    have hy : y.val ∈ regPart A V := ⟨y.property,hr⟩
    simpa only [ev y hy i] using eq ⟨y.val,hy⟩ i
  obtain ⟨fz,sub,fr,ce,rg,fy,onto,one⟩ := modelProperties limit red x hx irr F cf dr rep
    (co s) (fun i => co (g i)) dh pos (fun i j => co (a i j)) he
  have hg : ∀ i, ∃ t, Values A V t (G i) := fun i => ⟨g i,hasValues A V _⟩
  have ha : ∀ i j, ∃ t, Values A V t (C i j) := fun i j => ⟨a i j,hasValues A V _⟩
  exact ⟨V,hx,k,f,s,H,G,d,C,span,hasValues A V s,reg,dh,hg,fun i => ⟨pos i,ha i⟩,
    fz,sub,fr,ce,rg,fy,onto,one,reducedProjection gen e l (hasValues A V s) hg ha fr⟩

end Representatives
end FourVolumes.AN05.GraphModel

namespace FourVolumes.AN05
open GraphModel

theorem graphClosure : Expected.graphClosure.{u} := by
  intro X A red x irr
  have dense := regularDense A (fun y => by
    obtain ⟨i,_,hi,inj,_⟩ := integralWeak A red y
    exact ⟨i,hi,inj⟩)
  obtain ⟨U,hx,s,H⟩ := denominator A red x
  obtain ⟨i,j,hi,inj,hj,comp,int,_⟩ := integralWeak A red x
  have mul := multiplicationIntoBase (A := A) x hx s i hi (H x hx).2
  obtain ⟨D⟩ := buildFamily hx s (fun y => (H y.val y.property).1)
    i hi inj j hj comp (fun b => (int _).mp ⟨b,rfl⟩) mul
  exact graphFromFamily weakUniqueLimit reducedGenerators red x irr dense D

end FourVolumes.AN05
