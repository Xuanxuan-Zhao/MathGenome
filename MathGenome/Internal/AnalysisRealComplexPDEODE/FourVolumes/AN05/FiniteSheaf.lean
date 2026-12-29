import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FiniteSheaf
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FiberManyVariables
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import Mathlib.Algebra.Polynomial.Eval.Degree

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FiberManyVariables
noncomputable section
open Filter Topology TopologicalSpace Polynomial Set
namespace FourVolumes.AN05.FiniteSheaf
variable {d r : ℕ} (B : Box d r)
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

lemma baseDiff : Differentiable ℂ (@base d r) := by
  unfold base
  fun_prop

lemma ambientOpen : IsOpen (ambient B) := by
  exact (B.D.isOpen.preimage baseDiff.continuous).inter
    ((SpaceCharts.discOpen 0 B.radius).preimage (show Continuous (@trans d r) by
      unfold trans; fun_prop))

lemma eqn_sum (i : Fin r) (z : Cn (d+r)) (hz : base z ∈ B.D) :
    eqn B i z = ∑ j ∈ Finset.range (B.deg i + 1),
      (B.W i (base z)).coeff j * (trans z i)^j := by
  rw [eqn, eval_eq_sum_range, B.degree i _ hz]

lemma eqnDiff (i : Fin r) :
    DifferentiableOn ℂ (eqn B i) ((@base d r) ⁻¹' B.D) := by
  refine DifferentiableOn.congr
    (f := fun z => ∑ j ∈ Finset.range (B.deg i + 1),
      (B.W i (base z)).coeff j * (trans z i)^j) ?_ (fun z hz => eqn_sum B i z hz)
  apply DifferentiableOn.fun_sum
  intro j _
  exact ((powerDifferentiable (B.holo i j)).comp baseDiff.differentiableOn
    (fun _ h => h)).mul (by unfold trans; fun_prop)

lemma eqnHolo (i : Fin r) : HolomorphicOn (eqn B i) (ambient B) :=
  (holomorphicIff (ambientOpen B)).mpr ((eqnDiff B i).mono fun _ hz => hz.1)

lemma transInside {z : Cn (d+r)} (hz : base z ∈ B.D) (he : ∀ i, eqn B i z = 0) :
    trans z ∈ polydisc 0 B.radius := by
  intro i
  simpa using B.inside i _ hz (trans z i) (he i)

lemma compactLocus (K : Set (Cn d)) (h : K ⊆ B.D) (hc : IsCompact K) :
    IsCompact (locus B K) := by
  let L := Set.pi Set.univ (fun i => Metric.closedBall (0 : ℂ) (B.radius.val i))
  have hl : IsCompact L := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  let join : Cn d × Cn r → Cn (d+r) := fun p => Fin.append p.1 p.2
  have hj : Continuous join := by
    apply continuous_pi
    intro i
    induction i using Fin.addCases with
    | left j => simp only [join,Fin.append_left]; fun_prop
    | right j => simp only [join,Fin.append_right]; fun_prop
  let A := join '' (K ×ˢ L)
  have ha : IsCompact A := (hc.prod hl).image hj
  have hk : ∀ z ∈ A, base z ∈ K := by
    rintro _ ⟨⟨x,w⟩,hp,rfl⟩
    have e : base (join (x,w)) = x := funext (Fin.append_left x w)
    rw [e]; exact hp.1
  let G : Cn (d+r) → Cn r := fun z i => eqn B i z
  have hg : ContinuousOn G A := continuousOn_pi.mpr fun i =>
    (eqnDiff B i).continuousOn.mono fun z hz => h (hk z hz)
  have eq : locus B K = A ∩ G ⁻¹' {0} := by
    ext z
    constructor
    · rintro ⟨hz,hk',he⟩
      refine ⟨⟨(base z,trans z),⟨hk',?_⟩,Fin.append_castAdd_natAdd⟩,funext he⟩
      intro i _
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact (hz.2 i).le
    · rintro ⟨hz,he⟩
      have e : ∀ i, eqn B i z = 0 := fun i => congrFun (show G z = 0 from he) i
      exact ⟨⟨h (hk z hz),transInside B (h (hk z hz)) e⟩,hk z hz,e⟩
  rw [eq]
  exact ha.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed ha.isClosed isClosed_singleton) inter_subset_left

lemma finiteFiber (x : Cn d) (hx : x ∈ B.D) : (locus B {x}).Finite := by
  classical
  let S := fun i => ((B.W i x).roots.toFinset : Set ℂ)
  have hs : {w : Cn r | ∀ i, w i ∈ S i}.Finite :=
    Set.Finite.pi' (fun i => Finset.finite_toSet _)
  apply (hs.image (fun w => Fin.append x w)).subset
  rintro z ⟨_,hxz,he⟩
  change base z = x at hxz
  refine ⟨trans z,fun i => ?_,?_⟩
  · change trans z i ∈ (B.W i x).roots.toFinset
    rw [Multiset.mem_toFinset, mem_roots (B.monic i x hx).ne_zero, ← hxz]
    exact he i
  · rw [← hxz]
    exact Fin.append_castAdd_natAdd

/-- The projection is holomorphic, proper and has finite fibers. -/
theorem finiteGeometry_conditional : Expected.finiteGeometry := by
  intro d r B
  exact ⟨ambientOpen B,(holomorphicMapIff (ambientOpen B)).mpr baseDiff.differentiableOn,
    eqnHolo B,compactLocus B,finiteFiber B⟩

variable (U : Opens (Cn d))
def cylinder (r : ℕ) : Opens (Cn (d+r)) :=
  ⟨(@base d r) ⁻¹' U,U.isOpen.preimage baseDiff.continuous⟩

def rep (c : coeffRing U) : Cn d → ℂ := c.property.choose

lemma repEq (c : coeffRing U) (x : U) : c.val x = rep U c x :=
  c.property.choose_spec.2 x

lemma repDiff (c : coeffRing U) : DifferentiableOn ℂ (rep U c) U :=
  c.property.choose_spec.1

variable {U}
lemma inCyl (z : locus B U) : z.val ∈ cylinder U r := z.property.2.1

def pull (z : locus B U) (c : coeffRing U) : germRing z.val :=
  ambientGerm (rep U c ∘ (@base d r)) (cylinder U r).isOpen
    ((holomorphicIff (cylinder U r).isOpen).mpr
      ((repDiff U c).comp baseDiff.differentiableOn (fun _ h => h))) z.val (inCyl B z)

lemma pull_eq (z : locus B U) (c : coeffRing U) (f : Cn d → ℂ)
    (hf : ∀ x : U, c.val x = f x) :
    (pull B z c).val = (f ∘ (@base d r) : Germ (𝓝 z.val) ℂ) := by
  apply Germ.coe_eq.mpr
  filter_upwards [(cylinder U r).isOpen.mem_nhds (inCyl B z)] with y hy
  exact (repEq U c ⟨base y,hy⟩).symm.trans (hf _)

def pullHom (z : locus B U) : coeffRing U →+* germRing z.val where
  toFun := pull B z
  map_zero' := Subtype.ext (pull_eq B z 0 (fun _ => 0) (fun _ => rfl))
  map_one' := Subtype.ext (pull_eq B z 1 (fun _ => 1) (fun _ => rfl))
  map_add' a b := Subtype.ext (pull_eq B z (a+b) (rep U a + rep U b)
    (fun x => congrArg₂ (· + ·) (repEq U a x) (repEq U b x)))
  map_mul' a b := Subtype.ext (pull_eq B z (a*b) (rep U a * rep U b)
    (fun x => congrArg₂ (· * ·) (repEq U a x) (repEq U b x)))

def variableGerm (z : locus B U) (i : Fin r) : germRing z.val :=
  ambientGerm (fun y : Cn (d+r) => trans y i) isOpen_univ
    ((holomorphicIff isOpen_univ).mpr (by unfold trans; fun_prop)) z.val trivial

def liftEval (z : locus B U) : Poly (r := r) U →+* germRing z.val :=
  MvPolynomial.eval₂Hom (pullHom B z) (variableGerm B z)

def evaluate (U : Opens (Cn d)) : Poly (r := r) U →+* Family B U :=
  RingHom.pi fun z : locus B U => (Ideal.Quotient.mk (idealAt B z.val)).comp (liftEval B z)

variable {V : Opens (Cn d)}

def restrictCoeff (i : V ≤ U) : coeffRing U →+* coeffRing V where
  toFun c := ⟨fun x => c.val ⟨x.val,i x.property⟩, rep U c, (repDiff U c).mono i,
    fun x => repEq U c ⟨x.val,i x.property⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

abbrev includePoint (i : V ≤ U) (z : locus B V) : locus B U :=
  ⟨z.val,z.property.1,i z.property.2.1,z.property.2.2⟩

/-- Evaluation is compatible with restriction even though the chosen
representatives of a coefficient on the two opens may differ. -/
lemma evaluate_restrict (i : V ≤ U) (p : Poly (r := r) U) (z : locus B V) :
    evaluate B V (MvPolynomial.map (restrictCoeff i) p) z =
      evaluate B U p (includePoint B i z) := by
  have h : (liftEval B z).comp (MvPolynomial.map (restrictCoeff i)) =
      liftEval B (includePoint B i z) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,MvPolynomial.map_C,liftEval,liftEval,
        MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C]
      exact Subtype.ext (pull_eq B z (restrictCoeff i c) (rep U c)
        fun x => repEq U c ⟨x.val,i x.property⟩)
    · intro j
      rw [RingHom.comp_apply,MvPolynomial.map_X,liftEval,liftEval,
        MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']
      rfl
  exact congrArg (Ideal.Quotient.mk (idealAt B z.val)) (DFunLike.congr_fun h p)

lemma polyRep (p : Poly (r := r) U) :
    ∃ f : Cn (d+r) → ℂ, DifferentiableOn ℂ f (cylinder U r) ∧
      ∀ z : locus B U, (liftEval B z p).val = (f : Germ (𝓝 z.val) ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨rep U c ∘ base,(repDiff U c).comp baseDiff.differentiableOn (fun _ h => h),
      fun z => by rw [liftEval,MvPolynomial.eval₂Hom_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨f,hf,h⟩ := hp
    obtain ⟨g,hg,k⟩ := hq
    refine ⟨f+g,hf.add hg,fun z => ?_⟩
    rw [map_add,Subring.coe_add,h,k]
    rfl
  | mul_X p i hp =>
    obtain ⟨f,hf,h⟩ := hp
    refine ⟨f * (fun y => trans y i),hf.mul (by unfold trans; fun_prop),fun z => ?_⟩
    rw [map_mul,Subring.coe_mul,h,liftEval,MvPolynomial.eval₂Hom_X']
    rfl

lemma polySection (p : Poly (r := r) U) : Section B U (evaluate B U p) := by
  obtain ⟨f,hf,h⟩ := polyRep B p
  exact fun z => ⟨cylinder U r,f,(holomorphicIff (cylinder U r).isOpen).mpr hf,
    inCyl B z,fun y _ => congrArg (Ideal.Quotient.mk (idealAt B y.val)) (Subtype.ext (h y))⟩

variable (hU : U ≤ B.D)
def wCoeff (hU : U ≤ B.D) (i : Fin r) (j : ℕ) : coeffRing U :=
  ⟨fun x => (B.W i x).coeff j,_,(powerDifferentiable (B.holo i j)).mono hU,fun _ => rfl⟩

def relation (hU : U ≤ B.D) (i : Fin r) : Poly (r := r) U :=
  ∑ j ∈ Finset.range (B.deg i + 1),
    MvPolynomial.C (wCoeff B hU i j) * MvPolynomial.X i ^ j

include hU in
lemma relation_germ (i : Fin r) (z : locus B U) :
    (liftEval B z (relation B hU i)).val = (eqn B i : Germ (𝓝 z.val) ℂ) := by
  let coeF : (Cn (d+r) → ℂ) →+* Germ (𝓝 z.val) ℂ := Germ.coeRingHom _
  let F := fun j (y : Cn (d+r)) => (B.W i (base y)).coeff j
  let T := fun y : Cn (d+r) => trans y i
  have e : (eqn B i : Germ (𝓝 z.val) ℂ) =
      coeF (∑ j ∈ Finset.range (B.deg i + 1), F j * T ^ j) := by
    apply Germ.coe_eq.mpr
    filter_upwards [(cylinder U r).isOpen.mem_nhds (inCyl B z)] with y hy
    simpa only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,F,T] using eqn_sum B i y (hU hy)
  rw [e,relation,map_sum,map_sum]
  change (germRing z.val).subtype _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_pow,map_mul,map_pow,map_mul,map_pow]
  unfold liftEval
  rw [MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X']
  exact congrArg (· * coeF T ^ j)
    (pull_eq B z (wCoeff B hU i j) (fun x => (B.W i x).coeff j) (fun _ => rfl))

lemma relations_le_kernel (hU : U ≤ B.D) :
    Ideal.span (Set.range (relation B hU)) ≤ RingHom.ker (evaluate B U) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply RingHom.mem_ker.mpr
  funext z
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (show liftEval B z (relation B hU i) ∈
      {g : germRing z.val | ∃ j, g.val = (eqn B j : Germ (𝓝 z.val) ℂ)}
      from ⟨i,relation_germ B hU i z⟩))

lemma reducePower {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x : S) (m : ℕ) (w : ℕ → R) (hm : w m = 1)
    (he : ∑ j ∈ Finset.range (m+1), f (w j) * x ^ j = 0) (n : ℕ) :
    ∃ c : Fin m → R, x ^ n = ∑ j, f (c j) * x ^ j.val := by
  classical
  rw [Finset.sum_range_succ,hm,map_one,one_mul] at he
  have hx : x ^ m = - ∑ j ∈ Finset.range m, f (w j) * x ^ j :=
    eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < m
    · refine ⟨fun j => if j = ⟨n,hn⟩ then 1 else 0,?_⟩
      simp
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    have H (j : Fin m) := ih (j.val+k) (Nat.add_lt_add_right j.isLt k)
    choose c hc using H
    refine ⟨fun i => -∑ j, w j.val * c j i,?_⟩
    rw [pow_add,hx,← Fin.sum_univ_eq_sum_range,neg_mul,Finset.sum_mul]
    simp only [map_neg,map_sum,map_mul,neg_mul,Finset.sum_mul,Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => f (w j.val) * f (c j i) * x ^ i.val)]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc,← pow_add,hc,Finset.mul_sum]
    simp only [mul_assoc]

lemma reducePoly {S : Type} [CommRing S] (q : Poly (r := r) U →+* S)
    (hw : ∀ i, q (relation B hU i) = 0) (p : Poly (r := r) U) :
    ∃ c, q p = q (normal B U c) := by
  classical
  let f : coeffRing U →+* S := q.comp MvPolynomial.C
  let x : Fin r → S := fun i => q (MvPolynomial.X i)
  induction p using MvPolynomial.induction_on' with
  | add p t hp ht =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := ht
    refine ⟨a+b,?_⟩
    rw [map_add,ha,hb,← map_add]
    simp only [normal,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  | monomial u a =>
    have H (i : Fin r) : ∃ c : Fin (B.deg i) → coeffRing U,
        x i ^ u i = ∑ j, f (c j) * x i ^ j.val := by
      apply reducePower f (x i) _ (wCoeff B hU i)
      · apply Subtype.ext
        funext y
        change (B.W i y).coeff (B.deg i) = 1
        rw [← B.degree i y (hU y.property)]
        exact (B.monic i y (hU y.property)).coeff_natDegree
      · simpa only [relation,map_sum,map_mul,map_pow,f,x,RingHom.comp_apply] using hw i
    choose c hc using H
    refine ⟨fun b => a * ∏ i, c i (b i),?_⟩
    rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [normal,map_mul,map_prod,map_pow,map_sum]
    change f a * ∏ i, x i ^ u i = _
    simp_rw [hc]
    rw [Fintype.prod_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.prod_mul_distrib,← mul_assoc]
    rfl

def BasisProperty (B : Box d r) (U : Opens (Cn d)) : Prop :=
  ∀ s, Section B U s → ∃! c, evaluate B U (normal B U c) = s

lemma presentation_of_basis (hU : U ≤ B.D) (hb : BasisProperty B U) :
    presentation B U := by
  classical
  refine ⟨wCoeff B hU,evaluate B U,fun _ _ _ => rfl,?_,?_,?_,?_,hb⟩
  · intro c f hf z
    refine ⟨pull B z c,pull_eq B z c f hf,?_⟩
    change Ideal.Quotient.mk _ (liftEval B z (MvPolynomial.C c)) = _
    rw [liftEval,MvPolynomial.eval₂Hom_C]; rfl
  · intro i z
    refine ⟨variableGerm B z i,rfl,?_⟩
    change Ideal.Quotient.mk _ (liftEval B z (MvPolynomial.X i)) = _
    rw [liftEval,MvPolynomial.eval₂Hom_X']
  · let I := Ideal.span (Set.range (relation B hU))
    have hI := relations_le_kernel B hU
    refine le_antisymm ?_ hI
    intro p hp
    have hw (i : Fin r) : Ideal.Quotient.mk I (relation B hU i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
    obtain ⟨c,hc⟩ := reducePoly B (hU := hU) (S := _ ⧸ I) (Ideal.Quotient.mk I) hw p
    have h : evaluate B U (normal B U c) = evaluate B U p :=
      by
        apply sub_eq_zero.mp
        rw [← map_sub]
        exact RingHom.mem_ker.mp (hI (Ideal.Quotient.eq.mp hc.symm))
    have hzero : normal B U 0 = 0 := by simp [normal]
    have e : c = 0 := (hb _ (polySection B p)).unique h
      (by rw [hzero,map_zero]; exact (RingHom.mem_ker.mp hp).symm)
    rw [e,hzero,map_zero] at hc
    exact Ideal.Quotient.eq_zero_iff_mem.mp hc
  · intro s
    constructor
    · intro hs
      obtain ⟨c,hc,_⟩ := hb s hs
      exact ⟨_,hc⟩
    · rintro ⟨p,rfl⟩
      exact polySection B p

open SpaceCharts.Model in
def model : Data (d+r) r :=
  ⟨⟨ambient B,ambientOpen B⟩,eqn B,eqnHolo B⟩

def modelPoint (z : locus B U) : SpaceCharts.Model.Z (model B) :=
  ⟨z.val,z.property.1,z.property.2.2⟩

lemma modelIdeal (z : locus B U) :
    idealAt B z.val = SpaceCharts.Model.I (model B) (modelPoint B z) := by
  unfold idealAt SpaceCharts.Model.I
  congr 1
  ext g
  exact ⟨fun ⟨i,h⟩ => ⟨i,Subtype.ext h.symm⟩,fun ⟨i,h⟩ =>
    ⟨i,congrArg Subtype.val h.symm⟩⟩

open SpaceCharts.Model in
lemma agreesNear (z : locus B U) (a b : Rep (d+r)) (ha : z.val ∈ a.V) (hb : z.val ∈ b.V)
    (e : Ideal.Quotient.mk (idealAt B z.val) (atPoint a z.val ha) =
      Ideal.Quotient.mk _ (atPoint b z.val hb)) :
    ∀ᶠ y : locus B U in 𝓝 z, ∀ (i : y.val ∈ a.V) (j : y.val ∈ b.V),
      Ideal.Quotient.mk (idealAt B y.val) (atPoint a y.val i) =
      Ideal.Quotient.mk _ (atPoint b y.val j) := by
  rw [modelIdeal B z] at e
  have hc : Continuous (modelPoint B (U := U)) :=
    continuous_subtype_val.subtype_mk _
  filter_upwards [(hc.tendsto z).eventually
    (agree (model B) (modelPoint B z) a b ha hb e)] with y hy i j
  rw [modelIdeal B y]
  exact hy i j

/-- Properness propagates a property holding near the whole fiber to nearby fibers. -/
lemma overFiber {x : Cn d} (hx : x ∈ U) (hU : U ≤ B.D)
    (P : locus B U → Prop)
    (hp : ∀ z : locus B U, base z.val = x → ∀ᶠ y in 𝓝 z, P y) :
    ∀ᶠ t in 𝓝 x, ∀ z : locus B U, base z.val = t → P z := by
  obtain ⟨K,hc,hxK,hk⟩ := exists_compact_subset U.isOpen hx
  let S := interior {z : locus B U | P z}
  obtain ⟨V,ho,hV⟩ := isOpen_induced_iff.mp (show IsOpen S from isOpen_interior)
  have hcompact := (compactLocus B K (hk.trans hU) hc).inter_right ho.isClosed_compl
  have hn : x ∉ base '' (locus B K ∩ Vᶜ) := by
    rintro ⟨z,⟨hz,hv⟩,rfl⟩
    let y : locus B U := ⟨z,hz.1,hk hz.2.1,hz.2.2⟩
    have hy : y ∈ S := mem_interior_iff_mem_nhds.mpr (hp y rfl)
    rw [← hV] at hy
    exact hv hy
  filter_upwards [mem_interior_iff_mem_nhds.mp hxK,
    (hcompact.image baseDiff.continuous).isClosed.isOpen_compl.mem_nhds hn] with t ht h z he
  suffices z ∈ S from interior_subset this
  rw [← hV]
  by_contra hnot
  exact h ⟨z.val,⟨⟨z.property.1,he.symm ▸ ht,z.property.2.2⟩,hnot⟩,he⟩

abbrev Coeff (B : Box d r) := Powers B → Cn d → ℂ

def expansion (c : Coeff B) (z : Cn (d+r)) : ℂ :=
  ∑ a, c a (base z) * ∏ i, trans z i ^ (a i).val

open FiberManyVariables (Matches)

lemma expansionHolo (c : Coeff B) (V : Opens (Cn d)) (hc : ∀ a, DifferentiableOn ℂ (c a) V) :
    HolomorphicOn (expansion B c) (cylinder V r) := by
  apply (holomorphicIff (cylinder V r).isOpen).mpr
  apply DifferentiableOn.fun_sum
  intro a _
  apply ((hc a).comp baseDiff.differentiableOn (fun _ h => h)).mul
  generalize (Finset.univ : Finset (Fin r)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact DifferentiableOn.mul (by unfold trans; fun_prop) ih

lemma matchesNear (hU : U ≤ B.D) (s : Family B U) (hs : Section B U s)
    (x : Cn d) (hx : x ∈ U) (c : Coeff B) (h : Matches B s x c) :
    ∀ᶠ y in 𝓝 x, Matches B s y c := by
  obtain ⟨⟨V,hv,hc⟩,h⟩ := h
  let P := fun z : locus B U => ∃ g : germRing z.val,
    g.val = (expansion B c : Germ (𝓝 z.val) ℂ) ∧ Ideal.Quotient.mk _ g = s z
  suffices H : ∀ᶠ t in 𝓝 x, ∀ z : locus B U, base z.val = t → P z by
    filter_upwards [H,V.isOpen.mem_nhds hv] with y hy ha
    exact ⟨⟨V,ha,hc⟩,hy⟩
  apply overFiber B hx hU P
  intro z hz
  obtain ⟨W,f,hf,hw,k⟩ := hs z
  obtain ⟨g,hg,eg⟩ := h z hz
  let a : SpaceCharts.Model.Rep (d+r) :=
    ⟨cylinder V r,expansion B c,expansionHolo B c V hc⟩
  let b : SpaceCharts.Model.Rep (d+r) := ⟨W,f,hf⟩
  have ha : z.val ∈ a.V := show base z.val ∈ V from hz.symm ▸ hv
  have ea : SpaceCharts.Model.atPoint a z.val ha = g := Subtype.ext hg.symm
  have he := agreesNear B z a b ha hw (by rw [ea,eg]; exact k z hw)
  have t := (continuous_subtype_val (p := fun z => z ∈ locus B U)).tendsto z
  filter_upwards [he,t (a.V.isOpen.mem_nhds ha),t (W.isOpen.mem_nhds hw)] with y hy i j
  exact ⟨SpaceCharts.Model.atPoint a y.val i,rfl,(hy i j).trans (k y j).symm⟩

lemma normal_germ (c : Powers B → coeffRing U) (z : locus B U) :
    (liftEval B z (normal B U c)).val =
      (expansion B (fun a => rep U (c a)) : Germ (𝓝 z.val) ℂ) := by
  let coeF : (Cn (d+r) → ℂ) →+* Germ (𝓝 z.val) ℂ := Germ.coeRingHom _
  let T := fun i (y : Cn (d+r)) => trans y i
  have e : expansion B (fun a => rep U (c a)) =
      ∑ a, (rep U (c a) ∘ base) * ∏ i, (T i) ^ (a i).val := by
    funext y
    simp only [expansion,Finset.sum_apply,Pi.mul_apply,Finset.prod_apply,Pi.pow_apply,
      Function.comp_apply,T]
  rw [e]
  change (germRing z.val).subtype _ = coeF _
  simp only [normal,liftEval,map_sum,map_mul,map_prod,map_pow,MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X']
  rfl

lemma normal_matches (c : Powers B → coeffRing U) (x : Cn d) (hx : x ∈ U) :
    Matches B (evaluate B U (normal B U c)) x (fun a => rep U (c a)) :=
  ⟨⟨U,hx,fun a => repDiff U (c a)⟩,fun z _ => ⟨_,normal_germ B c z,rfl⟩⟩

def FiberBasis (B : Box d r) : Prop :=
  ∀ (U : Opens (Cn d)), U ≤ B.D → ∀ s : Family B U, Section B U s →
    ∀ x ∈ U, (∃ c, Matches B s x c) ∧
      ∀ c c', Matches B s x c → Matches B s x c' → ∀ a, c a x = c' a x

/-- Coefficient values chosen independently at each point agree locally with
one holomorphic tuple by persistence of a match and pointwise uniqueness. -/
lemma basis_of_fiber (hU : U ≤ B.D) (H : FiberBasis B) : BasisProperty B U := by
  classical
  intro s hs
  have h := H U hU s hs
  choose c hc using fun x : U => (h x x.property).1
  let f : Coeff B := fun a x => if hx : x ∈ U then c ⟨x,hx⟩ a x else 0
  have he (x : U) : ∀ᶠ y in 𝓝 x.val, ∀ a, f a y = c x a y := by
    filter_upwards [U.isOpen.mem_nhds x.property,
      matchesNear B hU s hs x x.property _ (hc x)] with y hy hm a
    unfold f
    rw [dite_eq_left (show y ∈ U from hy)]
    exact (h y hy).2 _ _ (hc ⟨y,hy⟩) hm a
  have hd (a) : DifferentiableOn ℂ (f a) U := by
    intro x hx
    let y : U := ⟨x,hx⟩
    obtain ⟨V,hv,hd⟩ := (hc y).1
    exact (((hd a).differentiableAt (V.isOpen.mem_nhds hv)).congr_of_eventuallyEq
      ((he y).mono fun _ ha => ha a)).differentiableWithinAt
  let C : Powers B → coeffRing U := fun a => ⟨fun y => f a y, f a,hd a,fun _ => rfl⟩
  refine ⟨C,?_,?_⟩
  · funext z
    let x : U := ⟨base z.val,z.property.2.1⟩
    obtain ⟨g,hg,eg⟩ := (hc x).2 z rfl
    change Ideal.Quotient.mk _ (liftEval B z (normal B U C)) = _
    rw [← eg]
    apply congrArg
    apply Subtype.ext
    rw [normal_germ,hg]
    apply Germ.coe_eq.mpr
    have t : Tendsto (@base d r) (𝓝 z.val) (𝓝 x.val) := baseDiff.continuous.tendsto _
    filter_upwards [t.eventually (he x),t (U.isOpen.mem_nhds x.property)] with y hy hu
    unfold expansion
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrArg (· * _) ((repEq U (C a) ⟨base y,hu⟩).symm.trans (hy a))
  · intro b hb
    funext a
    apply Subtype.ext
    funext x
    have hm := normal_matches B b x x.property
    rw [hb] at hm
    exact (repEq U (b a) x).trans (((h x x.property).2 _ _ hm (hc x) a).trans
      ((he x).self_of_nhds a).symm)

theorem presentation_of_fiber (H : FiberBasis B) (hU : U ≤ B.D) : presentation B U :=
  presentation_of_basis B hU (basis_of_fiber B hU H)

lemma zeroDegreeBasis (i : Fin r) (hi : B.deg i = 0) : FiberBasis B := by
  have empty (a : Powers B) : False := by
    have h := (a i).isLt
    exact Nat.not_lt_zero _ (lt_of_lt_of_eq h hi)
  intro U hU s _ x hx
  refine ⟨⟨fun _ _ => 0,⟨U,hx,fun a => (empty a).elim⟩,?_⟩,
    fun _ _ _ _ a => (empty a).elim⟩
  intro z hz
  have hm := B.monic i x (hU hx)
  have he := hm.natDegree_eq_zero.mp ((B.degree i x (hU hx)).trans hi)
  have h := z.property.2.2 i
  rw [eqn,hz,he,eval_one] at h
  exact one_ne_zero h |>.elim

lemma noTransverse (B : Box d 0) : FiberBasis B := by
  classical
  have eb (y : Cn (d+0)) : base (d := d) (r := 0) y = y := by
    funext i
    exact congrArg y (Fin.ext rfl)
  let : Unique (Powers B) := Pi.uniqueOfIsEmpty _
  have ee (c : Coeff B) : expansion B c = c default := by
    funext y
    simp [expansion,eb]
  intro U hU s _ x hx
  have hex : x ∈ locus B U := by
    refine ⟨⟨?_,fun i => Fin.elim0 i⟩,?_,fun i => Fin.elim0 i⟩
    · rw [eb]; exact hU hx
    · rw [eb]; exact hx
  let z : locus B U := ⟨x,hex⟩
  have hz : base z.val = x := eb _
  have iz : idealAt B z.val = ⊥ := by
    simp [idealAt]
  constructor
  · obtain ⟨g,hg⟩ := Ideal.Quotient.mk_surjective (s z)
    obtain ⟨f,⟨V,o,hv,hf⟩,h⟩ := g.property
    refine ⟨fun _ => f,⟨⟨V,o⟩,hv,fun _ => powerDifferentiable hf⟩,?_⟩
    intro y hy
    have e : y = z := Subtype.ext ((eb y.val).symm.trans hy)
    subst y
    refine ⟨g,?_,hg⟩
    change g.val = (expansion B (fun _ => f) : Germ (𝓝 z.val) ℂ)
    rw [ee]
    exact h.symm
  · intro c b hc hb a
    obtain ⟨g,eg,hg⟩ := hc.2 z hz
    obtain ⟨l,el,hl⟩ := hb.2 z hz
    have eq := Ideal.Quotient.eq.mp (hg.trans hl.symm)
    rw [iz,Ideal.mem_bot,sub_eq_zero] at eq
    change g.val = (expansion B c : Germ (𝓝 z.val) ℂ) at eg
    change l.val = (expansion B b : Germ (𝓝 z.val) ℂ) at el
    rw [ee,eq] at eg
    rw [ee] at el
    rw [Subsingleton.elim a default]
    exact (Germ.coe_eq.mp (eg.symm.trans el)).self_of_nhds

lemma positiveAssembly
    (H : ∀ {d r : ℕ} (B : Box d r), 0 < r → (∀ i, 0 < B.deg i) → FiberBasis B) :
    Expected.finitePresentation := by
  intro d r B U hU
  apply presentation_of_fiber B _ hU
  cases r with
  | zero => exact noTransverse B
  | succ r =>
    by_cases h : ∀ i, 0 < B.deg i
    · exact H B (Nat.succ_pos _) h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact zeroDegreeBasis B i (Nat.eq_zero_of_le_zero hi)

/-- Only the positive-degree fiber calculation is needed from the child proof.
The cases of no transverse variables and an empty locus are handled above. -/
theorem finitePresentation_conditional (h : FiberManyVariables.positiveFiber) :
    Expected.finitePresentation :=
  positiveAssembly h

/-! Relate the description by quotient germs to the direct image of the
analytic chart. The base opens below are ambient opens contained in D. -/
open CategoryTheory SpaceCharts

def projection : Model.Z (model B) ⟶ TopCat.of (Cn d) :=
  TopCat.ofHom ⟨fun z => base z.val, baseDiff.continuous.comp continuous_subtype_val⟩

def pushed : Rings (TopCat.of (Cn d)) :=
  directImage (projection B) (Model.sheaf (model B))

abbrev above (U : Opens (Cn d)) := (Opens.map (projection B)).obj U

abbrev locusPoint (x : above B U) : locus B U :=
  ⟨x.val.val,x.val.property.1,x.property,x.val.property.2⟩

/-- Record each section by its quotient germs on the inverse image. -/
def germFamily (U : Opens (Cn d)) : Scalars (pushed B) U →+* Family B U :=
  RingHom.pi fun z : locus B U => (Ideal.quotEquivOfEq (modelIdeal B z)).symm.toRingHom.comp
    (Model.ev (model B) (modelPoint B z) (above B U) z.property.2.1)

lemma germFamily_injective : Function.Injective (germFamily B U) := by
  intro s t h
  change Model.sections (model B) (above B U) at s t
  apply Subtype.ext
  funext x
  let z := locusPoint B x
  exact (Ideal.quotEquivOfEq (modelIdeal B z)).symm.injective (congrFun h z)

lemma germFamily_section (s : Scalars (pushed B) U) : Section B U (germFamily B U s) := by
  change Model.sections (model B) (above B U) at s
  intro z
  obtain ⟨a,ha⟩ := s.property ⟨modelPoint B z,z.property.2.1⟩
  obtain ⟨W,hw,ow,m⟩ := mem_nhds_iff.mp ha
  obtain ⟨T,ot,e⟩ := isOpen_induced_iff.mp ow
  rw [← e] at hw m
  have h := (ha.self_of_nhds z.property.2.1).choose
  refine ⟨a.V ⊓ ⟨T,ot⟩,a.f,(holomorphicIff (a.V.isOpen.inter ot)).mpr
    ((powerDifferentiable a.H).mono Set.inter_subset_left),⟨h,m⟩,?_⟩
  intro y hy
  obtain ⟨_,eq⟩ := hw (show modelPoint B y ∈ Subtype.val ⁻¹' T from hy.2) y.property.2.1
  exact congrArg (Ideal.quotEquivOfEq (modelIdeal B y)).symm eq

def ofFamily (s : Family B U) (hs : Section B U s) : Scalars (pushed B) U := by
  change Model.sections (model B) (above B U)
  refine ⟨fun x => Ideal.quotEquivOfEq (modelIdeal B (locusPoint B x)) (s (locusPoint B x)),?_⟩
  intro x
  obtain ⟨W,f,hf,hx,h⟩ := hs (locusPoint B x)
  refine ⟨⟨W,f,hf⟩,?_⟩
  have t := (continuous_subtype_val : Continuous (fun y : Model.Z (model B) => y.val)).tendsto x.val
  filter_upwards [t (W.isOpen.mem_nhds hx)] with y hy m
  exact ⟨hy,congrArg (Ideal.quotEquivOfEq (modelIdeal B (locusPoint B ⟨y,m⟩)))
    (h (locusPoint B ⟨y,m⟩) hy)⟩

lemma germFamily_ofFamily (s : Family B U) (hs : Section B U s) :
    germFamily B U (ofFamily B s hs) = s := by
  funext z
  exact (Ideal.quotEquivOfEq (modelIdeal B z)).symm_apply_apply (s z)

def pushedEval (U : Opens (Cn d)) : Poly (r := r) U →+* Scalars (pushed B) U where
  toFun p := ofFamily B _ (polySection B p)
  map_zero' := by
    apply germFamily_injective B
    rw [germFamily_ofFamily,map_zero,map_zero]
  map_one' := by
    apply germFamily_injective B
    rw [germFamily_ofFamily,map_one,map_one]
  map_add' p q := by
    apply germFamily_injective B
    rw [germFamily_ofFamily,map_add,map_add,germFamily_ofFamily,germFamily_ofFamily]
  map_mul' p q := by
    apply germFamily_injective B
    rw [germFamily_ofFamily,map_mul,map_mul,germFamily_ofFamily,germFamily_ofFamily]

lemma germFamily_pushedEval (p : Poly (r := r) U) :
    germFamily B U (pushedEval B U p) = evaluate B U p :=
  germFamily_ofFamily B _ (polySection B p)

lemma pushedEval_restrict (i : V ≤ U) (p : Poly (r := r) U) :
    (pushed B).obj.map (homOfLE i).op (pushedEval B U p) =
      pushedEval B V (MvPolynomial.map (restrictCoeff i) p) := by
  apply germFamily_injective B
  rw [germFamily_pushedEval]
  funext z
  rw [evaluate_restrict,← germFamily_pushedEval]
  rfl

/-- The prescriptions on constants and variables in the presentation
determine the evaluation homomorphism uniquely. -/
lemma canonicalPresentation (hU : U ≤ B.D) (hp : presentation B U) :
    RingHom.ker (evaluate B U) = Ideal.span (Set.range (relation B hU)) ∧
      BasisProperty B U := by
  obtain ⟨w,E,hw,hc,hx,hker,_,hb⟩ := hp
  have ew : w = wCoeff B hU := by
    funext i j
    exact Subtype.ext (funext (hw i j))
  have ee : E = evaluate B U := by
    apply MvPolynomial.ringHom_ext
    · intro c
      funext z
      obtain ⟨g,hg,he⟩ := hc c (rep U c) (repEq U c) z
      rw [he]
      change Ideal.Quotient.mk _ g = Ideal.Quotient.mk _ (liftEval B z (MvPolynomial.C c))
      rw [liftEval,MvPolynomial.eval₂Hom_C]
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext hg)
    · intro i
      funext z
      obtain ⟨g,hg,he⟩ := hx i z
      rw [he]
      change Ideal.Quotient.mk _ g = Ideal.Quotient.mk _ (liftEval B z (MvPolynomial.X i))
      rw [liftEval,MvPolynomial.eval₂Hom_X']
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext hg)
  subst E w
  exact ⟨hker,hb⟩

/-- On every base open the quotient maps isomorphically to the direct image
by the same restriction-compatible evaluation, with unique monomial coordinates. -/
theorem pushedPresentation (hU : U ≤ B.D) (hp : presentation B U) :
    (∃ e : (Poly (r := r) U ⧸ Ideal.span (Set.range (relation B hU))) ≃+* Scalars (pushed B) U,
      ∀ p, e (Ideal.Quotient.mk _ p) = pushedEval B U p) ∧
    ∀ s : Scalars (pushed B) U, ∃! c, pushedEval B U (normal B U c) = s := by
  obtain ⟨hk,hb⟩ := canonicalPresentation B hU hp
  have basis (s : Scalars (pushed B) U) : ∃! c, pushedEval B U (normal B U c) = s := by
    simp_rw [← (germFamily_injective B (U := U)).eq_iff, germFamily_pushedEval]
    exact hb _ (germFamily_section B s)
  have surj : Function.Surjective (pushedEval B U) := by
    intro s
    obtain ⟨c,hc,_⟩ := basis s
    exact ⟨_,hc⟩
  have ker : RingHom.ker (pushedEval B U) = Ideal.span (Set.range (relation B hU)) := by
    rw [← hk]
    apply Ideal.ext
    intro p
    rw [RingHom.mem_ker,RingHom.mem_ker,← (germFamily_injective B (U := U)).eq_iff,
      germFamily_pushedEval,map_zero]
  exact ⟨⟨(Ideal.quotEquivOfEq ker.symm).trans (RingHom.quotientKerEquivOfSurjective surj),
    fun _ => rfl⟩,basis⟩

end FourVolumes.AN05.FiniteSheaf

theorem _root_.«FourVolumes».«AN05».«FiniteSheaf».«finiteGeometry» : _root_.«FourVolumes».«AN05».«Expected».«finiteGeometry» :=
  @_root_.«FourVolumes».«AN05».«FiniteSheaf».«finiteGeometry_conditional»
theorem _root_.«FourVolumes».«AN05».«FiniteSheaf».«finitePresentation» : _root_.«FourVolumes».«AN05».«Expected».«finitePresentation» :=
  @_root_.«FourVolumes».«AN05».«FiniteSheaf».«finitePresentation_conditional» (@_root_.«FourVolumes».«AN05».«FiberManyVariables».«Proof».«positiveFiber»)
