import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ColumnLifts
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D05_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D05_08
import MathGenome.Internal.AlgebraCore.P103.Ch05.NoetherianFiniteness

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 Filter Topology
universe u
namespace JointExpansions.AN19.Columns
open AnalyticSpec OperatorSpec JetSpec SymbolSpec Symbols Relations TaylorSpec Taylor
open scoped Classical
attribute [local instance] holomorphicCommRing
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
 {U V W : Opens X} {n r m p : ℕ} {x : X}

theorem bounds : boundsType.{u} := by
  intro X A O U r m d a x h
  have H (z : Fin m × Fin r) : ∃ (W : Opens X), x ∈ W ∧ ∃ l : W ≤ U,
      ∃ k : ℕ, ∀ y : W, (a z.1 z.2).val ⟨y.val,l y.property⟩ ∈ below k := by
    obtain ⟨W,w,i,_,k,hk⟩ := (a z.1 z.2).property ⟨x,h⟩
    exact ⟨W,w,i.le,k,hk⟩
  choose W w l k hk using H
  let V := U ⊓ ⨅ z, W z
  have L (z) : V ≤ W z := inf_le_right.trans (iInf_le _ z)
  refine ⟨V,inf_le_left,⟨h,by rw [Opens.coe_iInf,Set.mem_iInter]; exact w⟩,
    fun j => ↑(Finset.univ.sup (fun i => k (j,i) + (d i).toNat)),?_⟩
  intro j i y
  have hle := Finset.le_sup (f := fun i => k (j,i) + (d i).toNat) (Finset.mem_univ i)
  exact below_mono (show k (j,i) ≤ _ from by dsimp; omega) (hk (j,i) ⟨y.val,L _ y.property⟩)

open MvPolynomial
def pureDeg (k : ℤ) (a : polynomialOn O n U) := ∀ α ∈ a.support, wt α = k

def topPoly (a : Coefficients O n p U) : polynomialOn O n U :=
  ∑ β : Indices n p, monomial (Finsupp.equivFunOnFinite.symm β.val)
    (if ∑ j, β.val j = p then a β else 0)

lemma topEval (a : Coefficients O n p U) (y : U) (ζ : Cn n) :
    eval ζ (specializePolynomial O y (topPoly O a)) = topValue O a y ζ := by
  rw [topPoly,map_sum,map_sum,topValue]
  apply Finset.sum_congr rfl
  intro β _
  rw [specializePolynomial,map_monomial,eval_monomial,Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  split <;> simp_all [multiPow]

lemma topCoeff (a : Coefficients O n p U) (α : Fin n →₀ ℕ) :
    (topPoly O a).coeff α =
    if h : wt α = p then a ⟨α,by
      have E : ∑ i, α i = p := by unfold wt at h; exact_mod_cast h
      simp only [GermSpec.below,Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_range]
      exact ⟨fun i => Nat.lt_succ_of_le (E ▸ Finset.single_le_sum
        (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)), by omega⟩⟩ else 0 := by
  rw [topPoly,coeff_sum]
  split
  · rename_i h
    have E : ∑ i, α i = p := by unfold wt at h; exact_mod_cast h
    let β : Indices n p := ⟨α,by
      simp only [GermSpec.below,Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_range]
      exact ⟨fun i => Nat.lt_succ_of_le (E ▸ Finset.single_le_sum
        (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)), by omega⟩⟩
    rw [Finset.sum_eq_single β]
    · have eq : Finsupp.equivFunOnFinite.symm β.val = α := Finsupp.equivFunOnFinite.symm_apply_apply α
      rw [coeff_monomial,eq,ite_eq_left rfl,ite_eq_left (show ∑ j, β.val j = p from E)]
    · intro γ _ ne
      rw [coeff_monomial,ite_eq_right]
      exact fun e => ne (Subtype.ext (congrArg DFunLike.coe e |>.trans (by rfl)))
    · simp
  · rename_i h
    apply Finset.sum_eq_zero
    intro β _
    rw [coeff_monomial]
    split
    · rename_i he
      subst α
      apply ite_eq_right
      intro E
      apply h
      simp [wt,← Nat.cast_sum,E]
    · rfl

variable (e : coordinateChart A n)
def Has (k : ℤ) (P : operators O U) (a : polynomialOn O n U) : Prop :=
  P ∈ OperatorSpec.filtration O U k ∧ pureDeg O k a ∧
    ∀ p : ℕ, k = p → ∀ (y : U) ζ, eval ζ (specializePolynomial O y a) = symbol O e p P y ζ

lemma pureNeg {k : ℤ} {a : polynomialOn O n U} (h : pureDeg O k a) (hk : k < 0) : a = 0 := by
  apply MvPolynomial.ext
  intro α
  apply notMem_support_iff.mp
  intro m
  exact hk.not_ge ((h α m) ▸ (show 0 ≤ wt α by unfold wt; positivity))

lemma existsHas (l : U ≤ chartDomain e) {k : ℤ} {P : operators O U} (h : P ∈ OperatorSpec.filtration O U k) :
    ∃ a, Has O e k P a := by
  by_cases hk : k < 0
  · exact ⟨0,h,by simp [pureDeg],fun p hp => by omega⟩
  obtain ⟨p,rfl⟩ : ∃ p : ℕ, k = p := ⟨k.toNat,by omega⟩
  obtain ⟨a,ha⟩ := (symRange O e l p ▸
    (show symbol O e p P ∈ Set.range (fun Q : OperatorSpec.filtration O U p => symbol O e p Q.val)
      from ⟨⟨P,h⟩,rfl⟩) : symbol O e p P ∈ Set.range (fun a : Coefficients O n p U => topValue O a))
  refine ⟨topPoly O a,h,?_,?_⟩
  · intro α m
    by_contra ne
    exact mem_support_iff.mp m (by rw [topCoeff,dite_eq_right ne])
  · intro q eq y ζ
    obtain rfl : p = q := by omega
    change topValue O a = symbol O e p P at ha
    rw [topEval,ha]

lemma liftHas (l : U ≤ chartDomain e) {k : ℤ} {a : polynomialOn O n U} (h : pureDeg O k a) :
    ∃ P, Has O e k P a := by
  by_cases hk : k < 0
  · exact ⟨0,(OperatorSpec.filtration O U k).zero_mem,h,fun p hp => by omega⟩
  obtain ⟨p,rfl⟩ : ∃ p : ℕ, k = p := ⟨k.toNat,by omega⟩
  let b : Coefficients O n p U := fun β => a.coeff (Finsupp.equivFunOnFinite.symm β.val)
  have E : topPoly O b = a := by
    apply MvPolynomial.ext
    intro α
    rw [topCoeff]
    split
    · exact congrArg (fun γ => a.coeff γ) (Finsupp.equivFunOnFinite.symm_apply_apply α)
    · rename_i ne; exact (notMem_support_iff.mp (fun m => ne (h α m))).symm
  have H : topValue O b ∈ Set.range (fun Q : OperatorSpec.filtration O U p => symbol O e p Q.val) := by
    rw [symRange O e l]; exact ⟨b,rfl⟩
  obtain ⟨P,hP⟩ := H
  refine ⟨P.val,P.property,h,?_⟩
  intro q eq y ζ
  obtain rfl : p = q := by omega
  change symbol O e p P.val = topValue O b at hP
  rw [← E,topEval,hP]

section
variable {O e} {P Q : operators O U} {a b : polynomialOn O n U} {k t : ℤ}

lemma Has.eq (h : Has O e k P a) (g : Has O e k Q b) (l : U ≤ chartDomain e) :
    P - Q ∈ OperatorSpec.filtration O U (k-1) ↔ a = b := by
  by_cases hk : k < 0
  · rw [pureNeg O h.2.1 hk,pureNeg O g.2.1 hk]
    have H := h.1
    have G := g.1
    rw [filtration_negative O k hk] at H G
    rw [show P = 0 from H,show Q = 0 from G,sub_zero]
    exact iff_of_true (AddSubgroup.zero_mem _) rfl
  obtain ⟨p,rfl⟩ : ∃ p : ℕ, k = p := ⟨k.toNat,by omega⟩
  let R : OperatorSpec.filtration O U p := ⟨P-Q,(OperatorSpec.filtration O U p).sub_mem h.1 g.1⟩
  have E := symAdd O e l R ⟨Q,g.1⟩
  change symbol O e p (P-Q+Q) = symbol O e p (P-Q) + symbol O e p Q at E
  rw [sub_add_cancel] at E
  rw [← symKernel O e l R]
  change symbol O e p (P-Q) = 0 ↔ _
  rw [eq_sub_of_add_eq E.symm,sub_eq_zero]
  constructor
  · intro he
    apply spInj O
    intro y
    apply MvPolynomial.funext
    intro ζ
    rw [h.2.2 p rfl,g.2.2 p rfl,he]
  · intro he
    funext y ζ
    rw [← h.2.2 p rfl,← g.2.2 p rfl,he]

lemma zeroHas (l : U ≤ chartDomain e) (k : ℤ) : Has O e k (0 : operators O U) 0 := by
  refine ⟨AddSubgroup.zero_mem _,by simp [pureDeg],?_⟩
  rintro p rfl y ζ
  have Z : symbol O e p (0 : operators O U) = 0 :=
    (symKernel O e l 0).mpr (AddSubgroup.zero_mem _)
  rw [map_zero,map_zero,Z]; rfl

lemma Has.drop (h : Has O e k P a) (l : U ≤ chartDomain e) :
    P ∈ OperatorSpec.filtration O U (k-1) ↔ a = 0 := by
  simpa only [sub_zero] using h.eq (zeroHas l k) l

lemma Has.res (h : Has O e k P a) (l : U ≤ chartDomain e) (w : V ≤ U) :
    Has O e k (restrictOp O (homOfLE w) P) (pr O w a) := by
  refine ⟨fun y => h.1 ((homOfLE w) y),fun α m => h.2.1 α (support_map_subset _ a m),?_⟩
  rintro p rfl y ζ
  rw [spRes,h.2.2 p rfl]
  exact congrFun (symRes O e l V (homOfLE w) ⟨P,h.1⟩ y).symm ζ

lemma Has.add (h : Has O e k P a) (g : Has O e k Q b) (l : U ≤ chartDomain e) :
    Has O e k (P+Q) (a+b) := by
  refine ⟨(OperatorSpec.filtration O U k).add_mem h.1 g.1,fun α m => ?_,?_⟩
  · exact (Finset.mem_union.mp (support_add m)).elim (h.2.1 α) (g.2.1 α)
  rintro p rfl y ζ
  rw [map_add,map_add,h.2.2 p rfl,g.2.2 p rfl]
  exact congrFun (congrFun (symAdd O e l ⟨P,h.1⟩ ⟨Q,g.1⟩).symm y) ζ

lemma Has.mul (h : Has O e k P a) (g : Has O e t Q b) (l : U ≤ chartDomain e) :
    Has O e (k+t) (P*Q) (a*b) := by
  by_cases hk : k < 0
  · have H := h.1
    rw [filtration_negative O k hk] at H
    rw [show P = 0 from H,pureNeg O h.2.1 hk,zero_mul,zero_mul]
    exact zeroHas l _
  by_cases ht : t < 0
  · have H := g.1
    rw [filtration_negative O t ht] at H
    rw [show Q = 0 from H,pureNeg O g.2.1 ht,mul_zero,mul_zero]
    exact zeroHas l _
  obtain ⟨p,rfl⟩ : ∃ p : ℕ, k = p := ⟨k.toNat,by omega⟩
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, t = q := ⟨t.toNat,by omega⟩
  refine ⟨filtration_mul O h.1 g.1,fun α m => ?_,?_⟩
  · obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_mul a b m)
    rw [← h.2.1 i hi,← g.2.1 j hj]
    simp [wt,Finset.sum_add_distrib]
  intro d hd y ζ
  obtain rfl : d = p+q := by omega
  rw [map_mul,map_mul,h.2.2 p rfl,g.2.2 q rfl]
  exact congrFun (congrFun (symMul O e l ⟨P,h.1⟩ ⟨Q,g.1⟩).symm y) ζ

lemma hasSum (l : U ≤ chartDomain e) {P : Vec O U r} {a : Fin r → polynomialOn O n U}
    (h : ∀ i, Has O e k (P i) (a i)) (s : Finset (Fin r)) :
    Has O e k (∑ i ∈ s, P i) (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zeroHas (O := O) l k)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih l

end

def VHas (d : Fin r → ℤ) (k : ℤ) (P : Vec O U r) (a : Fin r → polynomialOn O n U) :=
  ∀ i, Has O e (k-d i) (P i) (a i)

section
variable {O e} {d : Fin r → ℤ} {q : Fin m → ℤ} {k : ℤ}
  {c : Fin m → Vec O U r} {a : Fin m → Fin r → polynomialOn O n U}
  {P : Vec O U r} {b : Fin r → polynomialOn O n U}

lemma vExists (l : U ≤ chartDomain e) (h : ord O d k P) : ∃ b, VHas O e d k P b :=
  Classical.axiomOfChoice (fun i => existsHas O e l (h i))

lemma VHas.res (h : VHas O e d k P b) (l : U ≤ chartDomain e) (w : V ≤ U) :
    VHas O e d k (res O w P) (fun i => pr O w (b i)) :=
  fun i => (h i).res l w

lemma VHas.germ (h : VHas O e d k P b) (hx : x ∈ chartDomain e) (m : x ∈ U) (i) :
    Hom (k-d i) (pg O e hx m (b i)) :=
  fun α H => (h i).2.1 α (support_map_subset _ _ H)

lemma vComb (l : U ≤ chartDomain e) (h : ∀ j, VHas O e d (q j) (c j) (a j))
    {f : Vec O U m} {g : Fin m → polynomialOn O n U} (hf : VHas O e q k f g) :
    VHas O e d k (comb O c f) (fun i => ∑ j, a j i * g j) := by
  intro i
  apply hasSum l (P := fun j => f j * c j i) (a := fun j => a j i * g j)
  intro j
  rw [mul_comm (a j i),show k-d i = k-q j+(q j-d i) by omega]
  exact (hf j).mul (h j i) l

lemma vDrop (l : U ≤ chartDomain e) (h : VHas O e d k P b) :
    ord O d (k-1) P ↔ ∀ i, b i = 0 := by
  unfold ord
  exact forall_congr' fun i => by rw [show k-1-d i = k-d i-1 by omega,(h i).drop l]

lemma vApprox (l : U ≤ chartDomain e) (h : ∀ j, VHas O e d (q j) (c j) (a j))
    (hb : VHas O e d k P b) (mx : x ∈ U)
    (f : Fin m → Poly n n)
    (hf : ∀ i, ∑ j, pg O e (l mx) mx (a j i) * f j = pg O e (l mx) mx (b i)) :
    ∃ (W : Opens X) (w : W ≤ U), x ∈ W ∧ ∃ u : Vec O W m,
      ord O q k u ∧ ord O d (k-1) (res O w P - comb O (res O w ∘ c) u) := by
  let F := fun j => part (k-q j) (f j)
  have E (i) : ∑ j, pg O e (l mx) mx (a j i) * F j = pg O e (l mx) mx (b i) := by
    apply MvPolynomial.ext
    intro α
    rw [coeff_sum]
    simp only [F,mulPart _ _ _ _ _ ((h _).germ (l mx) mx i)]
    by_cases he : wt α = k-d i
    · simp only [he,ite_true,← coeff_sum,hf]
    · simp only [ite_eq_right he,Finset.sum_const_zero]
      exact (notMem_support_iff.mp (fun H => he (hb.germ (l mx) mx i α H))).symm
  obtain ⟨V,w,mv,g,hg⟩ := liftPoly O e (l mx) mx F
  have G (j) : pureDeg O (k-q j) (g j) :=
    fun α H => partHom _ _ α ((hg j).2 H)
  choose u hu using fun j => liftHas O e (w.trans l) (G j)
  have H := vComb (w.trans l) (fun j => (h j).res l w) (k := k) (f := u) (g := g) hu
  let z := fun i => ∑ j, pr O w (a j i) * g j
  have Z (i) := spZero O e (l mx) mv (pr O w (b i) - z i) (by
    simp only [z,map_sub,map_sum,map_mul,pgRes,show ∀ j, pg O e (l mx) mv (g j) = F j from
      fun j => (hg j).1,E,sub_self])
  obtain ⟨W,t,mw,D⟩ := shrink mv (eventually_all.mpr Z)
  refine ⟨W,t.trans w,mw,res O t u,fun j y => (hu j).1 ((homOfLE t) y),?_⟩
  have R : comb O (res O (t.trans w) ∘ c) (res O t u) =
      res O t (comb O (res O w ∘ c) u) := by
    funext i
    simp only [comb,res,Function.comp_apply,map_sum,map_mul]
    rfl
  rw [R]
  intro i
  rw [show k-1-d i = k-d i-1 by omega]
  apply (((hb.res l w i).res (w.trans l) t).eq ((H i).res (w.trans l) t) (t.trans (w.trans l))).mpr
  apply spInj O
  intro y
  rw [spRes,spRes O t]
  have B := D y.val y.property i (t y.property)
  rw [map_sub,sub_eq_zero] at B
  exact B

end

section
variable {O e} {d : Fin r → ℤ} {q : Fin m → ℤ} {k : ℤ}

lemma ordRes {P : Vec O U r} (h : ord O d k P) (w : V ≤ U) :
    ord O d k (res O w P) := fun i y => h i ((homOfLE w) y)

lemma ordMono {P : Vec O U r} (h : ord O d k P) {t : ℤ} (le : k ≤ t) :
    ord O d t P := fun i y => below_mono (by omega) (h i y)

lemma resComb (w : V ≤ U) (c : Fin m → Vec O U r) (f : Vec O U m) :
    res O w (comb O c f) = comb O (res O w ∘ c) (res O w f) := by
  funext i
  simp only [comb,res,map_sum,map_mul,Function.comp_apply]

lemma combSub (c : Fin m → Vec O U r) (f g : Vec O U m) :
    comb O c (f-g) = comb O c f - comb O c g := by
  funext i
  simp only [comb,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

lemma combAdd (c : Fin m → Vec O U r) (f g : Vec O U m) :
    comb O c (f+g) = comb O c f + comb O c g := by
  funext i
  simp only [comb,Pi.add_apply,add_mul,Finset.sum_add_distrib]

lemma combComp (c : Fin m → Vec O U r) (f : Fin p → Vec O U m) (g : Vec O U p) :
    comb O c (comb O f g) = comb O (comb O c ∘ f) g := by
  funext i
  simp only [comb,Function.comp_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

lemma perturb (l : U ≤ chartDomain e) {P Q : Vec O U r}
    {a : Fin r → polynomialOn O n U} (h : VHas O e d k P a) (g : ord O d (k-1) Q) :
    VHas O e d k (P-Q) a := by
  have B : ord O d k (P-Q) := fun i =>
    (OperatorSpec.filtration O U _).sub_mem (h i).1 (ordMono g (show k-1 ≤ k by omega) i)
  obtain ⟨b,hb⟩ := vExists l B
  have E : a = b := by
    funext i
    apply ((h i).eq (hb i) l).mp
    rw [Pi.sub_apply,sub_sub_cancel,show k-d i-1=k-1-d i by omega]
    exact g i
  exact E.symm ▸ hb

lemma ofSp {b : polynomialOn O n U}
    (h : ∀ y : U, ∀ α ∈ (specializePolynomial O y b).support, wt α = k) : pureDeg O k b := by
  intro α ha
  by_contra ne
  apply mem_support_iff.mp ha
  apply O.inj
  rw [map_zero]
  funext y
  have H := notMem_support_iff.mp (show α ∉ (specializePolynomial O y b).support from
    fun m => ne (h y α m))
  rw [specializePolynomial,coeff_map] at H
  exact H

lemma correct (l : U ≤ chartDomain e) (_hx : x ∈ U)
    {c : Fin m → Vec O U r} (s : strictAt O x d c q c)
    {a : Fin m → Fin r → polynomialOn O n U}
    (h : ∀ j, VHas O e d (q j) (c j) (a j))
    (w : V ≤ U) (hv : x ∈ V) (t : Fin p → ℤ) (v : Fin p → Fin m → polynomialOn O n V)
    (H : ∀ j i, pureDeg O (t j-q i) (v j i))
    (Z : ∀ j i, ∑ z, pr O w (a z i) * v j z = 0) :
    ∃ (W : Opens X) (u : W ≤ V), x ∈ W ∧ ∃ f : Fin p → Vec O W m,
      ∀ j, VHas O e q (t j) (f j) (fun i => pr O u (v j i)) ∧
        comb O (res O (u.trans w) ∘ c) (f j) = 0 := by
  choose b hb using fun j i => liftHas O e (w.trans l) (H j i)
  have B (j) : VHas O e q (t j) (b j) (v j) := hb j
  have D (j) := (vDrop (w.trans l) (vComb (w.trans l) (fun i => (h i).res l w) (B j))).mpr (Z j)
  choose T u mT g hg E using fun j => s V w hv (t j-1) (b j) (D j)
  let W := V ⊓ ⨅ j, T j
  have R (j) : W ≤ T j := inf_le_right.trans (iInf_le _ j)
  have L : W ≤ V := inf_le_left
  refine ⟨W,L,⟨hv,by rw [Opens.coe_iInf,Set.mem_iInter]; exact mT⟩,
    fun j => res O L (b j) - res O (R j) (g j),fun j =>
      ⟨perturb (L.trans (w.trans l)) ((B j).res (w.trans l) L) (ordRes (hg j) (R j)),?_⟩⟩
  rw [combSub,sub_eq_zero]
  have eq := congrArg (res O (R j)) (E j)
  rw [resComb] at eq
  have F := resComb (O := O) L (res O w ∘ c) (b j)
  exact F.symm.trans eq.symm

lemma uniform (l : U ≤ chartDomain e) (hx : x ∈ U)
    {c : Fin m → Vec O U r} (s : strictAt O x d c q c)
    (hc : ∀ j, ord O d (q j) (c j)) :
    ∃ (V : Opens X) (w : V ≤ U), x ∈ V ∧ relations O d q (res O w ∘ c) := by
  choose a h using fun j => vExists l (hc j)
  obtain ⟨V,w,hv,p,v,t,H,Z,G⟩ := localPoly O e l hx q d (fun i j => a j i)
    (fun i j => (h j).germ (l hx) hx i)
  obtain ⟨W,u,hw,f,hf⟩ := correct l hx s h w hv t v (fun j i => ofSp (H j i)) (by
    intro j i
    apply spInj O
    intro y
    simp only [map_sum,map_mul,map_zero,spRes]
    exact Z y j i)
  refine ⟨W,u.trans w,hw,p,t,f,fun j => ⟨fun i => ((hf j).1 i).1,(hf j).2⟩,?_⟩
  intro T z k b hb hd y hy
  have L := z.trans (u.trans w)
  obtain ⟨B,hB⟩ := vExists (L.trans l) hb
  have D := (vDrop (L.trans l) (vComb (L.trans l) (fun j => (h j).res l L) hB)).mp hd
  obtain ⟨g,hg⟩ := G y (u (z hy)) (fun i => pg O e (l (L hy)) hy (B i)) (by
    intro i
    have E := congrArg (pg O e (l (L hy)) hy) (D i)
    simp only [map_sum,map_mul,pgRes,map_zero] at E
    exact E)
  apply vApprox (L.trans l) (fun j => (hf j).1.res (u.trans (w.trans l)) z) hB hy g
  intro i
  simp only [pgRes]
  exact hg i
end

/-- All single-degree symbols of germs in the image. -/
def imageSymbols (hx : x ∈ chartDomain e) (d : Fin r → ℤ) (a : Fin m → Vec O U r) :
    Set (Fin r → Poly n n) :=
  {z | ∃ (V : Opens X) (w : V ≤ U) (h : x ∈ V) (k : ℤ) (f : Vec O V m)
      (b : Fin r → polynomialOn O n V),
    VHas O e d k (comb O (res O w ∘ a) f) b ∧ ∀ i, pg O e hx h (b i) = z i}

lemma finiteSymbols (S : Set (Fin r → Poly n n)) :
    ∃ T : Finset (Fin r → Poly n n), ↑T ⊆ S ∧
      S ⊆ (Submodule.span (Poly n n) (T : Set (Fin r → Poly n n)) : Set _) := by
  letI := (localGerms n).1
  letI := P103.Ch05.NoetherianFiniteness.mvPolynomial_noetherian (Rn n) (Fin n)
  have H := (P103.Ch05.NoetherianFiniteness.submodule_finiteness (Poly n n)
    (Fin r → Poly n n) (Submodule.span (Poly n n) S)).1
  obtain ⟨T,hT,E⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := Poly n n) S).mp H
  refine ⟨T,hT,?_⟩
  rw [← E]
  exact Submodule.subset_span

def covers (hx : x ∈ chartDomain e) (h : x ∈ V) (d : Fin r → ℤ)
    (a : Fin m → Vec O U r) (B : Fin p → Fin r → polynomialOn O n V) :=
  imageSymbols O e hx d a ⊆
    (Submodule.span (Poly n n) (Set.range (fun j i => pg O e hx h (B j i))) : Set _)

section
variable {O e} {d : Fin r → ℤ} {a : Fin m → Vec O U r} {q : Fin p → ℤ}
  {c : Fin p → Vec O V r} {B : Fin p → Fin r → polynomialOn O n V}

lemma oneComb (a : Fin m → Vec O U r) (j : Fin m) :
    comb O a (Pi.single j 1) = a j := by
  funext i
  simp [comb,Pi.single_apply,ite_mul]

lemma enlarge (l : U ≤ chartDomain e) (h : x ∈ U)
    (b : Fin m → ℤ) (ha : ∀ j, ord O d (b j) (a j)) :
    ∃ (V : Opens X) (w : V ≤ U) (hv : x ∈ V) (p : ℕ) (q : Fin p → ℤ)
      (c : Fin p → Vec O V r) (B : Fin p → Fin r → polynomialOn O n V) (ι : Fin m ↪ Fin p),
      (∀ j, q (ι j) = b j ∧ c (ι j) = res O w (a j)) ∧
      (∀ j, VHas O e d (q j) (c j) (B j)) ∧
      (∀ j, ∃ f, c j = comb O (res O w ∘ a) f) ∧ covers O e (l h) hv d a B := by
  obtain ⟨T,hT,G⟩ := finiteSymbols (imageSymbols O e (l h) d a)
  choose W u hw t f z H Z using fun i : ↥T => hT i.property
  let V := U ⊓ ⨅ i, W i
  have R (i) : V ≤ W i := inf_le_right.trans (iInf_le _ i)
  have w : V ≤ U := inf_le_left
  have hv : x ∈ V := ⟨h,by rw [Opens.coe_iInf,Set.mem_iInter]; exact hw⟩
  choose D hD using fun j => vExists l (ha j)
  let I := Fin m ⊕ ↥T
  let E := Fintype.equivFin I
  let q : I → ℤ := Sum.elim b t
  let c : I → Vec O V r := Sum.elim (res O w ∘ a)
    (fun i => res O (R i) (comb O (res O (u i) ∘ a) (f i)))
  let B : I → Fin r → polynomialOn O n V := Sum.elim
    (fun j i => pr O w (D j i)) (fun j i => pr O (R j) (z j i))
  let ι : Fin m ↪ Fin (Fintype.card I) :=
    ⟨fun j => E (.inl j),fun _ _ he => Sum.inl.inj (E.injective he)⟩
  refine ⟨V,w,hv,_,q ∘ E.symm,c ∘ E.symm,B ∘ E.symm,ι,?_,?_,?_,?_⟩
  · intro j
    simp [ι,q,c]
  · intro j
    simp only [Function.comp_apply]
    cases E.symm j with
    | inl i => exact (hD i).res l w
    | inr i => exact (H i).res ((u i).trans l) (R i)
  · intro j
    simp only [Function.comp_apply]
    cases E.symm j with
    | inl i => exact ⟨Pi.single i 1,(oneComb (res O w ∘ a) i).symm⟩
    | inr i => exact ⟨res O (R i) (f i),resComb (R i) _ _⟩
  · intro y hy
    apply Submodule.span_mono _ (G hy)
    intro v hv'
    let j : ↥T := ⟨v,hv'⟩
    refine ⟨E (.inr j),?_⟩
    funext i
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact (pgRes O e (l h) (R j) hv (z j i)).trans (Z j i)

lemma approxImage (l : U ≤ chartDomain e) (w : V ≤ U) (hv : x ∈ V)
    (hc : ∀ j, VHas O e d (q j) (c j) (B j)) (G : covers O e (l (w hv)) hv d a B)
    (z : W ≤ V) (hw : x ∈ W) (k : ℤ) (f : Vec O W m)
    (H : ord O d k (comb O (res O (z.trans w) ∘ a) f)) :
    ∃ (T : Opens X) (u : T ≤ W), x ∈ T ∧ ∃ g : Vec O T p, ord O q k g ∧
      ord O d (k-1) (res O u (comb O (res O (z.trans w) ∘ a) f) -
        comb O (res O (u.trans z) ∘ c) g) := by
  have L := w.trans l
  obtain ⟨b,hb⟩ := vExists (z.trans L) H
  let y := fun i => pg O e (L hv) hw (b i)
  have M := G (show y ∈ imageSymbols O e (L hv) d a from
    ⟨W,z.trans w,hw,k,f,b,hb,fun _ => rfl⟩)
  obtain ⟨F,hF⟩ := (Submodule.mem_span_range_iff_exists_fun (Poly n n)).mp M
  apply vApprox (z.trans L) (fun j => (hc j).res L z) hb hw F
  intro i
  simp only [pgRes]
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using congrFun hF i

end

section
variable {O e} {d : Fin r → ℤ} {a : Fin m → Vec O U r} {q : Fin p → ℤ}
  {c : Fin p → Vec O V r} {B : Fin p → Fin r → polynomialOn O n V}

lemma changeFamily (w : V ≤ U) (H : ∀ j, ∃ f, c j = comb O (res O w ∘ a) f)
    (z : W ≤ V) (g : Vec O W p) :
    ∃ b, comb O (res O z ∘ c) g = comb O (res O (z.trans w) ∘ a) b := by
  choose f hf using H
  refine ⟨comb O (res O z ∘ f) g,?_⟩
  rw [combComp]
  apply congrArg (fun D => comb O D g)
  funext j
  simp only [Function.comp_apply,hf,resComb]
  rfl

lemma descend (l : U ≤ chartDomain e) (w : V ≤ U) (hv : x ∈ V)
    (hc : ∀ j, VHas O e d (q j) (c j) (B j))
    (hi : ∀ j, ∃ f, c j = comb O (res O w ∘ a) f)
    (G : covers O e (l (w hv)) hv d a B) :
    strictAt O x d (res O w ∘ a) q c := by
  let N := Finset.univ.sup (fun i => (-d i).toNat)
  have aux (n : ℕ) (W : Opens X) (z : W ≤ V) (hw : x ∈ W) (k : ℤ)
      (hk : k + N < n) (b : Vec O W m)
      (H : ord O d k (comb O (res O (z.trans w) ∘ a) b)) :
      ∃ (T : Opens X) (u : T ≤ W), x ∈ T ∧ ∃ g : Vec O T p,
        ord O q k g ∧ comb O (res O (u.trans z) ∘ c) g =
          res O u (comb O (res O (z.trans w) ∘ a) b) := by
    induction n generalizing W k with
    | zero =>
      refine ⟨W,le_rfl,hw,0,fun i => AddSubgroup.zero_mem _,?_⟩
      funext i
      have L : (-d i).toNat ≤ N := Finset.le_sup (f := fun j => (-d j).toNat) (Finset.mem_univ i)
      have Z := H i
      rw [filtration_negative O _ (by omega)] at Z
      have E : comb O (res O (z.trans w) ∘ a) b i = 0 := Z
      change comb O _ 0 i = comb O (res O (z.trans w) ∘ a) b i
      rw [E]
      simp [comb]
    | succ n ih =>
      obtain ⟨T,u,ht,g,hg,D⟩ := approxImage l w hv hc G z hw k b H
      obtain ⟨b',E⟩ := changeFamily w hi (u.trans z) g
      rw [resComb,E] at D
      let a' := res O ((u.trans z).trans w) ∘ a
      have D' : ord O d (k-1) (comb O a' (res O u b - b')) := by
        rw [combSub]; exact D
      obtain ⟨Y,y,hy,f,hf,F⟩ := ih T (u.trans z) ht (k-1) (by omega) _ D'
      refine ⟨Y,y.trans u,hy,f + res O y g,fun i =>
        (OperatorSpec.filtration O Y _).add_mem (ordMono hf (show k-1 ≤ k by omega) i)
          (ordRes hg y i),?_⟩
      rw [combAdd]
      have K : comb O a' (res O u b - b') =
          res O u (comb O (res O (z.trans w) ∘ a) b) - comb O (res O (u.trans z) ∘ c) g := by
        rw [combSub,E,resComb]; rfl
      change comb O _ f = res O y (comb O a' (res O u b - b')) at F
      rw [K] at F
      have R (P Q : Vec O T r) : res O y (P-Q) = res O y P - res O y Q := by
        funext i; exact map_sub (restrictOp O (homOfLE y)) _ _
      rw [R] at F
      have F' := congrArg (fun v => v + res O y (comb O (res O (u.trans z) ∘ c) g)) F
      rw [sub_add_cancel,resComb y (res O (u.trans z) ∘ c) g] at F'
      exact F'
  intro W z hw k b H
  exact aux ((k+N).toNat+1) W z hw k (by omega) b H

lemma strictSelf (w : V ≤ U) (hi : ∀ j, ∃ f, c j = comb O (res O w ∘ a) f)
    (s : strictAt O x d (res O w ∘ a) q c) : strictAt O x d c q c := by
  intro W z hw k b H
  obtain ⟨b',E⟩ := changeFamily w hi z b
  rw [E] at H ⊢
  exact s W z hw k b' H

lemma strictRes {c : Fin p → Vec O U r} (s : strictAt O x d a q c) (w : V ≤ U) :
    strictAt O x d (res O w ∘ a) q (res O w ∘ c) :=
  fun T z => s T (z.trans w)

end

theorem lifts : liftsType.{u} := by
  intro X A O n e U l r m d a b ha x hx
  obtain ⟨V,w,hv,p,q,c,B,ι,I,H,J,G⟩ := enlarge l hx b ha
  have S := descend l w hv H J G
  have C (j) : ord O d (q j) (c j) := fun i => (H j i).1
  obtain ⟨W,z,hw,R⟩ := uniform (w.trans l) hv (strictSelf w J S) C
  refine ⟨W,z.trans w,hw,p,q,res O z ∘ c,ι,fun j => ⟨(I j).1,?_⟩,
    fun j => ⟨ordRes (C j) z,?_⟩,strictRes S z,R⟩
  · rw [Function.comp_apply,(I j).2]; rfl
  · obtain ⟨f,hf⟩ := J j
    exact ⟨res O z f,(congrArg (res O z) hf).trans (resComb z _ _)⟩

end JointExpansions.AN19.Columns
