import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_08
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.AnalyticKernel
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TaylorRelations
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05 FourVolumes.AN05.Operations
open Filter Topology TopCat.Presheaf
universe u
namespace JointExpansions.AN19
open KernelSpec AnalyticSpec TaylorSpec Taylor
open private euclidean from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.AnalyticKernel
namespace Relations
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
  {d n r s p : ℕ} (e : coordinateChart A d) {U V : Opens X} {x : X}
def iso (hx : x ∈ chartDomain e) := (chartGerms O e x hx).2.2.choose
/-- Take a scalar germ in the chart centered at x. -/
def g (hx : x ∈ chartDomain e) (h : x ∈ U) : Scalars O.ring U →+* Rn d :=
  (iso O e hx).toRingHom.comp (Oka.st O.ring U x h)
lemma gres (hx : x ∈ chartDomain e) (l : V ≤ U) (h : x ∈ V) (a : Scalars O.ring U) :
    g O e hx h (rs O.ring l a) = g O e hx (l h) a :=
  congrArg (iso O e hx) (Oka.stRes O.ring l h a)

lemma liftMany {ι : Type} [Finite ι] (hx : x ∈ chartDomain e) (h : x ∈ U) (a : ι → Rn d) :
    ∃ V : Opens X, V ≤ U ∧ ∃ hv : x ∈ V, ∃ t : ι → Scalars O.ring V,
      ∀ i, g O e hx hv (t i) = a i := by
  choose W l hw t ht using fun i => exists_le_germ_eq O.ring.obj ((iso O e hx).symm (a i)) h
  let V := U ⊓ ⨅ i, W i
  have k (i) : V ≤ W i := inf_le_right.trans (iInf_le _ i)
  refine ⟨V,inf_le_left,⟨h,by rw [Opens.coe_iInf,Set.mem_iInter]; exact hw⟩,
    fun i => rs O.ring (k i) (t i),fun i => ?_⟩
  rw [gres]
  exact (congrArg (iso O e hx) (ht i)).trans (RingEquiv.apply_symm_apply _ _)

lemma spread (hx : x ∈ chartDomain e) (h : x ∈ U) (a b : Scalars O.ring U)
    (eq : g O e hx h a = g O e hx h b) :
    ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ chartDomain e) (m : y ∈ U), g O e hy m a = g O e hy m b := by
  obtain ⟨V,hv,i,j,H⟩ := germ_eq O.ring.obj x h h a b ((iso O e hx).injective eq)
  rw [Subsingleton.elim j i] at H
  filter_upwards [V.isOpen.mem_nhds hv] with y hy z m
  rw [← gres O e z i.le hy a, ← gres O e z i.le hy b]
  exact congrArg (g O e z hy) H


attribute [local instance] holomorphicCommRing
open MvPolynomial
def pg (hx : x ∈ chartDomain e) (h : x ∈ U) : polynomialOn O n U →+* Poly d n :=
  MvPolynomial.map (g O e hx h)
def pr (l : V ≤ U) : polynomialOn O n U →+* polynomialOn O n V :=
  MvPolynomial.map (O.ring.obj.map (homOfLE l).op).hom
lemma pgRes (hx : x ∈ chartDomain e) (l : V ≤ U) (h : x ∈ V) (a : polynomialOn O n U) :
    pg O e hx h (pr O l a) = pg O e hx (l h) a := by
  rw [pg,pr,MvPolynomial.map_map,pg]
  congr 2
  exact RingHom.ext (gres O e hx l h)
lemma spRes (l : V ≤ U) (y : V) (a : polynomialOn O n U) :
    specializePolynomial O y (pr O l a) =
      specializePolynomial O ⟨y.val,l y.property⟩ a := by
  rw [specializePolynomial,pr,MvPolynomial.map_map,specializePolynomial]
  congr 2
  exact RingHom.ext fun t => O.res (homOfLE l) t y

variable {ι : Type} [Finite ι]
lemma reps (h : x ∈ U) (a : ι → ↥(symbolRing O n U)) :
    ∃ V : Opens X, ∃ l : V ≤ U, x ∈ V ∧ ∃ t : ι → polynomialOn O n V,
      ∀ i (y : V), specializePolynomial O y (t i) = (a i).val ⟨y.val,l y.property⟩ := by
  choose W hw l t ht using fun i => (a i).property ⟨x,h⟩
  let V := U ⊓ ⨅ i, W i
  have k (i) : V ≤ W i := inf_le_right.trans (iInf_le _ i)
  exact ⟨V,inf_le_left,⟨h,by rw [Opens.coe_iInf,Set.mem_iInter]; exact hw⟩,
    fun i => pr O (k i) (t i),fun i y => (spRes O _ _ _).trans (ht i _)⟩

/-- Lift all coefficients on one open set, keeping every absent monomial absent. -/
lemma liftPoly (hx : x ∈ chartDomain e) (h : x ∈ U) (a : ι → Poly d n) :
    ∃ V : Opens X, V ≤ U ∧ ∃ hv : x ∈ V, ∃ t : ι → polynomialOn O n V,
      ∀ i, pg O e hx hv (t i) = a i ∧ (t i).support ⊆ (a i).support := by
  obtain ⟨W,l,hw,t,ht⟩ := liftMany O e hx h
    (fun z : Σ i, ↥(a i).support => (a z.1).coeff z.2.val)
  let f := fun i (α : Fin n →₀ ℕ) => if m : α ∈ (a i).support then t ⟨i,α,m⟩ else 0
  refine ⟨W,l,hw,fun i => ∑ α ∈ (a i).support, monomial α (f i α),fun i => ⟨?_,?_⟩⟩
  · rw [map_sum]
    conv_rhs => rw [(a i).as_sum]
    apply Finset.sum_congr rfl
    intro α m
    rw [pg,map_monomial,show f i α = _ from dite_eq_left m,ht]
  · intro α m
    by_contra hn
    apply mem_support_iff.mp m
    rw [coeff_sum]
    exact Finset.sum_eq_zero fun β hb => by simp [coeff_monomial, show β ≠ α by rintro rfl; contradiction]

lemma spInj (a b : polynomialOn O n U)
    (h : ∀ y : U, specializePolynomial O y a = specializePolynomial O y b) : a = b := by
  apply MvPolynomial.ext
  intro α
  apply O.inj
  funext y
  have H := congrArg (fun p : fiberPolynomial n => p.coeff α) (h y)
  simp only [specializePolynomial,coeff_map] at H
  exact H

lemma spZero (hx : x ∈ chartDomain e) (h : x ∈ U) (a : polynomialOn O n U)
    (ha : pg O e hx h a = 0) :
    ∀ᶠ y in 𝓝 x, ∀ m : y ∈ U, specializePolynomial O ⟨y,m⟩ a = 0 := by
  have H (α : ↥a.support) : ∀ᶠ y in 𝓝 x, ∀ m : y ∈ U, O.eval U (a.coeff α.val) ⟨y,m⟩ = 0 := by
    have z : g O e hx h (a.coeff α.val) = g O e hx h 0 := by
      rw [← coeff_map,show MvPolynomial.map (g O e hx h) a = 0 from ha,map_zero]; rfl
    obtain ⟨V,hv,i,j,E⟩ := germ_eq O.ring.obj x h h _ _ ((iso O e hx).injective z)
    filter_upwards [V.isOpen.mem_nhds hv] with y hy m
    exact (O.res i _ ⟨y,hy⟩).symm.trans (by rw [E,map_zero,map_zero];rfl)
  filter_upwards [eventually_all.mpr H] with y hy m
  apply MvPolynomial.ext
  intro α
  rw [specializePolynomial,coeff_map]
  by_cases k : α ∈ a.support
  · exact hy ⟨α,k⟩ m
  · rw [notMem_support_iff.mp k,map_zero]; rfl


def Generates {R : Type} [CommRing R] (a : Fin s → Fin r → R) (v : Fin p → Fin r → R) :=
  ∀ u : Fin r → R, (∀ i, ∑ j, a i j * u j = 0) →
    ∃ f : Fin p → R, ∀ j, ∑ k, v k j * f k = u j

lemma gMix (hx : x ∈ chartDomain e) (h : x ∈ V) (l : V ≤ U)
    (a : Fin r → Vec O.ring U s) (u : Vec O.ring V r) (i : Fin s) :
    g O e hx h (mix a l u i) = ∑ j, g O e hx (l h) (a j i) * g O e hx h (u j) := by
  rw [coord,g,RingHom.comp_apply,Oka.stComb,map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_mul _ _ _).trans (mul_comm _ _)

lemma genGerm (hx : x ∈ chartDomain e) (h : x ∈ V) (l : V ≤ U)
    (a : Fin r → Vec O.ring U s) (v : Fin p → Vec O.ring V r) (H : spansAt a l v x) :
    Generates (fun i j => g O e hx (l h) (a j i)) (fun k j => g O e hx h (v k j)) := by
  intro u hu
  obtain ⟨W,k,hw,t,ht⟩ := liftMany O e hx h u
  obtain ⟨T,q,hT,eq⟩ := Oka.stEq (R := O.ring) (mix a (k.trans l) t) (fun _ => 0) hw (by
    intro i
    apply (iso O e hx).injective
    change g O e hx hw (mix a _ t i) = g O e hx hw 0
    rw [gMix,map_zero]
    simp only [ht,hu])
  obtain ⟨D,m,hd,f,hf⟩ := H T (q.trans k) (restrictTuple O.ring q t) (by
    rw [solutions,LinearMap.mem_ker,← mixRes a (k.trans l) q,eq]
    exact funext fun _ => map_zero _) hT
  refine ⟨fun j => g O e hx hd (f j),fun j => ?_⟩
  rw [← gMix O e hx hd (m.trans (q.trans k)) v f,hf,rt]
  exact (gres O e hx (m.trans q) hd _).trans (ht j)


lemma combNear (hx : x ∈ chartDomain e) (h : x ∈ V) (l : V ≤ U)
    (v : Fin p → Vec O.ring U r) (t : Vec O.ring V r)
    (f : Fin p → Rn d) (hf : ∀ j, ∑ k, g O e hx (l h) (v k j) * f k = g O e hx h (t j)) :
    ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ chartDomain e) (m : y ∈ V), ∃ c : Fin p → Rn d,
      ∀ j, ∑ k, g O e hy (l m) (v k j) * c k = g O e hy m (t j) := by
  obtain ⟨W,q,hw,b,hb⟩ := liftMany O e hx h f
  have H (j) := spread O e hx hw (mix v (q.trans l) b j) (rs O.ring q (t j)) (by
    rw [gMix,gres]; simp only [hb,hf])
  filter_upwards [W.isOpen.mem_nhds hw,eventually_all.mpr H] with y w H' hy m
  refine ⟨fun k => g O e hy w (b k),fun j => ?_⟩
  simpa only [gMix,gres] using H' j hy w

/-- Express a finite analytic generating family in terms of v at x. The finitely many equalities persist together, so v spans the kernel at nearby points. -/
lemma openGen (hx : x ∈ chartDomain e) (h : x ∈ U)
    (a : Fin r → Vec O.ring U s) (v : Fin p → Vec O.ring U r)
    (H : Generates (fun i j => g O e hx h (a j i)) (fun k j => g O e hx h (v k j))) :
    ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ chartDomain e) (m : y ∈ U),
      Generates (fun i j => g O e hy m (a j i)) (fun k j => g O e hy m (v k j)) := by
  obtain ⟨V,l,hv,q,t,ht,gen⟩ := finiteSolutions (Oka.okaManifold O) a x h
  have C (i : Fin q) := H (fun j => g O e hx hv (t i j)) (fun k => by
    rw [← gMix O e hx hv l a (t i),LinearMap.mem_ker.mp (ht i)]
    exact map_zero _)
  choose f hf using C
  filter_upwards [V.isOpen.mem_nhds hv,eventually_all.mpr
    (fun i => combNear O e hx hv l v (t i) (f i) (hf i))] with y w B hy m u hu
  choose c hc using fun i => B i hy w
  obtain ⟨b,hb⟩ := genGerm O e hy w l a t (gen y w) u hu
  refine ⟨fun k => ∑ i, c i k * b i,fun j => ?_⟩
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,hc,hb]


def center (n : ℕ) (x : X) : Cn (d+n) := Fin.append (e.val x) (0 : Cn n)

def funP (a : polynomialOn O n U) (z : Cn (d+n)) : ℂ :=
  if h : e.val.symm (KernelSpec.base z) ∈ U then
    evaluateSymbol (specializePolynomial O ⟨_,h⟩ a) (fiber z) else 0

/-- Centering at (x,0) translates only the base coordinates. Thus evaluating a polynomial of centered germs agrees with taking the joint germ after evaluation. -/
lemma evalPG (hx : x ∈ chartDomain e) (h : x ∈ U) (a : polynomialOn O n U) :
    (ev d n (pg O e hx h a)).val =
      (fun z => funP O e a (z + center e n x) : Germ (𝓝 (0 : Cn (d+n))) ℂ) := by
  induction a using MvPolynomial.induction_on with
  | C b =>
    let f := fun y : Cn d => if m : e.val.symm y ∈ U then O.eval U b ⟨_,m⟩ else 0
    have G : (g O e hx h b).val =
        (fun z => f (z + e.val x) : Germ (𝓝 (0 : Cn d)) ℂ) := by
      apply (chartGerms O e x hx).2.2.choose_spec U h b f
      filter_upwards [(chartDomain e).isOpen.mem_nhds hx] with y hy m
      simp [f,e.val.left_inv hy,m]
    rw [pg,map_C,ev,eval₂Hom_C]
    change (g O e hx h b).val.compTendsto _ (FiberSeries.tends d n) = _
    rw [G]
    apply Germ.coe_eq.mpr
    apply Eventually.of_forall
    intro z
    have E : KernelSpec.base (d := d) (n := n) (z + center e n x) =
        FiberSeries.base d n z + e.val x := by
      funext i; simp [KernelSpec.base,FiberSeries.base,center]
    simp [funP,E,evaluateSymbol,specializePolynomial,f]
  | add a b ha hb =>
    rw [map_add,map_add]
    change (ev d n _).val + (ev d n _).val = _
    rw [ha,hb]
    apply Germ.coe_eq.mpr
    apply Eventually.of_forall
    intro z
    simp [funP,evaluateSymbol]
    split <;> simp
  | mul_X a j ha =>
    rw [map_mul,map_mul,show ev d n (pg O e hx h (MvPolynomial.X j)) = GermSpec.fiberVar d j by
      rw [pg,map_X,ev,eval₂Hom_X']]
    change (ev d n _).val * (GermSpec.fiberVar d j).val = _
    rw [ha]
    change ((fun z => funP O e a (z + center e n x) * z (Fin.natAdd d j)) :
      Germ (𝓝 (0 : Cn (d+n))) ℂ) = _
    apply Germ.coe_eq.mpr
    apply Eventually.of_forall
    intro z
    unfold funP
    dsimp only
    split <;> simp [specializePolynomial,evaluateSymbol,fiber,center]


def std (k : ℕ) : coordinateChart (euclidean k) k :=
  ⟨OpenPartialHomeomorph.refl _,rfl,HEq.rfl⟩

lemma gFun {k : ℕ} (H : HolomorphicRingSheaf (euclidean k))
    {W : Opens (ambient k)} {z : Cn k} (m : z ∈ W) (a : Scalars H.ring W) (F : Cn k → ℂ) :
    (g H (std k) (x := z) trivial m a).val = (fun w => F (w+z) : Germ (𝓝 (0 : Cn k)) ℂ) ↔
      ∀ᶠ w in 𝓝 z, ∀ hw : w ∈ W, H.eval W a ⟨w,hw⟩ = F w := by
  refine ⟨fun eq => ?_, fun h => (chartGerms H (std k) z trivial).2.2.choose_spec W m a F h⟩
  let G := fun w : Cn k => if hw : w ∈ W then H.eval W a ⟨w,hw⟩ else 0
  have E : (g H (std k) (x := z) trivial m a).val = (fun w => G (w+z) :
      Germ (𝓝 (0 : Cn k)) ℂ) := by
    apply (chartGerms H (std k) z trivial).2.2.choose_spec W m a G
    exact Eventually.of_forall fun w hw => by change _ = G w; simp [G,hw]
  have T : Tendsto (fun w => w-z) (𝓝 z) (𝓝 0) := by
    simpa using (show Continuous (fun w : Cn k => w-z) by fun_prop).tendsto z
  filter_upwards [T.eventually (Germ.coe_eq.mp (E.symm.trans eq))] with w hw h
  simpa [G,h] using hw

lemma centerTend (hx : x ∈ chartDomain e) (n : ℕ) :
    Tendsto (center e n) (𝓝 x) (𝓝 (center e n x)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  cases i using Fin.addCases with
  | left i => simp only [center,Fin.append_left]; exact (continuous_apply i).continuousAt.comp (e.val.continuousAt hx)
  | right i => simp [center]

/-- Realize the joint germs at one center. Equality with the evaluated functions on an open set identifies the same sections at every nearby center. -/
lemma nearLift (H : HolomorphicRingSheaf (euclidean (d+n))) (hx : x ∈ chartDomain e)
    (h : x ∈ U) (a : ι → polynomialOn O n U) :
    ∃ W : Opens (ambient (d+n)), ∃ _m : center e n x ∈ W,
    ∃ t : ι → Scalars H.ring W, ∀ᶠ y in 𝓝 x,
      center e n y ∈ W ∧ ∀ (hy : y ∈ chartDomain e) (l : y ∈ U) (w : center e n y ∈ W) i,
        g H (std _) (x := center e n y) trivial w (t i) = ev d n (pg O e hy l (a i)) := by
  obtain ⟨W,_,m,t,ht⟩ := liftMany H (std _) (x := center e n x) trivial
    (show center e n x ∈ (⊤ : Opens (ambient (d+n))) from trivial)
    (fun i => ev d n (pg O e hx h (a i)))
  have E (i) := (gFun H m (t i) (funP O e (a i))).mp
    ((congrArg Subtype.val (ht i)).trans (evalPG O e hx h _))
  refine ⟨W,m,t,?_⟩
  filter_upwards [(centerTend e hx n).eventually (W.isOpen.mem_nhds m),
    (centerTend e hx n).eventually (eventually_eventually_nhds.mpr (eventually_all.mpr E))]
    with y w B
  refine ⟨w,fun hy l w' i => Subtype.ext ?_⟩
  rw [evalPG]
  exact (gFun H w' _ _).mpr (B.mono fun _ b => b i)


lemma polyOpenGen (hx : x ∈ chartDomain e) (h : x ∈ U)
    (a : Fin s → Fin r → polynomialOn O n U) (v : Fin p → Fin r → polynomialOn O n U)
    (G : Generates (fun i j => ev d n (pg O e hx h (a i j)))
      (fun k j => ev d n (pg O e hx h (v k j)))) :
    ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ chartDomain e) (m : y ∈ U),
      Generates (fun i j => ev d n (pg O e hy m (a i j)))
        (fun k j => ev d n (pg O e hy m (v k j))) := by
  let H := structureSheaf (euclidean (d+n))
  let b : (Fin s × Fin r) ⊕ (Fin p × Fin r) → polynomialOn O n U :=
    Sum.elim (Function.uncurry a) (Function.uncurry v)
  obtain ⟨W,w,t,E⟩ := nearLift O e H hx h b
  let A' := fun j i => t (.inl (i,j))
  let V' := fun k j => t (.inr (k,j))
  have F := openGen H (std _) (x := center e n x) trivial w A' V' (by
    simpa only [A',V',E.self_of_nhds.2 hx h w,b,Sum.elim_inl,Sum.elim_inr,
      Function.uncurry_apply_pair] using G)
  filter_upwards [E,(centerTend e hx n).eventually F] with y hy hf l m
  simpa only [A',V',hy.2 l m hy.1,b,Sum.elim_inl,Sum.elim_inr,
    Function.uncurry_apply_pair] using hf trivial hy.1

/-- For each shifted degree s, approximate the analytic multipliers past all degrees s - b j. Retain only the part of degree s - t k in multiplier k. Sum over the shifted support of u. -/
lemma desc (b : Fin r → ℤ) (t : Fin p → ℤ) (v : Fin p → Fin r → Poly d n)
    (hv : ∀ k j, TaylorSpec.Hom (t k - b j) (v k j))
    (u : Fin r → Poly d n) (f : Fin p → Rn (d+n))
    (hf : ∀ j, ∑ k, ev d n (v k j) * f k = ev d n (u j)) :
    ∃ c : Fin p → Poly d n, ∀ j, ∑ k, v k j * c k = u j := by
  let T := Finset.univ.biUnion fun j => (u j).support.image fun α => wt α + b j
  have one (s : ℤ) : ∃ c : Fin p → Poly d n, ∀ j,
      ∑ k, v k j * c k = part (s-b j) (u j) := by
    let M := (∑ j, (s-b j).toNat) + 1
    choose q hq using fun k => approx (n := d) (m := n) M (f k)
    refine ⟨fun k => part (s-t k) (q k),fun j => ?_⟩
    have E : ev d n ((∑ k, v k j * q k) - u j) ∈ GermSpec.fiberIdeal d n ^ M := by
      rw [map_sub,map_sum,← hf,← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro k _
      rw [map_mul,← mul_sub]
      exact Ideal.mul_mem_left _ _ (by simpa using (GermSpec.fiberIdeal d n ^ M).neg_mem (hq k))
    apply MvPolynomial.ext
    intro α
    rw [coeff_sum,partCoeff]
    simp only [mulPart _ _ _ _ _ (hv _ _)]
    by_cases hα : wt α = s-b j
    · have hM := Finset.single_le_sum (f := fun j => (s-b j).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have L := low _ M E α (by unfold M; omega)
      rw [coeff_sub,coeff_sum,sub_eq_zero] at L
      simpa only [hα,ite_true] using L
    · simp [hα]
  choose c hc using one
  refine ⟨fun k => ∑ s ∈ T, c s k, fun j => ?_⟩
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hc]
  apply MvPolynomial.ext
  intro α
  rw [coeff_sum]
  by_cases hα : α ∈ (u j).support
  · have mem : wt α + b j ∈ T :=
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨α,hα,rfl⟩⟩
    rw [Finset.sum_eq_single_of_mem _ mem]
    · simp [partCoeff]
    · intro s _ ne
      rw [partCoeff,ite_eq_right (by omega)]
  · simp [partCoeff,notMem_support_iff.mp hα]


lemma atOrigin (b : Fin r → ℤ) (c : Fin s → ℤ) (D : Matrix (Fin s) (Fin r) (Poly d n))
    (hD : ∀ i j, TaylorSpec.Hom (b j - c i) (D i j)) :
    ∃ (p : ℕ) (v : Fin p → Fin r → Poly d n) (t : Fin p → ℤ),
      (∀ k j, TaylorSpec.Hom (t k - b j) (v k j)) ∧
      (∀ k i, ∑ j, D i j * v k j = 0) ∧
      Generates (fun i j => ev d n (D i j)) (fun k j => ev d n (v k j)) := by
  obtain ⟨S,hS,K⟩ := Taylor.finish b c D hD
  let E := (Fintype.equivFin ↥S).symm
  let v := fun k => (E k).val
  choose t ht using fun k => (hS (E k).property).1
  refine ⟨_,v,t,ht,fun k => (hS (E k).property).2,fun u hu => ?_⟩
  have eq : ((fun w j => ev d n (w j)) '' (S : Set (Fin r → Poly d n))) =
      Set.range (fun k j => ev d n (v k j)) := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨k,hk⟩ := E.surjective ⟨w,hw⟩
      exact ⟨k,by simp [v,hk]⟩
    · rintro ⟨k,rfl⟩
      exact ⟨_,(E k).property,rfl⟩
  have mem : u ∈ Taylor.ker D := hu
  rw [K,eq,Submodule.mem_span_range_iff_exists_fun] at mem
  obtain ⟨f,hf⟩ := mem
  refine ⟨f,fun j => ?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using congrFun hf j

lemma homPG (hx : x ∈ chartDomain e) (h : x ∈ U) (a : polynomialOn O n U)
    (k : ℤ) (ha : ∀ y : U, ∀ α ∈ (specializePolynomial O y a).support, wt α = k) :
    TaylorSpec.Hom k (pg O e hx h a) := by
  intro α m
  by_contra ne
  have Z : a.coeff α = 0 := by
    apply O.inj
    rw [map_zero]
    funext y
    have E := notMem_support_iff.mp (show α ∉ (specializePolynomial O y a).support from
      fun H => ne (ha y α H))
    rw [specializePolynomial,coeff_map] at E
    exact E
  exact mem_support_iff.mp m (by rw [pg,coeff_map,Z,map_zero])

lemma downGen (b : Fin r → ℤ) (t : Fin p → ℤ)
    (a : Fin s → Fin r → Poly d n) (v : Fin p → Fin r → Poly d n)
    (hv : ∀ k j, TaylorSpec.Hom (t k - b j) (v k j))
    (G : Generates (fun i j => ev d n (a i j)) (fun k j => ev d n (v k j))) :
    Generates a v := by
  intro u hu
  obtain ⟨f,hf⟩ := G (fun j => ev d n (u j)) (fun i => by
    simpa only [map_sum,map_mul,map_zero] using congrArg (ev d n) (hu i))
  exact desc b t v hv u f hf

lemma shrink {P : X → Prop} (h : x ∈ U) (H : ∀ᶠ y in 𝓝 x, P y) :
    ∃ V : Opens X, V ≤ U ∧ x ∈ V ∧ ∀ y ∈ V, P y := by
  obtain ⟨W,l,o,m⟩ := mem_nhds_iff.mp H
  exact ⟨U ⊓ ⟨W,o⟩,inf_le_left,⟨h,m⟩,fun _ hy => l hy.2⟩


/-- Choose homogeneous polynomial generators at x, lift them, and shrink simultaneously for the polynomial identities and the analytic spanning property. -/
lemma localPoly (l : U ≤ chartDomain e) (h : x ∈ U)
    (b : Fin r → ℤ) (c : Fin s → ℤ) (a : Fin s → Fin r → polynomialOn O n U)
    (ha : ∀ i j, TaylorSpec.Hom (b j - c i) (pg O e (l h) h (a i j))) :
    ∃ (V : Opens X) (q : V ≤ U), x ∈ V ∧
    ∃ (p : ℕ) (v : Fin p → Fin r → polynomialOn O n V) (t : Fin p → ℤ),
      (∀ k j (z : V), ∀ α ∈ (specializePolynomial O z (v k j)).support, wt α = t k - b j) ∧
      (∀ (z : V) k i, ∑ j, specializePolynomial O ⟨z.val,q z.property⟩ (a i j) *
        specializePolynomial O z (v k j) = 0) ∧
      ∀ y (m : y ∈ V), Generates (fun i j => pg O e (l (q m)) (q m) (a i j))
        (fun k j => pg O e (l (q m)) m (v k j)) := by
  let D : Matrix (Fin s) (Fin r) (Poly d n) := fun i j => pg O e (l h) h (a i j)
  obtain ⟨p,v,t,hv,rel,G⟩ := atOrigin b c D ha
  obtain ⟨W,k,w,u,hu⟩ := liftPoly O e (l h) h (Function.uncurry v)
  let B := fun i j => u (i,j)
  let A' := fun i j => pr O k (a i j)
  have H (i j) : pg O e (l h) w (B i j) = v i j := (hu (i,j)).1
  have T := polyOpenGen O e (l h) w A' B (by
    simp only [A',pgRes,H]
    exact G)
  have Z (i : Fin p) (j : Fin s) := spZero O e (l h) w (∑ z, A' j z * B i z) (by
    simp only [map_sum,map_mul,A',pgRes,H]
    exact rel i j)
  obtain ⟨V,q,m,F⟩ := shrink w (T.and (eventually_all.mpr fun i => eventually_all.mpr (Z i)))
  refine ⟨V,q.trans k,m,p,fun i j => pr O q (B i j),t,?_,?_,?_⟩
  · intro i j z α M
    rw [spRes] at M
    exact hv i j α ((hu (i,j)).2 (support_map_subset _ (B i j) M))
  · intro z i j
    have E := (F z.val z.property).2 i j (q z.property)
    simp only [map_sum,map_mul,A',spRes] at E
    simp only [spRes]
    exact E
  · intro y hy
    simp only [pgRes]
    have E := (F y hy).1 (l (k (q hy))) (q hy)
    simp only [A',pgRes] at E
    exact downGen b t _ _ (fun i j α M =>
      hv i j α ((hu (i,j)).2 (support_map_subset _ (B i j) M))) E

lemma express (hx : x ∈ chartDomain e) (h : x ∈ U) (l : U ≤ V)
    (v : Fin p → Fin r → polynomialOn O n V) (u : Fin r → polynomialOn O n U)
    (f : Fin p → Poly d n)
    (hf : ∀ j, ∑ k, pg O e hx (l h) (v k j) * f k = pg O e hx h (u j)) :
    ∃ (T : Opens X) (q : T ≤ U), x ∈ T ∧ ∃ b : Fin p → ↥(symbolRing O n T),
      ∀ (z : T) j, ∑ k, specializePolynomial O ⟨z.val,l (q z.property)⟩ (v k j) *
        (b k).val z = specializePolynomial O ⟨z.val,q z.property⟩ (u j) := by
  obtain ⟨W,k,w,a,ha⟩ := liftPoly O e hx h f
  have H (i) : pg O e hx w (a i) = f i := (ha i).1
  have Z (j) := spZero O e hx w
    ((∑ i, pr O (k.trans l) (v i j) * a i) - pr O k (u j)) (by
      simp only [map_sub,map_sum,map_mul,pgRes,H,hf,sub_self])
  obtain ⟨T,q,m,E⟩ := shrink w (eventually_all.mpr Z)
  refine ⟨T,q.trans k,m,fun i => polynomialSection O n T (pr O q (a i)),fun z j => ?_⟩
  have eq := E z.val z.property j (q z.property)
  simp only [map_sub,map_sum,map_mul,spRes,sub_eq_zero] at eq
  change ∑ i, _ * specializePolynomial O z (pr O q (a i)) = _
  simp only [spRes]
  exact eq


end Relations
open Relations
attribute [local instance] holomorphicCommRing
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false

theorem localHomogeneousRelations : localHomogeneousRelationsType.{u} := by
  intro X A O d n r s e b c a ha x hx
  obtain ⟨U,l,h,P,hP⟩ := reps O hx (fun ij : Fin s × Fin r => a ij.1 ij.2)
  let D := fun i j => P (i,j)
  have E (i j) (z : U) : specializePolynomial O z (D i j) =
      (a i j).val ⟨z.val,l z.property⟩ := hP (i,j) z
  obtain ⟨V,q,m,p,v,t,hv,rel,G⟩ := localPoly O e l h b c D (by
    intro i j
    apply homPG
    intro z
    rw [E]
    exact ha i j _)
  refine ⟨V,q.trans l,m,p,fun k j => polynomialSection O n V (v k j),
    fun k => ⟨t k,hv k⟩,?_,?_⟩
  · intro z k i
    have eq := rel z k i
    simp only [E] at eq
    exact eq
  intro W w u hu y hy
  obtain ⟨L,k,mL,B,hB⟩ := reps O hy u
  have iL := ((k.trans w).trans q).trans l
  have Z (i) : ∑ j, pr O ((k.trans w).trans q) (D i j) * B j = 0 := by
    apply spInj O
    intro z
    simp only [map_sum,map_mul,spRes,E,hB,map_zero]
    exact hu ⟨z.val,k z.property⟩ i
  obtain ⟨f,hf⟩ := G y (w hy) (fun j => pg O e (iL mL) mL (B j)) (fun i => by
    have eq := congrArg (pg O e (iL mL) mL) (Z i)
    simp only [map_sum,map_mul,pgRes,map_zero] at eq
    exact eq)
  obtain ⟨T,o,hT,F,hF⟩ := Relations.express O e (iL mL) mL (k.trans w) v B f hf
  refine ⟨T,o.trans k,hT,F,fun z j => ?_⟩
  exact (hF z j).trans (hB j _)

end JointExpansions.AN19

