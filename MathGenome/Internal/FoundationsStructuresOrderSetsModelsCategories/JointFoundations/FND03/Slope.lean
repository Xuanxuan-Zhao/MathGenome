import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Slope
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Taylor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RankOne
import Mathlib.Tactic.Linarith

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField RankOne Filter Topology
open private transport_lt immediate_criterion from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate
open private near eq_of_better val_pow finite_gamma finite_beta finite_mult from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Taylor
open private pow_small dense_near from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RankOne
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L}
  {h : IsValuedEmbedding A B (algebraMap K L)} {x y : L}

theorem immediate_rank (h : IsValuedEmbedding A B (algebraMap K L))
    (hi : Immediate h) (hr : IsRankOne (Gamma A)) : IsRankOne (Gamma B) := by
  have hin := (side_embeddings h).1
  have ord := (side_embeddings h).2.2.2.2.2.1
  have := hr.1
  refine ⟨hin.nontrivial, ?_⟩
  intro H hc hn
  let G := H.comap (valueHom h)
  have gc : Set.OrdConnected (G : Set (Gamma A)) := by
    constructor
    intro a ha b hb t ht
    exact hc.out (x := valueMap h a) (y := valueMap h b) ha hb
      ⟨(ord a t).mpr ht.1,(ord t b).mpr ht.2⟩
  have gn : G ≠ ⊥ := by
    intro he
    apply hn
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨a,rfl⟩ := hi.1 z
    have ha : a ∈ G := hz
    rw [he,AddSubgroup.mem_bot] at ha
    rw [ha,AddSubgroup.mem_bot]
    exact (side_embeddings h).2.2.1
  apply top_unique
  intro z _
  obtain ⟨a,rfl⟩ := hi.1 z
  change a ∈ G
  rw [hr.2 G gc gn]
  trivial

private theorem immSub (hi : Immediate h) (F : IntermediateField K L) :
    ImmediateIntermediate A B F :=
  (immediate_criterion h F).mpr fun z _ hz => immediate_improve h hi z hz

private theorem dense_hensel {E : Type u} [Field E] [Algebra E L]
    {D : ValuationSubring E} (hr : IsRankOne (Gamma D))
    (hh : IsHenselization.{u,u,u} D B) (y t : L) (ht : t ≠ 0) :
    ∃ z : E, value B t < value B (y - algebraMap E L z) := by
  obtain ⟨M,_,V,f,_,hd,_,hm,k,_⟩ := RankOne.completion D hr
  obtain ⟨g,⟨hg,eg⟩,_⟩ := hh.2.2.2 M _ hm f k
  have hn : V.v.restrict (g t) ≠ 0 := by simp [ht]
  obtain ⟨z,hz⟩ := dense_near hd (b := g y)
    (P := fun a => V.v.restrict (a - g y) < V.v.restrict (g t))
    (Valued.mem_nhds.mpr ⟨Units.mk0 _ hn,Set.Subset.rfl⟩)
  refine ⟨z,?_⟩
  rw [← transport_lt hg,map_sub,← RingHom.comp_apply,eg,← neg_sub,value_neg,
    ← not_le,← divides_iff_value_le]
  exact fun he => (V.v.restrict_lt_iff.mp hz).not_ge
    ((V.v.isEquiv_valuation_valuationSubring _ _).mpr he)

private theorem val_lt {a b : L} :
    value B a < value B b ↔ B.valuation b < B.valuation a := by
  rw [← not_le,value_le_iff,not_le]

private theorem rational_approx (hi : Immediate h) (hr : IsRankOne (Gamma B))
    (x z : L) (hz : z ∈ K⟮x⟯) (t : L) (ht : t ≠ 0) :
    ∃ p : K[X], value B t < value B (z - aeval x p) := by
  by_cases hzero : z = 0
  · exact ⟨0,by simp [hzero,lt_top_iff_ne_top,value_eq_top_iff,ht]⟩
  obtain ⟨p,q,he⟩ := (mem_adjoin_simple_iff K z).mp hz
  have hq : aeval x q ≠ 0 := fun e => hzero (by rw [he,e,div_zero])
  obtain ⟨a,ha⟩ := immediate_improve h hi _ hq
  let b := algebraMap K L a
  have hb : b ≠ 0 := by
    intro e
    change value B _ < value B (_ - b) at ha
    rw [e,sub_zero] at ha
    exact ha.false
  let w := 1 - aeval x q / b
  have hw : B.valuation w < 1 := by
    rw [show w = -((aeval x q - b) / b) by rw [sub_div,div_self hb]; ring,
      Valuation.map_neg,map_div₀,div_lt_one₀ (show 0 < B.valuation b from pos_of_ne_zero (by simp [hb]))]
    apply val_lt.mp
    exact (eq_of_better ha).trans_lt ha
  obtain ⟨n,hn⟩ := pow_small B hr _ (B.valuation t / B.valuation z) hw
    (by simp [ht,hzero])
  have geom (m : ℕ) : ∃ f : K[X], z - aeval x f = w^m * z := by
    induction m with
    | zero => exact ⟨0,by simp⟩
    | succ m ih =>
      obtain ⟨f,hf⟩ := ih
      have eq : z * aeval x q = aeval x p := by rw [he,div_mul_cancel₀ _ hq]
      refine ⟨f + (1 - q * C a⁻¹)^m * p * C a⁻¹,?_⟩
      simp only [map_add,map_mul,map_pow,map_sub,map_one,aeval_C,map_inv₀]
      rw [← eq,← sub_sub,hf,pow_succ]
      unfold w b
      ring
  obtain ⟨f,hf⟩ := geom n
  refine ⟨f,?_⟩
  rw [hf,val_lt,map_mul,map_pow]
  exact (lt_div_iff₀ (show 0 < B.valuation z from pos_of_ne_zero (by simp [hzero]))).mp hn

theorem polynomial_density : Laws.polynomial_density.{u} := by
  intro K L _ _ _ A B h hi hr x hx y t ht
  obtain ⟨k,hk⟩ := immSub hi K⟮x⟯
  obtain ⟨z,hz⟩ := dense_hensel (immediate_rank k hk hr) hx y t ht
  obtain ⟨p,hp⟩ := rational_approx hi (immediate_rank h hi hr) x z z.property t ht
  refine ⟨p,?_⟩
  rw [← sub_add_sub_cancel y (z : L) (aeval x p)]
  exact (lt_min hz hp).trans_le (value_add_ge B _ _)

variable {r : Gamma B →+o ℝ}
private theorem outside_ne (hx : OutsideCompletion B K x) (a : K) :
    x - algebraMap K L a ≠ 0 := by
  obtain ⟨t,ht,ha⟩ := hx
  intro e
  have l := ha a
  rw [e,value_zero,top_le_iff,value_eq_top_iff] at l
  exact ht l

private theorem outside_trans (hm : AlgebraicallyMaximal A) (hi : Immediate h)
    (hx : OutsideCompletion B K x) : Transcendental K x := by
  intro ha
  let := (IntermediateField.adjoin.powerBasis ha.isIntegral).finite
  obtain ⟨k,hk⟩ := immSub hi K⟮x⟯
  obtain ⟨a,ea⟩ := hm _ _ k (Algebra.IsAlgebraic.of_finite _ _) hk
    (⟨x,mem_adjoin_simple_self K x⟩ : K⟮x⟯)
  exact outside_ne hx a (sub_eq_zero.mpr (congrArg K⟮x⟯.val ea).symm)

private theorem improve (hi : Immediate h) (hx : OutsideCompletion B K x) (a : K) :
    ∃ b : K, value B (x - algebraMap K L a) < value B (x - algebraMap K L b) :=
  (immediate_approx h hi x (by
    rintro ⟨c,e⟩
    exact outside_ne hx c (sub_eq_zero.mpr e.symm))).1 a

private theorem clt (hr : StrictMono r) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    coord B r a < coord B r b ↔ value B a < value B b := by
  unfold coord
  rw [hr.lt_iff_lt]
  have na := mt (value_eq_top_iff B a).mp ha
  have nb := mt (value_eq_top_iff B b).mp hb
  generalize value B a = u at *
  generalize value B b = v at *
  lift u to Gamma B using na
  lift v to Gamma B using nb
  simp

private theorem cut_lub (hr : StrictMono r) (hx : OutsideCompletion B K x) :
    IsLUB (distances B r K x) (cutValue B r K x) := by
  refine isLUB_csSup (Set.range_nonempty _) ?_
  obtain ⟨t,ht,ha⟩ := hx
  refine ⟨coord B r t,?_⟩
  rintro _ ⟨a,rfl⟩
  exact le_of_not_gt fun l => (ha a).not_gt
    ((clt hr ht (outside_ne ⟨t,ht,ha⟩ a)).mp l)

private def Good (K : Type u) [Field K] [Algebra K L] (B : ValuationSubring L)
    (y z : L) := ∀ b : K, value B (y - algebraMap K L b) < value B (y-z)

private theorem good_of_above (hr : StrictMono r) (hy : OutsideCompletion B K y)
    {z : L} (hz : Above B r (y-z) (cutValue B r K y)) : Good K B y z := by
  intro b
  rcases hz with e|l
  · rw [e,value_zero,lt_top_iff_ne_top,Ne,value_eq_top_iff]
    exact outside_ne hy b
  by_cases e : y-z = 0
  · rw [e,value_zero,lt_top_iff_ne_top,Ne,value_eq_top_iff]
    exact outside_ne hy b
  exact (clt hr (outside_ne hy b) e).mp (((cut_lub hr hy).1
    (show coord B r (y - algebraMap K L b) ∈ distances B r K y from ⟨b,rfl⟩)).trans_lt l)


private theorem good_eq {z : L} (hz : Good K B y z) (a : K) :
    value B (y - algebraMap K L a) = value B (z - algebraMap K L a) := by
  have e := hz a
  rw [← sub_sub_sub_cancel_right y z (algebraMap K L a)] at e
  exact (eq_of_better e).symm

private theorem good_degree {f : K[X]} (hf : Good K B y (aeval x f)) :
    0 < f.natDegree := by
  by_contra! l
  have e := hf (f.coeff 0)
  conv at e => rhs; rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero l),aeval_C]
  exact e.false

private theorem data_exists (hm : AlgebraicallyMaximal A) (hi : Immediate h)
    (hx : OutsideCompletion B K x) {f : K[X]} (hf : Good K B y (aeval x f)) :
    ∃ i d, SlopeData B x f i d := by
  obtain ⟨i,ip,_,⟨a,ha⟩,_,⟨d,hd⟩,he⟩ :=
    taylor_slope h hm hi x (outside_trans hm hi hx) f (good_degree hf)
  obtain ⟨b,hb⟩ := he d hd
  refine ⟨i,d,ip,hd,?_⟩
  change ∀ᶠ c in near K B x, _
  have ev (s : K) : ∀ᶠ c in near K B x,
      value B (x - algebraMap K L s) < value B (x - algebraMap K L c) := ⟨s,fun _ l => l⟩
  filter_upwards [ev a,ev b] with c ca cb
  exact ⟨(ha c ca).1,(hb c cb).2⟩

private theorem cofinal (hm : AlgebraicallyMaximal A) (hi : Immediate h)
    (hx : OutsideCompletion B K x) {f : K[X]} (hf : Good K B y (aeval x f)) (b : K) :
    ∀ᶠ c in near K B x, value B (y - algebraMap K L b) <
      value B (y - algebraMap K L (f.eval c)) := by
  obtain ⟨_,_,_,_,hc,_⟩ := taylor_slope h hm hi x (outside_trans hm hi hx) f (good_degree hf)
  simp only [good_eq hf]
  exact hc b

private theorem d_ne {i : ℕ} {d : K} {f : K[X]} (hd : SlopeData B x f i d) : d ≠ 0 := by
  intro e
  have l := hd.2.1
  rw [e,map_zero,sub_zero] at l
  exact l.false

private theorem affine (hx : OutsideCompletion B K x) {f : K[X]}
    (hf : Good K B y (aeval x f)) {i : ℕ} {d : K} (hd : SlopeData B x f i d)
    (r : Gamma B →+o ℝ) :
    ∀ᶠ c in near K B x, coord B r (y - algebraMap K L (f.eval c)) =
      coord B r (algebraMap K L d) + i * coord B r (x - algebraMap K L c) := by
  have ev : ∀ᶠ c in near K B x, _ := hd.2.2
  filter_upwards [ev] with c hc
  unfold coord
  rw [good_eq hf,hc.1,taylorValue,← eq_of_better hd.2.1]
  have nd := mt (value_eq_top_iff B (algebraMap K L d)).mp
    (by simp [d_ne hd])
  have nc := mt (value_eq_top_iff B _).mp (outside_ne hx c)
  generalize value B (algebraMap K L d) = a at *
  generalize value B (x - algebraMap K L c) = b at *
  lift a to Gamma B using nd
  lift b to Gamma B using nc
  rw [← WithTop.coe_nsmul,← WithTop.coe_add]
  change r (a + i • b) = r a + i * r b
  rw [map_add,map_nsmul,nsmul_eq_mul]

private theorem tail_unique (hi : Immediate h) (hx : OutsideCompletion B K x)
    (hr : StrictMono r) {a b i j : ℝ}
    (he : ∀ᶠ c in near K B x, a + i * coord B r (x - algebraMap K L c) =
      b + j * coord B r (x - algebraMap K L c)) : i = j := by
  obtain ⟨s,hs⟩ := he
  obtain ⟨c,hc⟩ := improve hi hx s
  obtain ⟨d,hd⟩ := improve hi hx c
  have l := (clt hr (outside_ne hx c) (outside_ne hx d)).mpr hd
  apply mul_right_cancel₀ (sub_ne_zero.mpr l.ne)
  rw [mul_sub,mul_sub]
  simp only [Set.mem_ofPred_eq] at hs
  linarith only [hs c hc,hs d (hc.trans hd)]

private theorem higher_sub {a b : L} {v : WithTop (Gamma B)}
    (ha : v < value B a) (hb : v < value B b) : v < value B (a-b) := by
  rw [sub_eq_add_neg]
  apply lt_of_lt_of_le _ (value_add_ge B _ _)
  rw [value_neg]
  exact lt_min ha hb

private theorem poly_same (hm : AlgebraicallyMaximal A) (hi : Immediate h)
    (hx : OutsideCompletion B K x) (f : K[X]) :
    ∀ᶠ c in near K B x, value B (algebraMap K L (f.eval c)) = value B (aeval x f) := by
  by_cases hn : f = 0
  · simp [hn]
  have ev : ∀ᶠ c in near K B x, _ := close_polynomial h hm hi x (outside_trans hm hi hx) f hn
  exact ev.mono fun _ hc => hc.1


private theorem tail_witness (hi : Immediate h) (hx : OutsideCompletion B K x)
    {P : K → Prop} (he : ∀ᶠ c in near K B x, P c) : ∃ c, P c := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨c,hc⟩ := improve hi hx a
  exact ⟨c,ha c hc⟩

private theorem compare_data (hm : AlgebraicallyMaximal A) (hi : Immediate h)
    (hx : OutsideCompletion B K x) (hr : StrictMono r)
    {f g : K[X]} (hf : Good K B y (aeval x f)) (hg : Good K B y (aeval x g))
    {i j : ℕ} {d e : K} (hd : SlopeData B x f i d) (he : SlopeData B x g j e) :
    j = i ∧ value B (algebraMap K L e) = value B (algebraMap K L d) ∧
    value B (algebraMap K L d) < value B (algebraMap K L d - algebraMap K L e) := by
  have eq (b : K) : value B (y - algebraMap K L b) < value B (aeval x f - aeval x g) := by
    simpa using higher_sub (hg b) (hf b)
  have same := poly_same hm hi hx (f-g)
  simp only [eval_sub,map_sub] at same
  have vals : ∀ᶠ c in near K B x, value B (y - algebraMap K L (f.eval c)) =
      value B (y - algebraMap K L (g.eval c)) := by
    filter_upwards [same] with c hc
    symm
    apply eq_of_better
    rw [sub_sub_sub_cancel_left,← neg_sub (algebraMap K L (f.eval c)) (algebraMap K L (g.eval c)),value_neg,hc]
    exact eq _
  have ij : (j : ℝ) = i := by
    apply tail_unique hi hx hr (a := coord B r (algebraMap K L e))
      (b := coord B r (algebraMap K L d))
    filter_upwards [vals,affine hx hf hd r,affine hx hg he r] with c hc h1 h2
    rw [← h1,← h2]
    unfold coord
    rw [hc]
  have ji : j = i := by exact_mod_cast ij
  subst j
  have evd : ∀ᶠ c in near K B x, _ := hd.2.2
  have eve : ∀ᶠ c in near K B x, _ := he.2.2
  obtain ⟨c,hc,hs,h1,h2⟩ := tail_witness hi hx (vals.and (same.and (evd.and eve)))
  let v := value B (y - algebraMap K L (f.eval c))
  have l₁ : v = taylorValue B x f i c := (good_eq hf _).trans h1.1
  have l₂ : v = taylorValue B x g i c := hc.trans ((good_eq hg _).trans h2.1)
  have l₃ := higher_sub (l₂.trans_lt h2.2) (l₁.trans_lt h1.2)
  have l₄ := higher_sub l₃ (higher_sub (hs.symm ▸ eq (f.eval c) :
    v < value B (algebraMap K L (f.eval c) - algebraMap K L (g.eval c))) (eq (f.eval c)))
  have l : v < value B ((algebraMap K L d - algebraMap K L e) *
      (x - algebraMap K L c)^i) := by
    convert l₄ using 2
    ring
  rw [l₁,taylorValue,← eq_of_better hd.2.1,value_mul,val_pow,
    add_lt_add_iff_left_of_ne_top (finite_mult (finite_gamma (outside_trans hm hi hx) c) i)] at l
  exact ⟨rfl,eq_of_better l,l⟩

private theorem change_d {f : K[X]} {i : ℕ} {d e : K} (he : SlopeData B x f i e)
    (hx : Transcendental K x)
    (eq : value B (algebraMap K L e) = value B (algebraMap K L d))
    (l : value B (algebraMap K L d) < value B (algebraMap K L d - algebraMap K L e)) :
    SlopeData B x f i d := by
  have lt := ((eq_of_better he.2.1).symm.trans eq).trans_lt l
  refine ⟨he.1,?_,?_⟩
  · simpa using higher_sub he.2.1 lt
  have ev : ∀ᶠ c in near K B x, _ := he.2.2
  change ∀ᶠ c in near K B x, _
  filter_upwards [ev] with c hc
  refine ⟨hc.1,?_⟩
  have ht : taylorValue B x f i c < value B ((algebraMap K L d - algebraMap K L e) *
      (x - algebraMap K L c)^i) := by
    rw [taylorValue,value_mul,val_pow,add_lt_add_iff_left_of_ne_top (finite_mult (finite_gamma hx c) i)]
    exact lt
  convert higher_sub hc.2 ht using 2
  ring


private theorem cut_formula (hm : AlgebraicallyMaximal A) (hi : Immediate h)
    (hx : OutsideCompletion B K x) (hy : OutsideCompletion B K y) (hr : StrictMono r)
    {f : K[X]} (hf : Good K B y (aeval x f)) {i : ℕ} {d : K} (hd : SlopeData B x f i d) :
    cutValue B r K y = coord B r (algebraMap K L d) + i * cutValue B r K x := by
  have lx := cut_lub hr hx
  have ly := cut_lub hr hy
  have ev := affine hx hf hd r
  have ip : 0 < (i : ℝ) := by exact_mod_cast hd.1
  apply le_antisymm
  · apply ly.2
    rintro _ ⟨b,rfl⟩
    obtain ⟨c,hc,eq⟩ := tail_witness hi hx ((cofinal hm hi hx hf b).and ev)
    apply le_trans ((clt hr (outside_ne hy b) (outside_ne hy (f.eval c))).mpr hc).le
    rw [eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (lx.1 ⟨c,rfl⟩) ip.le)
  · rw [add_comm,← le_sub_iff_add_le,mul_comm,← le_div_iff₀ ip]
    apply lx.2
    rintro _ ⟨a,rfl⟩
    have ea : ∀ᶠ c in near K B x, value B (x - algebraMap K L a) <
        value B (x - algebraMap K L c) := ⟨a,fun _ l => l⟩
    obtain ⟨c,hc,eq⟩ := tail_witness hi hx (ea.and ev)
    apply le_trans ((clt hr (outside_ne hx a) (outside_ne hx c)).mpr hc).le
    rw [le_div_iff₀ ip,mul_comm,le_sub_iff_add_le,add_comm,← eq]
    exact ly.1 ⟨f.eval c,rfl⟩

private theorem above_exists (hi : Immediate h) (ha : IsRankOne (Gamma A))
    (hx : GeneratedHensel B K x) (hy : OutsideCompletion B K y) (hr : StrictMono r) :
    ∃ f : K[X], Above B r (y - aeval x f) (cutValue B r K y) := by
  obtain ⟨t,ht,hb⟩ := hy
  obtain ⟨f,hf⟩ := polynomial_density h hi ha x hx y t ht
  refine ⟨f,?_⟩
  by_cases e : y - aeval x f = 0
  · exact Or.inl e
  right
  apply lt_of_le_of_lt _ ((clt hr ht e).mpr hf)
  apply (cut_lub hr (show OutsideCompletion B K y from ⟨t,ht,hb⟩)).2
  rintro _ ⟨b,rfl⟩
  exact le_of_not_gt fun l => (hb b).not_gt
    ((clt hr ht (outside_ne ⟨t,ht,hb⟩ b)).mp l)

private theorem fine_approx (hi : Immediate h) (ha : IsRankOne (Gamma A))
    (hx : GeneratedHensel B K x) (hy : OutsideCompletion B K y) (g : K[X])
    (t : L) (ht : t ≠ 0) :
    ∃ f : K[X], Good K B y (aeval x f) ∧
      value B t < value B (aeval y g - aeval (aeval x f) g) := by
  let V : _root_.Valued L B.ValueGroup := Valued.mk' B.valuation
  obtain ⟨s,hs,hb⟩ := hy
  have ball (a z : L) (hn : z ≠ 0) :
      ∀ᶠ b in 𝓝 a, value B z < value B (a-b) := by
    have nz : V.v.restrict z ≠ 0 := by simp [hn]
    apply Valued.mem_nhds.mpr
    refine ⟨Units.mk0 _ nz,fun b he => ?_⟩
    change value B z < value B (a-b)
    rw [← neg_sub b a,value_neg,val_lt]
    exact V.v.restrict_lt_iff.mp he
  have ct : Continuous (fun b : L => aeval b g) := by
    simp only [← eval_map_algebraMap]
    exact Polynomial.continuous _
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp ((ball y s hs).and
    ((ct.tendsto y).eventually (ball (aeval y g) t ht)))
  obtain ⟨u,hu⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
    (V.v : L →*₀ B.ValueGroup) γ.val
  change V.v.restrict u = γ.val at hu
  have nu : u ≠ 0 := by
    intro e
    exact γ.ne_zero (by rw [← hu,e,map_zero])
  obtain ⟨f,hf⟩ := polynomial_density h hi ha x hx y u nu
  have l : V.v.restrict (aeval x f - y) < γ.val := by
    rw [← hu,V.v.restrict_lt_iff]
    rw [← neg_sub (aeval x f) y,value_neg,val_lt] at hf
    exact hf
  obtain ⟨l₁,l₂⟩ := hγ (a := aeval x f) l
  exact ⟨f,fun b => (hb b).trans_lt l₁,l₂⟩

private theorem necessary (hm : AlgebraicallyMaximal A) (hi : Immediate h)
    (ha : IsRankOne (Gamma A)) (hr : StrictMono r)
    (hx : OutsideCompletion B K x) (hy : OutsideCompletion B K y)
    (gx : GeneratedHensel B K x) (gy : GeneratedHensel B K y)
    {p : K[X]} (hp : Good K B y (aeval x p)) {i : ℕ} {d : K} (hd : SlopeData B x p i d) :
    i = 1 := by
  obtain ⟨g,hg'⟩ := above_exists hi ha gy hx hr
  have hg := good_of_above hr hx hg'
  obtain ⟨j,e,he⟩ := data_exists hm hi hy hg
  obtain ⟨t,ht,hb⟩ := show OutsideCompletion B K x from hx
  obtain ⟨f,hf,hfg⟩ := fine_approx hi ha gx hy g t ht
  obtain ⟨k,a,ha'⟩ := data_exists hm hi hx hf
  obtain ⟨rfl,_,_⟩ := compare_data hm hi hx hr hf hp ha' hd
  have comp : Good K B x (aeval x (g.comp f)) := by
    rw [aeval_comp]
    intro b
    rw [← sub_add_sub_cancel x (aeval y g) (aeval (aeval x f) g)]
    exact (lt_min (hg b) ((hb b).trans_lt hfg)).trans_le (value_add_ge B _ _)
  have fix : ∀ᶠ c in near K B x, value B (x - algebraMap K L c) =
      value B (x - algebraMap K L (g.eval (f.eval c))) := by
    have ev := poly_same hm hi hx (X - g.comp f)
    simp only [eval_sub,eval_X,eval_comp,map_sub,aeval_X] at ev
    filter_upwards [ev] with c hc
    symm
    apply eq_of_better
    rw [sub_sub_sub_cancel_left,← neg_sub (algebraMap K L c) (algebraMap K L (g.eval (f.eval c))),value_neg,hc]
    exact comp c
  have rev : ∀ᶠ c in near K B x, coord B r (x - algebraMap K L (g.eval (f.eval c))) =
      coord B r (algebraMap K L e) + j * coord B r (y - algebraMap K L (f.eval c)) := by
    obtain ⟨b,hh⟩ := affine hy hg he r
    exact (cofinal hm hi hx hf b).mono fun c hc => hh _ hc
  have mult : (1 : ℝ) = j * (i : ℝ) := by
    apply tail_unique hi hx hr (a := 0)
      (b := coord B r (algebraMap K L e) + j * coord B r (algebraMap K L a))
    filter_upwards [fix,rev,affine hx hf ha' r] with c h1 h2 h3
    have eq : coord B r (x - algebraMap K L c) =
        coord B r (x - algebraMap K L (g.eval (f.eval c))) := by
      unfold coord
      rw [h1]
    rw [h3,← eq] at h2
    rw [zero_add,one_mul]
    exact h2.trans (by ring)
  have m : 1 = j*i := by exact_mod_cast mult
  exact Nat.eq_one_of_dvd_one ⟨j,m.trans (mul_comm _ _)⟩

theorem approximation_slope : Laws.approximation_slope.{u} := by
  intro K L _ _ _ A B h hm hi ha r hr x gx hx y hy
  obtain ⟨p,hp'⟩ := above_exists hi ha gx hy hr
  have hp := good_of_above hr hy hp'
  obtain ⟨i,d,hd⟩ := data_exists hm hi hx hp
  refine ⟨cut_lub hr hx,cut_lub hr hy,i,d,hd.1,d_ne hd,cut_formula hm hi hx hy hr hp hd,
    fun gy => necessary hm hi ha hr hx hy gx gy hp hd,⟨p,hp'⟩,?_⟩
  intro f hf'
  have hf := good_of_above hr hy hf'
  obtain ⟨j,e,he⟩ := data_exists hm hi hx hf
  obtain ⟨rfl,eq,l⟩ := compare_data hm hi hx hr hp hf hd he
  have hfd := change_d he (outside_trans hm hi hx) eq l
  refine ⟨good_degree hf,hfd,?_,cofinal hm hi hx hf,fun _ _ hg =>
    compare_data hm hi hx hr hp hf hd hg⟩
  exact (affine hx hf hfd r).mono fun c hc => ⟨good_eq hf _,hc⟩

end JointFoundations.FND03.Valued
