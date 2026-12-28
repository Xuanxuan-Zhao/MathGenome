import Mathlib.Analysis.SpecificLimits.Basic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.SmallSimplices
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Rows
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.FiniteTest
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.SingularKan
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open CategoryTheory SSet MonoidalCategory Convexity
open scoped Simplicial
open Specs.JointFoundations.FND08.Rows Specs.JointFoundations.FND08.HornStages
noncomputable section
namespace JointFoundations.FND08
universe u
abbrev smallSimplices := Specs.JointFoundations.FND08.smallSimplices.{u}
namespace SmallProof
set_option maxHeartbeats 800000
abbrev V (a : SimplexCategory) := Fin (a.len+1)
abbrev D (a : SimplexCategory) := StdSimplex ℝ (V a)

variable {a b : SimplexCategory}
def avg (w : D a) (g : V a → ℝ) := ∑ i, w.weights i * g i

lemma avg_map (w : D a) (f : V a → V b) (g : V b → ℝ) :
    avg (w.map f) g = avg w (fun i => g (f i)) := by
  have e := Finsupp.sum_mapDomain_index (f := f) (s := w.weights)
    (h := fun j z => z * g j) (by simp) (by simp [add_mul])
  simpa [avg, Finsupp.sum_fintype] using e

lemma avg_coord (w : D a) (k : V a) :
    avg w (fun i => if i = k then 1 else 0) = w.weights k := by simp [avg]

lemma avg_ext {w z : D a} (h : ∀ g, avg w g = avg z g) : w = z := by
  ext k
  rw [← avg_coord w, ← avg_coord z, h]

variable (r : ℕ) [NeZero r]
def endRow : Fin r := ⟨r-1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩
def coeff (e : Fin 2) (h : Fin r) : ℝ :=
  if e = 0 then 1 / r else if h = endRow r then 1 else 0

lemma total (e : Fin 2) : ∑ h, coeff r e h = 1 := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  by_cases he : e = 0 <;> simp [coeff,he,hr]

/- Each column uses its own interval vertex. At zero its mass is spread
   uniformly, at one it all goes to the last row. This alternative to a
   common time parameter commutes with merging columns along a simplex map. -/
def mix (e : V a → Fin 2) (w : D a) : D (ord r a) :=
  let q (z : Fin r × V a) := w.weights z.2 * coeff r (e z.2) z.1
  { weights := Finsupp.equivFunOnFinite.symm (q ∘ (index r a).symm)
    nonneg := by
      intro j
      change 0 ≤ q ((index r a).symm j)
      apply mul_nonneg (w.nonneg _)
      unfold coeff
      split_ifs <;> positivity
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      change ∑ j, q ((index r a).symm j) = 1
      rw [← Equiv.sum_comp (index r a)]
      simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,q]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum,total] }

@[simp] lemma mix_apply (e : V a → Fin 2) (w : D a) (h : Fin r) (i : V a) :
    (mix r e w).weights (index r a (h,i)) = w.weights i * coeff r (e i) h := by
  simp [mix]

lemma avg_mix (e : V a → Fin 2) (w : D a) (g : V (ord r a) → ℝ) :
    avg (mix r e w) g = avg w (fun i => ∑ h, coeff r (e i) h * g (index r a (h,i))) := by
  unfold avg
  rw [← Equiv.sum_comp (index r a), Fintype.sum_prod_type, Finset.sum_comm]
  simp [Finset.mul_sum,mul_assoc]

lemma natural (f : a ⟶ b) (e : V b → Fin 2) (w : D a) :
    mix r e (w.map f.toOrderHom) =
      (mix r (e ∘ f.toOrderHom) w).map (repeatMap r f).toOrderHom := by
  apply avg_ext
  intro g
  rw [avg_mix,avg_map,avg_map,avg_mix]
  simp

lemma finish (w : D a) :
    mix r (fun _ => 1) w = w.map ((last r).app a).toOrderHom := by
  apply avg_ext
  intro g
  erw [avg_mix,avg_map]
  simp [coeff,ite_mul]
  rfl

def mixMap (e : V a → Fin 2) : C(D a,D (ord r a)) :=
  ⟨mix r e,by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    apply continuous_pi
    intro j
    obtain ⟨⟨h,i⟩,rfl⟩ := (index r a).surjective j
    simp only [Function.comp_apply,mix_apply]
    exact (SingularHorn.coord i).mul continuous_const⟩

def cut (k : ℕ) (i : V a) : ℝ := if i.val < k then 1 else 0

/- Only one row can cross the cutoff. Every other row contributes
   the same mass for both choices of barycentric coordinates. -/
lemma cumulative (f : ord r a ⟶ b) (w z : D a) (k : ℕ) :
    |avg ((mix r (fun _ => 0) w).map f.toOrderHom) (cut k) -
     avg ((mix r (fun _ => 0) z).map f.toOrderHom) (cut k)| ≤ 1 / r := by
  let p (h : Fin r) (i : V a) := (f.toOrderHom (index r a (h,i))).val < k
  let q (h : Fin r) (u : D a) := avg u (fun i => if p h i then 1 else 0)
  have eq (u : D a) : avg ((mix r (fun _ => 0) u).map f.toOrderHom) (cut k) =
      (1 / (r : ℝ)) * ∑ h, q h u := by
    rw [avg_map,avg_mix]
    simp only [avg,coeff,ite_true,Finset.mul_sum,q,p,cut]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eq,eq,← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / r)]
  suffices |∑ h, q h w - ∑ h, q h z| ≤ 1 by
    exact mul_le_of_le_one_right (by positivity) this
  rw [← Finset.sum_sub_distrib]
  have zero (h : Fin r) (hh : ¬ (∃ i, p h i) ∨ ¬ (∃ i, ¬ p h i)) :
      q h w - q h z = 0 := by
    rcases hh with hn|hn <;> push Not at hn <;> simp [q,avg,hn]
  by_cases ex : ∃ h, (∃ i, p h i) ∧ ∃ i, ¬ p h i
  · obtain ⟨h,⟨i,hi⟩,j,hj⟩ := ex
    rw [Finset.sum_eq_single_of_mem h (Finset.mem_univ _) (by
      intro l _ hl
      apply zero
      rcases lt_or_gt_of_ne hl with e|e
      · right
        rintro ⟨s,hs⟩
        exact hs (lt_of_le_of_lt (f.toOrderHom.monotone
          ((index_le r a l h s i).2 (.inl e))) hi)
      · left
        rintro ⟨s,hs⟩
        exact hj (lt_of_le_of_lt (f.toOrderHom.monotone
          ((index_le r a h l j s).2 (.inl e))) hs))]
    have bounds (u : D a) : 0 ≤ q h u ∧ q h u ≤ 1 := by
      constructor
      · exact Finset.sum_nonneg fun i _ => mul_nonneg (u.nonneg _) (by dsimp only; split <;> simp)
      · rw [← u.total_of_fintype]
        exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (u.nonneg _) (by dsimp only; split <;> simp)
    rw [abs_le]
    constructor <;> linarith [bounds w,bounds z]
  · rw [Finset.sum_eq_zero (fun h _ => zero h (not_and_or.mp (fun e => ex ⟨h,e⟩)))]
    simp

lemma diameter (f : ord r a ⟶ b) (w z : D a) (i : V b) :
    |((mix r (fun _ => 0) w).map f.toOrderHom).weights i -
     ((mix r (fun _ => 0) z).map f.toOrderHom).weights i| ≤ 2 / r := by
  have eq (u : D b) : u.weights i = avg u (cut (i.val+1)) - avg u (cut i.val) := by
    rw [← avg_coord u]
    unfold avg
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold cut
    dsimp only
    rcases lt_trichotomy j.val i.val with e|e|e
    · simp [e,Nat.lt_succ_of_lt e,show j ≠ i from fun h => e.ne (congrArg Fin.val h)]
    · have : j = i := Fin.ext e
      simp [this]
    · simp [show ¬j.val < i.val+1 by omega,not_lt.mpr e.le,show j ≠ i from fun h => e.ne' (congrArg Fin.val h)]
  rw [eq,eq,abs_le]
  have h := abs_le.mp (cumulative r f w z i.val)
  have g := abs_le.mp (cumulative r f w z (i.val+1))
  rw [show (2:ℝ) / r = 1 / r + 1 / r by ring]
  constructor <;> linarith

open Filter
variable {T : TopCat.{u}} {U : Set (Set T)}

lemma mesh (ho : ∀ W ∈ U, IsOpen W) (hc : ∀ x : T, ∃ W ∈ U, x ∈ W)
    (g : C(D b,T)) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (a : SimplexCategory) (f : ord n a ⟶ b),
      ∃ W ∈ U, ∀ w : D a, g ((mix n (fun _ => 0) w).map f.toOrderHom) ∈ W := by
  let : PseudoMetricSpace (D b) :=
    (PseudoMetricSpace.induced (fun w : D b => (w.weights : V b → ℝ)) inferInstance).replaceTopology
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ (V b)).eq_induced
  obtain ⟨δ,hδ,H⟩ := lebesgue_number_lemma_of_metric (c := fun W : U => g ⁻¹' W.val)
    isCompact_univ (fun W => (ho W.val W.prop).preimage g.continuous) (by
      intro x _
      obtain ⟨W,hW,hx⟩ := hc (g x)
      exact Set.mem_iUnion.mpr ⟨⟨W,hW⟩,hx⟩)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).eventually
    (gt_mem_nhds hδ)] with n hn
  intro _ a f
  let z : D a := .single 0
  obtain ⟨W,hW⟩ := H ((mix n (fun _ => 0) z).map f.toOrderHom) (Set.mem_univ _)
  refine ⟨W,W.prop,fun w => hW (Metric.mem_ball.mpr ?_)⟩
  change dist (fun i => ((mix n (fun _ => 0) w).map f.toOrderHom).weights i)
    (fun i => ((mix n (fun _ => 0) z).map f.toOrderHom).weights i) < δ
  apply (dist_pi_lt_iff hδ).2
  intro i
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (diameter n f w z i) hn

variable {X Y : SSet.{u}}

def H (t : X ⟶ Singular.obj T) : (subdivision r).obj X ⊗ Δ[1] ⟶ Singular.obj T where
  app n := ↾fun x => (T.toSSetObjEquiv n).symm
    ((T.toSSetObjEquiv (Opposite.op (ord r n.unop)) (t.app _ x.1)).comp
      (mixMap r (stdSimplex.asOrderHom x.2)))
  naturality m n f := by
    ext x
    apply (T.toSSetObjEquiv n).injective
    ext w
    let g := (repeatMap r f.unop).op
    change T.toSSetObjEquiv _ (t.app _ (X.map g x.1))
      (mix r (stdSimplex.asOrderHom x.2 ∘ f.unop.toOrderHom) w) =
      T.toSSetObjEquiv _ (t.app _ x.1) (mix r (stdSimplex.asOrderHom x.2) (w.map f.unop.toOrderHom))
    erw [NatTrans.naturality_apply, natural]
    rfl

lemma H_end (t : X ⟶ Singular.obj T) :
    ι₁ ≫ H r t = (lastRow r).app X ≫ t := by
  ext n x
  apply (T.toSSetObjEquiv n).injective
  ext w
  change T.toSSetObjEquiv _ (t.app _ x) (mix r (fun _ => 1) w) =
    T.toSSetObjEquiv _ (t.app _ (X.map ((last r).app n.unop).op x)) w
  erw [finish, NatTrans.naturality_apply]
  rfl

lemma H_side (j : Y ⟶ X) (s : Y ⟶ (smallSimplices T U).toSSet)
    (t : X ⟶ Singular.obj T) (e : s ≫ (smallSimplices T U).ι = j ≫ t) :
    Subcomplex.range (((subdivision r).map j) ▷ Δ[1] ≫ H r t) ≤ smallSimplices T U := by
  intro n y hy
  obtain ⟨x,rfl⟩ := hy
  let m := Opposite.op (ord r n.unop)
  obtain ⟨W,hW,h⟩ := (s.app m x.1).prop
  refine ⟨W,hW,fun w => ?_⟩
  change T.toSSetObjEquiv m ((j ≫ t).app m x.1) (mix r (stdSimplex.asOrderHom x.2) w) ∈ W
  rw [← e]
  exact h _

/- Eventuality over the finite type X.N includes the empty case. -/
lemma small [X.Finite] (ho : ∀ W ∈ U, IsOpen W) (hc : ∀ x : T, ∃ W ∈ U, x ∈ W)
    (t : X ⟶ Singular.obj T) :
    ∃ n : ℕ, ∃ _ : NeZero n, Subcomplex.range (ι₀ ≫ H n t) ≤ smallSimplices T U := by
  have ev := eventually_all.mpr (fun y : X.N =>
    mesh (b := ⦋y.dim⦌) ho hc (T.toSSetObjEquiv _ (t.app _ y.simplex)))
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and ev).exists
  let : NeZero n := ⟨hn.ne'⟩
  refine ⟨n,inferInstance,?_⟩
  intro l y hy
  obtain ⟨x,rfl⟩ := hy
  obtain ⟨m,f,_,z,hx⟩ := X.exists_nonDegenerate (n := (ord n l.unop).len) x
  obtain ⟨W,hW,hw⟩ := h (.mk z.val z.prop) l.unop f
  refine ⟨W,hW,fun w => ?_⟩
  change T.toSSetObjEquiv _ (t.app _ x) (mix n (fun _ => 0) w) ∈ W
  erw [hx,NatTrans.naturality_apply]
  exact hw w

open CartesianMonoidalCategory

lemma relative {B E : SSet.{u}} (A : B.Subcomplex) (p : E ⟶ B)
    (hp : IsKanFibration p) (i : A.toSSet ⟶ E) (fac : i ≫ p = A.ι)
    (j : Y ⟶ X) [Mono j] (L : X ⊗ Δ[1] ⟶ B)
    (h0 : Subcomplex.range (ι₀ ≫ L) ≤ A)
    (hs : Subcomplex.range (j ▷ Δ[1] ≫ L) ≤ A)
    (s : Y ⟶ A.toSSet) (he : j ≫ ι₁ ≫ L = s ≫ A.ι) :
    ∃ g : X ⟶ E, j ≫ g = s ≫ i ∧ g ≫ p = ι₁ ≫ L := by
  let d := stdSimplex.δ.{u} (1 : Fin 2)
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j d
  let l := fst X Δ[0] ≫ Subcomplex.lift _ h0
  let k := Subcomplex.lift _ hs
  have el : l ≫ A.ι = P.inl ≫ P.ι ≫ L := by
    rw [← Category.assoc,P.inl_ι]
    have e : fst X Δ[0] ≫ ι₀ = X ◁ d := by
      apply CartesianMonoidalCategory.hom_ext
      · rfl
      · ext n x
        apply stdSimplex.ext
        intro v
        have h : stdSimplex.asOrderHom x.2 v = 0 := Fin.eq_zero _
        change (0 : Fin 2) = (SimplexCategory.δ (1 : Fin 2)).toOrderHom (stdSimplex.asOrderHom x.2 v)
        rw [h]
        rfl
    unfold l
    rw [Category.assoc,Subcomplex.lift_ι,← Category.assoc,e]
    rfl
  have ek : k ≫ A.ι = P.inr ≫ P.ι ≫ L := by
    rw [← Category.assoc,P.inr_ι]
    rfl
  have w : (curriedTensor SSet |>.map j).app Δ[0] ≫ l =
      ((curriedTensor SSet).obj Y).map d ≫ k := by
    apply (cancel_mono A.ι).mp
    rw [Category.assoc,el,Category.assoc,ek,← Category.assoc,P.isPushout.w,Category.assoc]
  let a := P.isPushout.desc l k w
  have ea : a ≫ A.ι = P.ι ≫ L := by
    apply P.isPushout.hom_ext
    · rw [← Category.assoc,P.isPushout.inl_desc]
      exact el
    · rw [← Category.assoc,P.isPushout.inr_desc]
      exact ek
  have sq : CommSq (a ≫ i) P.ι p L := ⟨by rw [Category.assoc,fac,ea]⟩
  have hl : HasLiftingProperty P.ι p := kanHomotopyExtension j p hp 1 P
  have hk : j ▷ Δ[1] ≫ sq.lift = k ≫ i := by
    change ( (curriedTensor SSet).map j).app Δ[1] ≫ sq.lift = _
    rw [← P.inr_ι,Category.assoc,sq.fac_left,← Category.assoc,P.isPushout.inr_desc]
  have es : ι₁ ≫ k = s := by
    apply (cancel_mono A.ι).mp
    rw [Category.assoc,ek,← Category.assoc P.inr,P.inr_ι]
    exact (ι₁_comp_assoc j L).trans he
  refine ⟨ι₁ ≫ sq.lift,?_,?_⟩
  · rw [← ι₁_comp_assoc,hk,← Category.assoc,es]
  · rw [Category.assoc,sq.fac_right]


end SmallProof

open SmallProof
set_option maxHeartbeats 800000 in
theorem smallSimplicesKanTest : Specs.JointFoundations.FND08.smallSimplicesKanTestType.{u} := by
  intro T U ho hc
  let A := smallSimplices T U
  have hb := singularKan T
  obtain ⟨_,⟨p,fac,_,hp⟩,hz,_⟩ := hornStages A.ι hb
  suffices test : ∀ {C D : SSet.{u}} [C.Finite] [D.Finite] (j : C ⟶ D) [Mono j]
      (s : C ⟶ A.toSSet) (t : D ⟶ Singular.obj T), s ≫ A.ι = j ≫ t →
      ∃ g : D ⟶ Z A.ι, j ≫ g = s ≫ i A.ι ∧ g ≫ p = t from
    (finiteTest A.ι p fac hp test).2.2
  intro C D _ _ j _ s t e
  obtain ⟨r,hr,h⟩ := small ho hc t
  have mj : Mono ((subdivision r).map j) := by
    apply (NatTrans.mono_iff_mono_app _).2
    intro n
    exact (NatTrans.mono_iff_mono_app j).1 inferInstance ((ordinalFunctor r).op.obj n)
  have w : (lastRow r).app C ≫ j = (subdivision r).map j ≫ (lastRow r).app D :=
    ((lastRow r).naturality j).symm
  apply changeOfPair j ((subdivision r).map j) ((lastRow r).app C) ((lastRow r).app D)
    p (s ≫ i A.ι) t w (lastRowKanTest r C) (lastRowKanTest r D) hp
    (by rw [Category.assoc,fac,e])
  obtain ⟨g,hg,eg⟩ := relative A p hp (i A.ι) fac ((subdivision r).map j)
    (H r t) h (H_side r j s t e) ((lastRow r).app C ≫ s) (by
      rw [H_end,← Category.assoc,← w,Category.assoc,Category.assoc,e])
  exact ⟨g,by rw [hg,Category.assoc],eg.trans (H_end r t)⟩

end JointFoundations.FND08
