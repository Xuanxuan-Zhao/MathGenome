import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRealizePrism
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HRealize
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

noncomputable section
open CategoryTheory MonoidalCategory P202.Cellular Set Topology Convexity Opposite
open scoped Simplicial
universe u
namespace JointTopology.Realization
namespace Prism
open P202.Topology.DeltaSupport
variable {m n k : ℕ} {X : SSet.{u}}
abbrev D := StandardSimplex
abbrev V (n : ℕ) := Fin (n+1)
abbrev A (m n : ℕ) := ⦋m⦌ ⟶ ⦋n⦌

abbrev J (n : ℕ) := StdSimplex ℝ (V n × Fin 2)
def joint (a : A m n) (b : A m 1) (s : D m) : J n :=
  s.map fun i => (a i, b i)

lemma row (w : J n) (i : V n) :
    (w.map Prod.fst).weights i = w.weights (i,0) + w.weights (i,1) := by
  change w.weights.mapDomain Prod.fst i = _
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, Finsupp.single_apply]

lemma col (w : J n) :
    (w.map Prod.snd).weights 0 = ∑ i, w.weights (i,0) := by
  change w.weights.mapDomain Prod.snd 0 = _
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  simp [Finsupp.single_apply]

def Ordered (w : J n) : Prop :=
  ∀ i j, 0 < w.weights (i,0) → 0 < w.weights (j,1) → i ≤ j

lemma inRange {α β : Type} (s : StdSimplex ℝ α) (f : α → β) (y : β)
    (h : 0 < (s.map f).weights y) : y ∈ range f := by
  by_contra hn
  exact h.ne' ((StdSimplex.mem_range_map_iff f _).mp ⟨s,rfl⟩ y hn)

lemma ordered (a : A m n) (b : A m 1) (s : D m) : Ordered (joint a b s) := by
  intro i j hi hj
  obtain ⟨p,hp⟩ := inRange s (fun l => (a l,b l)) _ hi
  obtain ⟨q,hq⟩ := inRange s (fun l => (a l,b l)) _ hj
  obtain ⟨rfl,ep⟩ := Prod.mk.inj hp
  obtain ⟨rfl,eqb⟩ := Prod.mk.inj hq
  apply a.toOrderHom.monotone
  by_contra! h
  have hh : b q ≤ b p := b.toOrderHom.monotone h.le
  rw [ep,eqb] at hh
  exact (by decide : ¬(1 : Fin 2) ≤ 0) hh

/- Two different allocations with the same margins would move bottom mass
   in opposite directions in two rows. Ordering would force both row indices
   to precede each other. -/
lemma unique {w z : J n} (hw : Ordered w) (hz : Ordered z)
    (ha : w.map Prod.fst = z.map Prod.fst) (hb : w.map Prod.snd = z.map Prod.snd) :
    w = z := by
  have hr (i : V n) := (row w i).symm.trans ((congrArg (fun t : D n => t.weights i) ha).trans (row z i))
  have hc := (col w).symm.trans ((congrArg (fun t : D 1 => t.weights 0) hb).trans (col z))
  have hle (i : V n) : w.weights (i,0) ≤ z.weights (i,0) := by
    by_contra! h
    have h' (j : V n) : z.weights (j,0) ≤ w.weights (j,0) := by
      by_contra! e
      have aux {a b c d : ℝ} (p : a + b = c + d) (q : a < c) (r : 0 ≤ d) : 0 < b := by linarith
      have hij := hw i j ((z.nonneg _).trans_lt h) (aux (hr j) e (z.nonneg _))
      have hji := hz j i ((w.nonneg _).trans_lt e) (aux (hr i).symm h (w.nonneg _))
      rw [le_antisymm hij hji] at h
      exact h.asymm e
    exact hc.symm.not_lt (Finset.sum_lt_sum (fun j _ => h' j) ⟨i,Finset.mem_univ _,h⟩)
  have he (i : V n) : w.weights (i,0) = z.weights (i,0) :=
    (hle i).eq_or_lt.resolve_right fun h =>
      hc.not_lt (Finset.sum_lt_sum (fun j _ => hle j) ⟨i,Finset.mem_univ _,h⟩)
  ext ⟨i,j⟩
  fin_cases j
  · exact he i
  · exact add_left_cancel ((congrArg (· + w.weights (i,1)) (he i).symm).trans (hr i))


def cut (n r : ℕ) : A n 1 :=
  SimplexCategory.mkHom ⟨fun j => if j.val < r then 0 else 1, by
    intro i j h
    dsimp only
    split <;> split <;> first | decide | omega⟩

def time (b : A m 1) (s : D m) := StdSimplex.homeomorphI (s.map b)
def step (i : V n) := cut (n+1) (i.val+1)

lemma bracket (t : D n) (u : unitInterval) :
    ∃ i : V n, time (cut n (i.val+1)) t ≤ u ∧ u ≤ time (cut n i.val) t := by
  by_contra! h
  have hh : ∀ j : V (n+1), u ≤ time (cut n j.val) t := by
    intro j
    induction j using Fin.induction with
    | zero =>
      have e : ⇑(cut n 0) = fun _ => (1 : Fin 2) := by
        ext1 l
        change (if l.val < 0 then (0 : Fin 2) else 1) = _
        simp
      change u ≤ StdSimplex.homeomorphI (t.map (cut n 0))
      rw [e, StdSimplex.map_const, StdSimplex.homeomorphI_single_one]
      exact unitInterval.le_one _
    | succ i ih =>
      exact le_of_not_gt fun e => (h i e.le).not_ge ih
  have e : ⇑(cut n (n+1)) = fun _ => (0 : Fin 2) := by
    ext1 l
    exact ite_eq_left l.isLt
  have z : time (cut n (n+1)) t ≤ u := by
    unfold time
    rw [e, StdSimplex.map_const, StdSimplex.homeomorphI_single_zero]
    exact unitInterval.nonneg _
  exact (h (Fin.last n) z).not_ge (hh (Fin.last n).castSucc)

open SimplexCategory in
lemma sectionTime (i : V n) (j : V (n+1)) (hj : j = i.castSucc ∨ j = i.succ) (t : D n) :
    time (step i) (t.map (δ j)) = time (cut n j.val) t := by
  unfold time
  rw [StdSimplex.map_map]
  congr 2
  ext1 l
  change Fin (n+1) at l
  change (if (j.succAbove l).val < i.val+1 then (0 : Fin 2) else 1) =
    if l.val < j.val then 0 else 1
  have bound : i.val ≤ j.val ∧ j.val ≤ i.val+1 := by
    rcases hj with rfl | rfl <;> simp
  by_cases h : l.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    change l.val < j.val at h
    rw [Fin.val_castSucc]
    split <;> first | rfl | omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    change ¬l.val < j.val at h
    rw [Fin.val_succ]
    split <;> first | rfl | omega

/- The simplex indexed by i visits the bottom vertices through i, then
   the top vertices starting at i. Its two sections omit one copy of i. -/
def param (n : ℕ) (p : Σ _ : V n, D (n+1)) : unitInterval × D n :=
  (time (step p.1) p.2, p.2.map (SimplexCategory.σ p.1))

open SimplexCategory in
/- Interpolate between the two sections at fixed base point. The cuts
   bracket the requested height, so the intermediate value theorem applies. -/
lemma onto (n : ℕ) : Function.Surjective (param n) := by
  rintro ⟨u,t⟩
  obtain ⟨i,h₀,h₁⟩ := bracket t u
  let x := t.map (δ i.succ)
  let y := t.map (δ i.castSucc)
  let s := fun v : unitInterval => convexCombPair (R := ℝ) (unitInterval.symm v) v
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) x y
  have hc : Continuous (fun v => time (step i) (s v)) :=
    StdSimplex.homeomorphI.continuous.comp ((StdSimplex.continuous_map ℝ _).comp
      (StdSimplex.continuous_convexCombPair x y))
  have he : u ∈ Icc (time (step i) (s 0)) (time (step i) (s 1)) := by
    rw [show s 0 = x by simp [s], show s 1 = y by simp [s],
      sectionTime i i.succ (.inr rfl), sectionTime i i.castSucc (.inl rfl)]
    exact ⟨h₀,h₁⟩
  obtain ⟨v,_,hv⟩ := isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ 1)
    hc.continuousOn he
  refine ⟨⟨i,s v⟩, Prod.ext hv ?_⟩
  change (s v).map (σ i) = t
  have hx : x.map (σ i) = t := by
    change (t.map (δ i.succ)).map (σ i) = _
    rw [StdSimplex.map_map]
    change t.map (δ i.succ ≫ σ i) = _
    rw [δ_comp_σ_succ]
    exact t.map_id
  have hy : y.map (σ i) = t := by
    change (t.map (δ i.castSucc)).map (σ i) = _
    rw [StdSimplex.map_map]
    change t.map (δ i.castSucc ≫ σ i) = _
    rw [δ_comp_σ_self]
    exact t.map_id
  unfold s
  rw [(StdSimplex.isAffineMap_map ℝ _).map_convexCombPair, hx, hy, convexCombPair_same]

def idx (p : V n × Fin 2) : V (n+1) := ⟨p.1.val+p.2.val, by omega⟩

lemma idx_step (i : V n) (j : V (n+1)) :
    idx (n := n) (SimplexCategory.σ i j,step i j) = j := by
  apply Fin.ext
  change (i.predAbove j).val + (if j.val < i.val+1 then (0 : Fin 2) else 1).val = _
  by_cases h : j ≤ i.castSucc
  · have hval : j.val ≤ i.val := h
    rw [Fin.predAbove_of_le_castSucc _ _ h, ite_eq_left (by omega)]
    rfl
  · have hval : i.val < j.val := lt_of_not_ge h
    rw [Fin.predAbove_of_castSucc_lt _ _ (lt_of_not_ge h), ite_eq_right (by omega),
      Fin.val_pred]
    change j.val - 1 + 1 = _
    omega

def rankMap (a : A m n) (b : A m 1) : A m (n+1) :=
  SimplexCategory.mkHom ⟨fun j => idx (n := n) (a j,b j), by
    intro i j h
    exact Nat.add_le_add (a.toOrderHom.monotone h) (b.toOrderHom.monotone h)⟩

def pt (x : X _⦋n⦌) (a : A m n) (b : A m 1) (s : D m) : |X ⊗ Δ[1]| :=
  chart (X ⊗ Δ[1]) m (X.map a.op x, SSet.stdSimplex.objEquiv.symm b) s

lemma pt_comp (x : X _⦋n⦌) (a : A m n) (b : A m 1) (c : A k m) (s : D k) :
    pt (X := X) x (c ≫ a) (c ≫ b) s = pt (X := X) x a b (s.map c) := by
  unfold pt
  rw [op_comp, X.map_comp, ConcreteCategory.comp_apply]
  exact chart_map (X := X ⊗ Δ[1]) c (X.map a.op x, SSet.stdSimplex.objEquiv.symm b) s

lemma hit (a : A m n) (b : A m 1) (s : D m) (hs : s ∈ standardSimplexInterior m)
    (j : V m) : 0 < (joint a b s).weights (a j,b j) := by
  unfold joint
  rw [StdSimplex.weights_map, Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_pos' (fun l _ => ?_) ⟨j,Finset.mem_univ _, ?_⟩
  · simp only [Finsupp.single_apply]
    split
    · exact s.nonneg _
    · exact le_rfl
  · simpa using hs j

/- On a maximal chain the sum of the two coordinates recovers the vertex
   index. Positive weights ensure every vertex of the other chain occurs
   in this one, so the rank map realizes the required simplicial relation. -/
lemma agreePos (x : X _⦋n⦌) (a : A m n) (b : A m 1) (s : D m)
    (hs : s ∈ standardSimplexInterior m) (i : V n) (t : D (n+1))
    (e : joint a b s = joint (SimplexCategory.σ i) (step i) t) :
    pt (X := X) x a b s = pt (X := X) x (SimplexCategory.σ i) (step i) t := by
  let c := rankMap a b
  have ht : s.map c = t := by
    have ee := congrArg (StdSimplex.map (idx (n := n))) e
    unfold joint at ee
    rw [StdSimplex.map_map, StdSimplex.map_map] at ee
    refine ee.trans ?_
    rw [show (fun j : V (n+1) => idx (n := n) (SimplexCategory.σ i j,step i j)) = id
      from funext (idx_step i)]
    exact t.map_id
  have h (j : V m) : (SimplexCategory.σ i (c j),step i (c j)) = (a j,b j) := by
    have hp := hit a b s hs j
    rw [e] at hp
    obtain ⟨l,hl⟩ := inRange t (fun l => (SimplexCategory.σ i l,step i l)) _ hp
    have hc : c j = l := (congrArg (idx (n := n)) hl.symm).trans (idx_step i l)
    rw [hc]
    exact hl
  have ha : c ≫ SimplexCategory.σ i = a := by ext j : 3; exact congrArg Prod.fst (h j)
  have hb : c ≫ step i = b := by ext j : 3; exact congrArg Prod.snd (h j)
  rw [← ht, ← pt_comp, ha, hb]

lemma agree (x : X _⦋n⦌) (a : A m n) (b : A m 1) (s : D m)
    (i : V n) (t : D (n+1)) (ha : s.map a = t.map (SimplexCategory.σ i))
    (hb : time b s = time (step i) t) :
    pt (X := X) x a b s = pt (X := X) x (SimplexCategory.σ i) (step i) t := by
  obtain ⟨k,_,c,r,hr,rfl⟩ := exists_interior_face s
  change pt (X := X) x a b (r.map (face c)) = _
  rw [← pt_comp]
  apply agreePos _ _ _ _ hr
  apply unique (ordered _ _ _) (ordered _ _ _)
  · unfold joint
    rw [StdSimplex.map_map, StdSimplex.map_map]
    exact (StdSimplex.map_map r (face c) a).symm.trans ha
  · unfold joint
    rw [StdSimplex.map_map, StdSimplex.map_map]
    exact (StdSimplex.map_map r (face c) b).symm.trans (StdSimplex.homeomorphI.injective hb)

def liftPt (x : X _⦋n⦌) (p : unitInterval × D n) : |X ⊗ Δ[1]| :=
  let q := (onto n p).choose
  pt (X := X) x (SimplexCategory.σ q.1) (step q.1) q.2

lemma lift_eq (x : X _⦋n⦌) (a : A m n) (b : A m 1) (s : D m) :
    liftPt (X := X) x (time b s,s.map a) = pt (X := X) x a b s := by
  have h := (onto n (time b s,s.map a)).choose_spec
  exact (agree (X := X) x a b s _ _ (congrArg Prod.snd h.symm) (congrArg Prod.fst h.symm)).symm

lemma lift_cont (x : X _⦋n⦌) : Continuous (liftPt (X := X) x) := by
  have hc : Continuous (param n) := by
    apply continuous_sigma_iff.mpr
    intro i
    exact (StdSimplex.homeomorphI.continuous.comp (StdSimplex.continuous_map ℝ (step i))).prodMk
      (StdSimplex.continuous_map ℝ (SimplexCategory.σ i))
  let : T2Space (D n) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  apply (hc.isClosedMap.isQuotientMap hc (onto n)).continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  intro i
  simp only [Function.comp_apply, param, lift_eq]
  exact (chart (X ⊗ Δ[1]) _ _).continuous

lemma lift_map (x : X _⦋n⦌) (f : A m n) (s : D m) (u : unitInterval) :
    liftPt (X := X) (X.map f.op x) (u,s) = liftPt (X := X) x (u,s.map f) := by
  obtain ⟨⟨i,t⟩,h⟩ := onto m (u,s)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rw [lift_eq, StdSimplex.map_map]
  change _ = liftPt (X := X) x (time (step i) t,t.map (SimplexCategory.σ i ≫ f))
  rw [lift_eq]
  unfold pt
  rw [op_comp, X.map_comp, ConcreteCategory.comp_apply]

lemma descend (X : SSet.{u}) {Z : Type*} [TopologicalSpace Z]
    (g : ∀ n, X _⦋n⦌ → C(D n,Z))
    (h : ∀ {m n} (f : A m n) (x : X _⦋n⦌) (s : D m),
      g m (X.map f.op x) s = g n x (s.map f)) :
    ∃ F : C(|X|,Z), ∀ n x s, F (chart X n x s) = g n x s := by
  let G : Pieces X → Z := fun p => g p.1 p.2.1 p.2.2
  have he {p q : Pieces X} (e : project X p = project X q) : G p = G q := by
    replace e := ((quotientTheorem X).2 p q).mp e
    induction e with
    | rel _ _ e => cases e with | map f x s => exact h f x s
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  obtain ⟨r,hr⟩ := (quotientTheorem X).1.surjective.hasRightInverse
  have eq : (G ∘ r) ∘ project X = G := funext fun a => he (hr _)
  refine ⟨⟨G ∘ r,(quotientTheorem X).1.continuous_iff.mpr ?_⟩,fun n x s =>
    congrFun eq ⟨n,x,s⟩⟩
  rw [eq]
  exact continuous_sigma_iff.mpr fun n => continuous_sigma_iff.mpr fun x => (g n x).continuous

/- Curry before descending through the quotient. Local compactness of the
   interval gives continuous evaluation after descent. -/
def up (x : X _⦋n⦌) : C(D n,C(unitInterval,|X ⊗ Δ[1]|)) :=
  ContinuousMap.curry (⟨fun p => liftPt (X := X) x p.swap,
    (lift_cont (X := X) x).comp continuous_swap⟩ : C(D n × unitInterval,_))

def down (X : SSet.{u}) (n : ℕ) (z : (X ⊗ Δ[1]) _⦋n⦌) :
    C(D n,unitInterval × |X|) :=
  ⟨fun t => (time (SSet.stdSimplex.objEquiv z.2) t, chart X n z.1 t),
   (StdSimplex.homeomorphI.continuous.comp (StdSimplex.continuous_map ℝ _)).prodMk
     (chart X n z.1).continuous⟩

lemma down_map (X : SSet.{u}) (f : A m n) (z : (X ⊗ Δ[1]) _⦋n⦌) (s : D m) :
    down X m ((X ⊗ Δ[1]).map f.op z) s = down X n z (s.map f) := by
  apply Prod.ext
  · exact congrArg StdSimplex.homeomorphI (StdSimplex.map_map s f (SSet.stdSimplex.objEquiv z.2)).symm
  · exact chart_map (X := X) f z.1 s

lemma cylinder (X : SSet.{u}) :
    ∃ e : |X ⊗ Δ[1]| ≃ₜ unitInterval × |X|, ∀ n z s,
      e (chart (X ⊗ Δ[1]) n z s) = down X n z s := by
  obtain ⟨d,hd⟩ := descend _ (down X) (fun f z s => down_map X f z s)
  obtain ⟨g,hg⟩ := descend X (fun _ x => up (X := X) x)
    (fun f x s => ContinuousMap.ext (lift_map (X := X) x f s))
  let G := fun p : unitInterval × |X| => g p.2 p.1
  have hG : Continuous G :=
    (ContinuousMap.continuous_uncurry_of_continuous g).comp continuous_swap
  refine ⟨⟨⟨d,G,?_,?_⟩,d.continuous,hG⟩,hd⟩
  · intro y
    obtain ⟨⟨n,z,s⟩,rfl⟩ := (quotientTheorem (X ⊗ Δ[1])).1.surjective y
    change G (d (chart _ n z s)) = chart _ n z s
    rw [hd]
    change g (chart X n z.1 s) (time (SSet.stdSimplex.objEquiv z.2) s) = _
    rw [hg]
    have h := lift_eq (X := X) z.1 (𝟙 ⦋n⦌) (SSet.stdSimplex.objEquiv z.2) s
    rw [show s.map (𝟙 ⦋n⦌) = s from s.map_id] at h
    unfold pt at h
    rw [op_id, X.map_id, ConcreteCategory.id_apply, Equiv.symm_apply_apply] at h
    exact h
  · rintro ⟨u,y⟩
    obtain ⟨⟨n,x,s⟩,rfl⟩ := (quotientTheorem X).1.surjective y
    change d (g (chart X n x s) u) = (u,chart X n x s)
    rw [hg]
    change d (liftPt (X := X) x (u,s)) = _
    obtain ⟨⟨i,t⟩,h⟩ := onto n (u,s)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [lift_eq]
    refine (hd _ (X.map (SimplexCategory.σ i).op x, SSet.stdSimplex.objEquiv.symm (step i)) t).trans ?_
    exact Prod.ext rfl (chart_map (X := X) (SimplexCategory.σ i) x t)

lemma endpoint (e : |X ⊗ Δ[1]| ≃ₜ unitInterval × |X|)
    (he : ∀ n z s, e (chart (X ⊗ Δ[1]) n z s) = down X n z s)
    (f : X ⟶ X ⊗ Δ[1]) (j : Fin 2)
    (hf : ∀ n (x : X _⦋n⦌), (f.app _ x).1 = x ∧
      ∀ k, (f.app _ x).2 k = j) (y : |X|) :
    e.symm (StdSimplex.homeomorphI (.single j), y) = SSet.toTop.map f y := by
  obtain ⟨⟨n,x,s⟩,rfl⟩ := (quotientTheorem X).1.surjective y
  apply e.symm_apply_eq.mpr
  change (_,chart X n x s) = e (SSet.toTop.map f (chart X n x s))
  rw [chart_natural, he]
  symm
  apply Prod.ext
  · change StdSimplex.homeomorphI (s.map (SSet.stdSimplex.objEquiv (f.app _ x).2)) = _
    have hc : ⇑(SSet.stdSimplex.objEquiv (f.app _ x).2) = fun _ => j :=
      funext (hf n x).2
    rw [hc, StdSimplex.map_const]
  · exact congrArg (fun z => chart X n z s) (hf n x).1

end Prism

theorem prismTheorem : prismSpec.{u} := by
  intro X
  obtain ⟨e,he⟩ := Prism.cylinder X
  refine ⟨e,fun n x b t => he n (x,b) t,?_⟩
  intro Y f g H
  have h₀ (y : |X|) : e.symm (0,y) = SSet.toTop.map SSet.ι₀ y := by
    simpa only [StdSimplex.homeomorphI_single_zero] using
      Prism.endpoint e he SSet.ι₀ 0 (fun _ x => ⟨rfl,SSet.ι₀_app_snd_apply x⟩) y
  have h₁ (y : |X|) : e.symm (1,y) = SSet.toTop.map SSet.ι₁ y := by
    simpa only [StdSimplex.homeomorphI_single_one] using
      Prism.endpoint e he SSet.ι₁ 1 (fun _ x => ⟨rfl,SSet.ι₁_app_snd_apply x⟩) y
  refine ⟨⟨⟨fun p => SSet.toTop.map H.h (e.symm p),
    (SSet.toTop.map H.h).hom.continuous.comp e.symm.continuous⟩,?_,?_⟩, fun _ => rfl⟩
  · intro y
    change SSet.toTop.map H.h (e.symm (0,y)) = SSet.toTop.map f y
    rw [h₀, ← ConcreteCategory.comp_apply, ← SSet.toTop.map_comp, H.h₀]
  · intro y
    change SSet.toTop.map H.h (e.symm (1,y)) = SSet.toTop.map g y
    rw [h₁, ← ConcreteCategory.comp_apply, ← SSet.toTop.map_comp, H.h₁]

end JointTopology.Realization
