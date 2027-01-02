import Mathlib.Data.Fin.Tuple.Sort
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Telescope
import Batteries.Tactic.OpenPrivate
import Mathlib.Order.Sigma.Lex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.JamesWeights.Columns
open Insertion JamesSplittingSpec TriangleSpec Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n r i : ℕ} {b : Bool} {w : Index n b i}

lemma sum_slots (l : List ℕ) : ∑ k : Fin l.length, (l.get k + 1) = wt l := by
  induction l with
  | nil => simp [wt]
  | cons a l ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_cons_zero, wt]
    exact congrArg (a+1+·) ih

lemma sorted_slots (w : Index n b i) :
    ∃ col : Fin n → Fin w.val.length, Monotone col ∧
      ∀ k, (Finset.univ.filter fun j => col j = k).card = w.val.get k + 1 := by
  let A := fun k : Fin w.val.length => Fin (w.val.get k + 1)
  have h : Fintype.card (Lex (Sigma A)) = n := by
    rw [Fintype.card_congr (ofLex : Lex (Sigma A) ≃ Sigma A), Fintype.card_sigma]
    simpa [A] using (sum_slots w.val).trans w.property.1
  let e := Fintype.orderIsoFinOfCardEq _ h
  let c := fun j => (ofLex (e j)).1
  refine ⟨c,?_,fun k => ?_⟩
  · intro j l hj
    have he : Sigma.Lex (· < ·) (fun _ => (· ≤ ·)) (ofLex (e j)) (ofLex (e l)) :=
      e.monotone hj
    exact (Sigma.lex_iff.mp he).elim LT.lt.le fun h => h.choose.le
  · let g := fun a : A k => e.symm (toLex ⟨k,a⟩)
    have hg : Function.Injective g := fun _ _ eq =>
      eq_of_heq (Sigma.mk.inj (toLex.injective (e.symm.injective eq))).2
    have eq : (Finset.univ.filter fun j => c j = k) = Finset.univ.image g := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj
        change (ofLex (e j)).1 = k at hj
        subst k
        exact ⟨(ofLex (e j)).2, e.symm_apply_apply j⟩
      · rintro ⟨a,rfl⟩
        simp [c,g]
    rw [eq, Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]

lemma layout_exists (w : Index n b i) : Nonempty (Layout w) := by
  classical
  obtain ⟨c,hm,hs⟩ := sorted_slots w
  let s := fun k => Finset.univ.filter fun j => c j = k
  have hn (k) : (s k).Nonempty := Finset.card_pos.mp (by unfold s; rw [hs]; omega)
  let head := fun k => (s k).min' (hn k)
  have hh (k) : c (head k) = k := (Finset.mem_filter.mp ((s k).min'_mem (hn k))).2
  have lo (j) : head (c j) ≤ j := Finset.min'_le _ _ (by simp [s])
  let t := Finset.univ \ Finset.univ.image head
  have ht : t.card = i := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ (Function.LeftInverse.injective hh)]
    simp only [Finset.card_univ,Fintype.card_fin]
    have := w.property.2.1
    omega
  refine ⟨⟨c,hm,hs,t.orderEmbOfFin ht,(t.orderEmbOfFin ht).strictMono,fun j => ?_⟩⟩
  rw [Finset.range_orderEmbOfFin]
  simp only [Finset.mem_coe,t,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · intro h
    exact ⟨_,lt_of_le_of_ne (lo j) (fun e => h ⟨_,e⟩),hh _⟩
  · rintro ⟨l,hl,he⟩ ⟨k,rfl⟩
    have := lo l
    rw [he,hh] at this
    exact hl.not_ge this

namespace Layout
variable (a : Layout w)

open Classical in
def displacement (j : Fin n) (t : Fin i → I) : ℝ :=
  if h : j ∈ Set.range a.moving then (t h.choose : ℝ) - 1/2 else 0

def sitesAt (t : Fin i → I) : Sites n :=
  ⟨fun j => (4 * (a.col j).val + a.displacement j t, (j.val : ℝ)), by
    intro j k h
    have e : (j.val : ℝ) = k.val := congrArg Prod.snd h
    exact Fin.ext (by exact_mod_cast e)⟩

lemma sites_continuous : Continuous a.sitesAt := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  dsimp only [displacement]
  split <;> fun_prop

lemma normal (t : Fin i → I) : NormalDisk a t (a.sitesAt t) := by
  refine ⟨fun _ => rfl,fun j h => ?_,fun k => ?_⟩
  · simp only [sitesAt,displacement,dite_eq_right h,add_zero]
  · have h : a.moving k ∈ Set.range a.moving := ⟨k,rfl⟩
    have e : h.choose = k := a.ordered.injective h.choose_spec
    simp [sitesAt,displacement,e,add_sub_assoc]

def centers (w : Index n b i) :=
  Finset.univ.image (fun k : Fin w.val.length => 4 * (k.val : ℝ))

lemma centers_card : (centers w).card = w.val.length := by
  have h : Function.Injective (fun k : Fin w.val.length => 4 * (k.val : ℝ)) := by
    intro j l e
    simp at e
    exact Fin.ext e
  rw [centers,Finset.card_image_of_injective _ h,Finset.card_univ,Fintype.card_fin]

lemma centers_subset (t : Fin i → I) : centers w ⊆ coords (a.sitesAt t) := by
  intro y hy
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
  let s := Finset.univ.filter fun j => a.col j = k
  have hn : s.Nonempty := Finset.card_pos.mp (by unfold s; rw [a.sizes]; omega)
  let j := s.min' hn
  have hj : a.col j = k := (Finset.mem_filter.mp (s.min'_mem hn)).2
  have h : j ∉ Set.range a.moving := by
    rw [a.moves]
    rintro ⟨l,hl,he⟩
    exact hl.not_ge (Finset.min'_le s l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans hj⟩))
  exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw [(a.normal t).2.1 j h,hj]⟩

lemma inside (t : Fin i → I) : allowed b (i+1) (a.sitesAt t) := by
  have h := Finset.card_le_card (a.centers_subset t)
  rw [centers_card] at h
  have := w.property.2.1
  exact Or.inl (by omega)

lemma outside (t : Fin i → I) (ht : 0 < radius t) : allowed b i (a.sitesAt t) := by
  have h : centers w ⊂ coords (a.sitesAt t) := by
    refine ⟨a.centers_subset t,fun e => ht.ne' ?_⟩
    apply norm_eq_zero.mpr
    ext k
    have hy := e (Finset.mem_image.mpr ⟨a.moving k,Finset.mem_univ _,rfl⟩)
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hy
    rw [(a.normal t).2.2 k] at hl
    let j := a.col (a.moving k)
    have h0 := (t k).property.1
    have h1 := (t k).property.2
    change 4 * (l.val : ℝ) = 4 * (j.val : ℝ) + (t k : ℝ) - 1/2 at hl
    change 2 * (t k : ℝ) - 1 = 0
    rcases lt_trichotomy l.val j.val with h|h|h
    · have : (l.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
      linarith
    · rw [h] at hl
      linarith
    · have : (j.val : ℝ) + 1 ≤ l.val := by exact_mod_cast h
      linarith
  have h' := Finset.card_lt_card h
  rw [centers_card] at h'
  have := w.property.2.1
  exact Or.inl (by omega)
end Layout

lemma radius_cont : Continuous (radius (i := i)) := by
  unfold radius
  fun_prop

lemma radius_le (t : Fin i → I) : radius t ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [(t j).property.1,(t j).property.2]

def height (t : Fin i → I) (h : 1/2 ≤ radius t) : I :=
  ⟨2 * radius t - 1,by constructor <;> linarith [radius_le t]⟩

namespace Layout
variable (a : Layout w)

abbrev Params (i r n : ℕ) := (Fin i → I) × (Fin n → Spaces.sphere r)

def sample (p : Params i r n) {j : ℕ} (h : allowed b j (a.sitesAt p.1)) :
    Stage n r b j := q ⟨.inl (a.sitesAt p.1,p.2),h⟩

lemma sample_cont {D : Type} [TopologicalSpace D] {p : D → Params i r n}
    (hp : Continuous p) {j : ℕ} (h : ∀ d, allowed b j (a.sitesAt (p d).1)) :
    Continuous (fun d => a.sample (p d) (h d)) := by
  apply (quotient_q _ _ _ _).continuous.comp
  exact (continuous_inl.comp ((a.sites_continuous.comp hp.fst).prodMk hp.snd)).subtype_mk _

def rawDisk (p : Params i r n) : mappingCone (step n r b i) :=
  if h : radius p.1 ≤ 1/2 then
    coneInclusion (step n r b i) (a.sample p (a.inside p.1))
  else coneCylinder (step n r b i) (height p.1 (le_of_not_ge h),
    a.sample p (a.outside p.1 (by linarith)))

lemma inner (p : Params i r n) (h : radius p.1 ≤ 1/2) :
    a.rawDisk p = coneInclusion (step n r b i) (a.sample p (a.inside p.1)) :=
  dite_eq_left h

lemma outer (p : Params i r n) (h : 1/2 ≤ radius p.1) :
    a.rawDisk p = coneCylinder (step n r b i) (height p.1 h,
      a.sample p (a.outside p.1 (by linarith))) := by
  unfold rawDisk
  split
  · rw [show height p.1 h = 0 from Subtype.ext (by change 2 * radius p.1 - 1 = 0; linarith),
      coneCylinder_zero]
    rfl
  · rfl

lemma continuous_rawDisk : Continuous (a.rawDisk (r := r)) := by
  let A := {p : Params i r n | radius p.1 ≤ 1/2}
  let D := {p : Params i r n | 1/2 ≤ radius p.1}
  have hr : Continuous (fun p : Params i r n => radius p.1) := radius_cont.comp continuous_fst
  have hu : A ∪ D = Set.univ := Set.eq_univ_of_forall fun p => le_total (radius p.1) (1/2)
  rw [← continuousOn_univ,← hu]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hr continuous_const)
    (isClosed_le continuous_const hr)
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : A.domRestrict a.rawDisk = fun p : A =>
        coneInclusion (step n r b i) (a.sample p.val (a.inside p.val.1)) :=
      funext fun p => a.inner _ p.property
    rw [e]
    exact (coneInclusion _).hom.continuous.comp (a.sample_cont continuous_subtype_val _)
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : D.domRestrict a.rawDisk = fun p : D =>
        coneCylinder (step n r b i) (height p.val.1 p.property,
          a.sample p.val (a.outside p.val.1 (by have : 1/2 ≤ radius p.val.1 := p.property; linarith))) :=
      funext fun p => a.outer _ p.property
    rw [e]
    apply (coneCylinder _).continuous.comp
    refine Continuous.prodMk ?_ (a.sample_cont continuous_subtype_val _)
    exact (continuous_const.mul (hr.comp continuous_subtype_val) |>.sub continuous_const).subtype_mk _

lemma sample_point (p : Params i r n) {j : ℕ} (h : allowed b j (a.sitesAt p.1))
    (k : Fin n) (hk : p.2 k = (Spaces.sphere r).point) :
    a.sample p h = (Stage n r b j).point :=
  Quot.sound (Quot.sound (Identify.collapse (a.sitesAt p.1) p.2 k hk) :
    image (n := n) (r := r) (b := b) (i := j) ⟨.inl (a.sitesAt p.1,p.2),h⟩ =
      image (n := n) (r := r) (b := b) (i := j) ⟨.inr (),trivial⟩)

lemma raw_point (p : Params i r n) (k : Fin n) (hk : p.2 k = (Spaces.sphere r).point) :
    a.rawDisk p = (mappingCone (step n r b i)).point := by
  rcases le_total (radius p.1) (1/2) with h|h
  · rw [a.inner p h,a.sample_point p _ k hk]
    exact (coneInclusion _).point_eq
  · rw [a.outer p h,a.sample_point p _ k hk,coneCylinder_point]

lemma raw_face (p : Params i r n) (k : Fin i) (hk : p.1 k = 0 ∨ p.1 k = 1) :
    a.rawDisk p = (mappingCone (step n r b i)).point := by
  have h : 1 ≤ radius p.1 := by
    have e := norm_le_pi_norm (fun j => 2 * (p.1 j : ℝ) - 1) k
    rcases hk with hk|hk <;> simpa [radius,hk,Real.norm_eq_abs,show (2:ℝ)-1=1 by norm_num] using e
  have l : 1/2 ≤ radius p.1 := by linarith
  have e : height p.1 l = 1 := Subtype.ext (by change 2 * radius p.1 - 1 = 1; linarith [radius_le p.1])
  rw [a.outer p l,e,coneCylinder_one]
end Layout

lemma disk_desc (X : Spaces.Objects.{0}) (Y : BasedSpace.{0}) (i : ℕ)
    {D : Type} [TopologicalSpace D] [LocallyCompactSpace D]
    (f : D → (Fin i → I) → X.val → Y)
    (hf : Continuous (fun p : D × (Fin i → I) × X.val => f p.1 p.2.1 p.2.2))
    (hp : ∀ d t, f d t X.val.point = Y.point)
    (hb : ∀ d t k, t k = 0 ∨ t k = 1 → ∀ x, f d t x = Y.point) :
    ∃ g : D → BasedMap (diskSphere X i).val Y,
      Continuous (fun p : D × (diskSphere X i).val => g p.1 p.2) ∧
      ∀ d t x, g d (evaluate X i t x) = f d t x := by
  induction i generalizing D with
  | zero =>
    have hc : Continuous (fun p : D × X.val => f p.1 default p.2) :=
      hf.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    refine ⟨fun d => ⟨⟨f d default,hc.comp (continuous_const.prodMk continuous_id)⟩,
      hp _ _⟩,hc,fun d t x => congrArg (fun u => f d u x) (Subsingleton.elim _ _)⟩
  | succ i ih =>
    let F := fun (d : D × I) (t : Fin i → I) => f d.1 (Fin.cons d.2 t)
    have hc : Continuous (fun p : (D × I) × (Fin i → I) × X.val => F p.1 p.2.1 p.2.2) := by
      refine hf.comp (f := fun p : (D × I) × (Fin i → I) × X.val => (p.1.1,Fin.cons p.1.2 p.2.1,p.2.2)) ?_
      refine continuous_fst.fst.prodMk ((continuous_pi fun j => ?_).prodMk continuous_snd.snd)
      cases j using Fin.cases <;> simp <;> fun_prop
    obtain ⟨G,hG,e⟩ := ih F hc (fun _ _ => hp _ _) (by
      intro d t k hk x
      exact hb _ _ k.succ (by simpa using hk) x)
    have sur (j : ℕ) : ∀ y : (diskSphere X j).val, ∃ t x, evaluate X j t x = y := by
      induction j with
      | zero => exact fun y => ⟨default,y,rfl⟩
      | succ j hj =>
        intro y
        refine Cofiber.susInd (diskSphere X j).val (P := fun y => ∃ t x, evaluate X (j+1) t x = y) ?_ y
        intro s z
        obtain ⟨t,x,rfl⟩ := hj z
        exact ⟨Fin.cons s t,x,by simp [evaluate]⟩
    let H := fun (d : D) (p : I × (diskSphere X i).val) => G (d,p.1) p.2
    have c : Continuous (Function.uncurry H) :=
      hG.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)
    have pt (d) (p : I × (diskSphere X i).val)
        (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = (diskSphere X i).val.point) : H d p = Y.point := by
      rcases p with ⟨s,z⟩
      rcases h with h|h|h
      · obtain ⟨t,x,rfl⟩ := sur i z
        exact (e _ _ _).trans (hb _ _ 0 (Or.inl (by simpa using h)) _)
      · obtain ⟨t,x,rfl⟩ := sur i z
        exact (e _ _ _).trans (hb _ _ 0 (Or.inr (by simpa using h)) _)
      · exact (congrArg (G (d,s)) h).trans (G _).point_eq
    let g := fun d => suspDesc (X := (diskSphere X i).val) (Y := Y)
      ⟨H d,c.comp (continuous_const.prodMk continuous_id)⟩ (pt d)
    refine ⟨g,?_,fun d t x => ?_⟩
    · have qh : IsQuotientMap (fun p : I × (diskSphere X i).val =>
          suspMk (diskSphere X i).val p.1 p.2) := isQuotientMap_quot_mk
      apply qh.continuous_lift_prod_right
      exact c
    · refine (e (d,t 0) (fun k => t k.succ) x).trans ?_
      unfold F
      congr 2
      funext j
      cases j using Fin.cases <;> simp

lemma disk_exists (w : Index n b i) (X : Spaces.Objects.{0})
    (labels : (Fin n → Spaces.sphere r) → X.val) (hq : IsQuotientMap labels)
    (hb : ∀ x, labels x = X.val.point ↔ ∃ k, x k = (Spaces.sphere r).point)
    (he : ∀ x y, labels x = labels y → x = y ∨ labels x = X.val.point) :
    ∃ d : BasedMap (diskSphere X i).val (mappingCone (step n r b i)),
      DiskMap (X := X) labels w d := by
  obtain ⟨a⟩ := layout_exists w
  let f := fun (_ : Unit) (t : Fin i → I) (x : X.val) =>
    a.rawDisk (t,(hq.surjective x).choose)
  have eq (t x) : f () t (labels x) = a.rawDisk (t,x) := by
    let y := (hq.surjective (labels x)).choose
    have e : labels y = labels x := (hq.surjective _).choose_spec
    change a.rawDisk (t,y) = _
    rcases he _ _ e with h|h
    · rw [h]
    · obtain ⟨k,hk⟩ := (hb _).mp h
      obtain ⟨l,hl⟩ := (hb _).mp (e.symm.trans h)
      exact (a.raw_point (t,y) k hk).trans (a.raw_point (t,x) l hl).symm
  have hc : Continuous (fun p : (Fin i → I) × X.val => f () p.1 p.2) := by
    apply hq.continuous_lift_prod_right
    exact a.continuous_rawDisk.congr (fun p => (eq p.1 p.2).symm)
  obtain ⟨g,_,hg⟩ := disk_desc X (mappingCone (step n r b i)) i f (hc.comp continuous_snd)
    (fun _ t => by
      obtain ⟨k,hk⟩ := (hb _).mp (hq.surjective X.val.point).choose_spec
      exact a.raw_point _ k hk)
    (fun _ t k h x => a.raw_face _ k h)
  refine ⟨g (),a,fun t => ⟨a.sitesAt t,a.normal t,fun x => ?_⟩⟩
  dsimp only
  rw [hg,eq]
  exact ⟨fun h => ⟨a.inside t,a.inner (t,x) h⟩,
    fun h => ⟨a.outside t (by linarith),height t h,rfl,a.outer (t,x) h⟩⟩

open P202Specs.Topology

lemma chart (r : ℕ) (hr : 0 < r) :
    ∃ q : C(UnitCube r,Spaces.sphere r), IsQuotientMap q ∧
    (∀ t, q t = (Spaces.sphere r).point ↔ t ∈ CubeBoundary r) ∧
    (∀ s t, q s = q t → s = t ∨ q s = (Spaces.sphere r).point) := by
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨q,h,e,g,_⟩ := sphereComparison.{0} r
    exact ⟨q,h,e,g⟩

lemma sphere_cg (d : ℕ) : IsCGWH (Spaces.sphere d) := by
  let : MetricSpace (Spaces.sphere d) := inferInstanceAs (MetricSpace (P202.Cellular.Sphere (d+1)))
  exact ⟨inferInstance,weakHausdorff_of_t2⟩

lemma label_chart (hn : 0 < n) (hr : 0 < r) :
    ∃ l : (Fin n → Spaces.sphere r) → Spaces.sphere (n*r), IsQuotientMap l ∧
    (∀ x, l x = (Spaces.sphere (n*r)).point ↔ ∃ k, x k = (Spaces.sphere r).point) ∧
    (∀ x y, l x = l y → x = y ∨ l x = (Spaces.sphere (n*r)).point) := by
  obtain ⟨q,hq,bq,eq⟩ := chart r hr
  obtain ⟨Q,hQ,bQ,eQ⟩ := chart (n*r) (Nat.mul_pos hn hr)
  let e : Fin n × Fin r ≃ Fin (n*r) := finProdFinEquiv
  let block := fun (t : UnitCube (n*r)) (k : Fin n) (j : Fin r) => t (e (k,j))
  let f := fun t k => q (block t k)
  have cf : Continuous f := continuous_pi fun k => q.continuous.comp
    (continuous_pi fun j => continuous_apply _)
  have sf : Function.Surjective f := by
    intro x
    choose t ht using fun k => hq.surjective (x k)
    refine ⟨fun j => t (e.symm j).1 (e.symm j).2,funext fun k => ?_⟩
    simpa [f,block] using ht k
  have : T2Space (Spaces.sphere r) :=
    inferInstanceAs (T2Space (P202.Cellular.Sphere (r+1)))
  have hf := cf.isClosedMap.isQuotientMap cf sf
  have bd (t) : Q t = (Spaces.sphere (n*r)).point ↔ ∃ k, f t k = (Spaces.sphere r).point := by
    rw [bQ]
    constructor
    · rintro ⟨j,h⟩
      obtain ⟨⟨k,l⟩,rfl⟩ := e.surjective j
      exact ⟨k,(bq _).mpr ⟨l,h⟩⟩
    · rintro ⟨k,h⟩
      obtain ⟨l,hl⟩ := (bq _).mp h
      exact ⟨e (k,l),hl⟩
  have compat (s t) (h : f s = f t) : Q s = Q t := by
    by_cases p : Q s = (Spaces.sphere (n*r)).point
    · rw [p,eq_comm,bd,← h,← bd]; exact p
    apply congrArg Q
    funext j
    obtain ⟨⟨k,l⟩,rfl⟩ := e.surjective j
    exact congrFun ((eq (block s k) (block t k) (congrFun h k)).resolve_right
      (fun he => p ((bd _).mpr ⟨k,he⟩))) l
  let l := fun x => Q (sf x).choose
  have fac (t) : l (f t) = Q t := compat _ _ (sf _).choose_spec
  have cl : Continuous l := hf.continuous_iff.mpr (by
    rw [show l ∘ f = Q from funext fac]; exact Q.continuous)
  refine ⟨l,IsQuotientMap.of_comp cf cl (by rw [show l ∘ f = Q from funext fac]; exact hQ),?_,?_⟩
  · intro x
    obtain ⟨t,rfl⟩ := sf x
    rw [fac,bd]
  · intro x y
    obtain ⟨s,rfl⟩ := sf x
    obtain ⟨t,rfl⟩ := sf y
    rw [fac,fac]
    exact fun h => (eQ _ _ h).imp_left (congrArg f)

open JointGeometry.StableModels.SuspensionGeometry.Specs
open IndexGeometry.TOP05.Sequential (suspensionSpectrumOf)

lemma iter_compare (X : Spaces.Objects.{0}) (T : CatSp ≌ CatSp)
    (α : suspensionFunctor ⋙ L ≅ L ⋙ T.functor) :
    ∃ e : ∀ j, L.obj (F X j) ≅ iter T (L.obj (F X 0)) j,
      ∀ j, ∃ s : F X (j+1) ≅ convenientSuspension (F X j),
        (∀ x, s.hom.hom.level 0 x = x) ∧
        (e (j+1)).hom = L.map s.hom ≫ α.hom.app _ ≫ T.functor.map (e j).hom := by
  have iso (j) : ∃ s : F X (j+1) ≅ convenientSuspension (F X j),
      ∀ x, s.hom.hom.level 0 x = x := by
    obtain ⟨_,_,_,s,_,h,_⟩ := Triangles.freeCofiber (X := diskSphere X j)
      (Y := diskSphere X j) (BasedMap.id _)
    exact ⟨s,h⟩
  choose s hs using iso
  let e : ∀ j, L.obj (F X j) ≅ iter T (L.obj (F X 0)) j :=
    Nat.rec (motive := fun j => L.obj (F X j) ≅ iter T (L.obj (F X 0)) j)
      (Iso.refl _) (fun j e => L.mapIso (s j) ≪≫ α.app (F X j) ≪≫ T.functor.mapIso e)
  exact ⟨e,fun j => ⟨s j,hs j,rfl⟩⟩

lemma geometric_generators (hn : 0 < n) (hr : 0 < r)
    (c : ∀ j, IsCGWH (Stage n r b j)) (T : CatSp ≌ CatSp)
    (α : suspensionFunctor ⋙ L ≅ L ⋙ T.functor) :
    ∃ (S : CatSp) (g : ∀ j, Index n b j → (iter T S j ⟶ B c j)),
      NormalFrames c T α S g := by
  obtain ⟨l,hq,hb,hl⟩ := label_chart hn hr
  let X : Spaces.Objects := ⟨_,sphere_cg (n*r)⟩
  obtain ⟨e,he⟩ := iter_compare X T α
  choose d hd using fun j (w : Index n b j) => disk_exists w X l hq hb hl
  choose hc p hp using fun j => Triangles.freeCofiber (X := objAt c j)
    (Y := objAt c (j+1)) (step n r b j)
  choose s v hv using fun j => (hp j).2
  let C := fun j => (⟨_,hc j⟩ : Spaces.Objects)
  let g := fun j w => (e j).inv ≫
    L.map (freeMap (X := diskSphere X j) (Y := C j) (d j w) ≫ (v j).hom)
  refine ⟨_,g,X.property,l,hq,hb,hl,e,he,fun j =>
    ⟨hc j,p j,(hp j).1,s j,v j,(hv j).1,(hv j).2.1,(hv j).2.2,
      fun w => ⟨d j w,hd j w,?_⟩⟩⟩
  exact (e j).hom_inv_id_assoc _

lemma change_domain {J : Type} {A D Z : CatSp} (e : A ≅ D)
    (g : J → (D ⟶ Z)) (h : IsColimit (Cofan.mk Z (fun j => e.hom ≫ g j))) :
    Nonempty (IsColimit (Cofan.mk Z g)) := by
  refine ⟨Cofan.IsColimit.mk _ (fun t => Cofan.IsColimit.desc h (fun j => e.hom ≫ t.inj j))
    (fun t j => ?_) (fun t m hm => ?_)⟩
  · apply (cancel_epi e.hom).mp
    rw [← Category.assoc]
    exact Cofan.IsColimit.fac h _ j
  · apply Cofan.IsColimit.hom_ext h
    intro j
    rw [Cofan.IsColimit.fac]
    exact (Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) (hm j))

/-- Space-level disks, compared in the stable category before transporting
along the suspension and cone isomorphisms. -/
def DiskWedge (n r : ℕ) (b : Bool) (i : ℕ) : Prop :=
  ∀ (hs : IsCGWH (Spaces.sphere (n*r)))
    (labels : (Fin n → Spaces.sphere r) → Spaces.sphere (n*r)),
    IsQuotientMap labels →
    (∀ x, labels x = (Spaces.sphere (n*r)).point ↔ ∃ k, x k = (Spaces.sphere r).point) →
    (∀ x y, labels x = labels y → x = y ∨ labels x = (Spaces.sphere (n*r)).point) →
    let X : Spaces.Objects := ⟨_,hs⟩
    ∀ (hc : IsCGWH (mappingCone (step n r b i)))
      (d : Index n b i → BasedMap (diskSphere X i).val (mappingCone (step n r b i))),
      (∀ w, DiskMap (X := X) labels w (d w)) →
      let C : Spaces.Objects := ⟨_,hc⟩
      Nonempty (IsColimit (Cofan.mk (L.obj (suspensionSpectrumOf C))
        (fun w => L.map (freeMap (X := diskSphere X i) (Y := C) (d w)))))

lemma index_exists (hi : i < n) (hb : b = true → 0 < i) : Nonempty (Index n b i) := by
  have e (k) : wt (List.replicate k 0) = k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,wt,ih,add_comm]
  refine ⟨⟨i :: List.replicate (n-i-1) 0,?_,?_,?_⟩⟩
  · rw [wt,e]; omega
  · simp only [List.length_cons,List.length_replicate]; omega
  · intro h l eq
    exact (hb h).ne' (List.cons.inj eq).1

lemma no_change (hn : 0 < n) [IsEmpty (Index n b i)] (z : Sites n)
    (h : allowed b (i+1) z) : allowed b i z := by
  have pos : 0 < (coords z).card :=
    Finset.card_pos.mpr ⟨_,Finset.mem_image.mpr ⟨⟨0,hn⟩,Finset.mem_univ _,rfl⟩⟩
  by_cases hi : i < n
  · have hh : ¬ (b = true → 0 < i) := fun hb => (index_exists hi hb).elim isEmptyElim
    push Not at hh
    obtain ⟨hb,h0⟩ := hh
    rcases h with h|h
    · have e : (coords z).card = Finset.univ.card (α := Fin n) := by
        rw [Finset.card_univ,Fintype.card_fin]
        have le : (coords z).card ≤ n := by
          simpa [coords] using (Finset.card_image_le (s := Finset.univ) (f := fun j => (z.val j).1))
        omega
      have inj : Set.InjOn (fun j => (z.val j).1) (↑(Finset.univ : Finset (Fin n))) :=
        Finset.card_image_iff.mp e
      obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun j => (z.val j).1)
        ⟨⟨0,hn⟩,Finset.mem_univ _⟩
      exact Or.inr ⟨hb,j,fun k hk => lt_of_le_of_ne (hj k (Finset.mem_univ _))
        (fun eq => hk (inj (Finset.mem_univ _) (Finset.mem_univ _) eq.symm))⟩
    · exact Or.inr h
  · exact Or.inl (by omega)

lemma empty_step_iso (hn : 0 < n) [IsEmpty (Index n b i)]
    (c : ∀ j, IsCGWH (Stage n r b j)) : IsIso (u c i) := by
  have back (v : Pieces n r b (i+1)) : allowedRaw b i v.val := by
    rcases v with ⟨v,h⟩
    rcases v with ⟨z,x⟩|v
    · exact no_change hn z h
    · trivial
  let prev : Pieces n r b (i+1) → Pieces n r b i := fun v => ⟨v.val,back v⟩
  let g : BasedMap (Stage n r b (i+1)) (Stage n r b i) :=
    ⟨⟨Quot.lift (q ∘ prev) (fun _ _ e => Quot.sound e),
      continuous_quot_lift _ ((quotient_q _ _ _ _).continuous.comp
        (continuous_subtype_val.subtype_mk _))⟩,rfl⟩
  refine ⟨freeMap (X := objAt c (i+1)) (Y := objAt c i) g,?_,?_⟩
  · apply ObjectProperty.hom_ext convenientStages
    apply Triangles.free_ext (X := Stage n r b i)
    intro x
    obtain ⟨v,rfl⟩ := (quotient_q n r b i).surjective x
    rfl
  · apply ObjectProperty.hom_ext convenientStages
    apply Triangles.free_ext (X := Stage n r b (i+1))
    intro x
    obtain ⟨v,rfl⟩ := (quotient_q n r b (i+1)).surjective x
    rfl

lemma iso_cone_zero {X Y : Spc} (f : X ⟶ Y) [IsIso f] :
    IsZero (L.obj (convenientMappingCofiber f)) := by
  obtain ⟨a,_⟩ := Triangles.additive.{0}
  let _ := a
  obtain ⟨h₁,h₂,h₃⟩ := Triangles.exactness a f
  have van {U V W : CatSp} {x : U ⟶ V} {y : V ⟶ W} (p : pair x y) : x ≫ y = 0 :=
    ((p W).1 y).mpr ⟨𝟙 _,Category.comp_id _⟩
  have h : L.map (convenientCofiberInclusion f) = 0 := by
    apply (cancel_epi (L.map f)).mp
    rw [van h₁,comp_zero]
  have hd : L.map (convenientBoundary f) = 0 := by
    apply (cancel_mono (L.map (suspensionFunctor.map f))).mp
    exact (van h₃).trans zero_comp.symm
  apply IsZero.of_epi_eq_zero (𝟙 _)
  obtain ⟨g,hg⟩ := ((h₂ _).1 (𝟙 _)).mp (by simp only [Category.comp_id,h])
  simp only [← hg,hd,zero_comp]

lemma empty_colimit (hn : 0 < n) [IsEmpty (Index n b i)]
    (c : ∀ j, IsCGWH (Stage n r b j)) {D : CatSp} (g : Index n b i → (D ⟶ B c i)) :
    Nonempty (IsColimit (Cofan.mk (B c i) g)) := by
  let _ := empty_step_iso (i := i) hn c
  have hz : IsZero (B c i) := iso_cone_zero (u c i)
  exact ⟨Cofan.IsColimit.mk _ (fun t => hz.to_ t.pt) (fun _ j => isEmptyElim j)
    (fun _ _ _ => hz.eq_of_src _ _)⟩

lemma frames_of_disks
    (h : ∀ (m : ℕ), 1 ≤ m → let r := 2*m-1
      ∀ (n : ℕ) (b : Bool), (if b then 0 else 1) < n →
        IsCGWH (power n r) → (∀ j, IsCGWH (Stage n r b j)) → ∀ i, Nonempty (Index n b i) → DiskWedge n r b i) :
    framesStatement := by
  intro m hm r n b hn hp c T α
  obtain ⟨S,g,hg⟩ := geometric_generators (by omega) (by unfold r; omega) c T α
  refine ⟨S,g,hg,fun j => ?_⟩
  cases isEmpty_or_nonempty (Index n b j) with
  | inl h0 => exact empty_colimit (by omega) c _
  | inr hj =>
    obtain ⟨hs,l,hq,hb,hl,e,_,he⟩ := hg
    obtain ⟨hc,_,_,_,v,_,_,_,hv⟩ := he j
    choose d hd using hv
    obtain ⟨hc'⟩ := h m hm n b hn hp c j hj hs l hq hb hl hc d (fun w => (hd w).1)
    apply change_domain (e j)
    refine IsColimit.ofIsoColimit hc' (Cofan.ext (L.mapIso v) (fun w => ?_))
    exact (L.map_comp _ _).symm.trans (hd w).2.symm


open JointGeometry.StableExact JointGeometry.StableWedges JointGeometry.CWReplacement.Specs
open JointGeometry.RelativeExcision.SuspensionPairs
open private sphereStageCW sphereStageCW_space sphereIdentityLoop_fibers
  sphereIdentityLoop_surj_or_point from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact
open private suspensionSpectrum_cw from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Telescope
open private wedgeSpaceDesc wedgeSpace_isCGWH from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges

lemma sphere_model (d : ℕ) (hd : 0 < d) :
    ∃ (A : BasedCW.{0}) (e : A.toBasedSpace ≃ₜ Spaces.sphere d),
      e A.point = (Spaces.sphere d).point := by
  obtain ⟨q,hq,hb,hf⟩ := chart d hd
  let Y := sphereSpectrum.{0}.stage d
  have : T2Space Y := by
    unfold Y
    rw [← sphereStageCW_space]
    exact (sphereStageCW d).hausdorff
  let a := sphereIdentityLoop.{0} d
  let f := fun x => a (hq.surjective x).choose
  have eq (t) : f (q t) = a t := by
    rcases hf _ _ (hq.surjective (q t)).choose_spec with h|h
    · exact congrArg a h
    · exact (GenLoop.boundary a _ ((hb _).mp h)).trans
        (GenLoop.boundary a t ((hb _).mp ((hq.surjective _).choose_spec.symm.trans h))).symm
  have point : f (Spaces.sphere d).point = Y.point :=
    GenLoop.boundary a _ ((hb _).mp (hq.surjective _).choose_spec)
  have : CompactSpace (Spaces.sphere d) :=
    inferInstanceAs (CompactSpace (P202.Cellular.Sphere (d+1)))
  have h : IsHomeomorph f := by
    apply isHomeomorph_iff_continuous_bijective.mpr
    refine ⟨hq.continuous_iff.mpr (by
      rw [show f ∘ q = ⇑a from funext eq]; exact a.val.continuous),?_,?_⟩
    · intro x y
      obtain ⟨s,rfl⟩ := hq.surjective x
      obtain ⟨t,rfl⟩ := hq.surjective y
      rw [eq,eq]
      intro e
      rcases sphereIdentityLoop_fibers d s t e with he|⟨hs,ht⟩
      · rw [he]
      · exact ((hb _).mpr hs).trans ((hb _).mpr ht).symm
    · intro x
      rcases sphereIdentityLoop_surj_or_point d x with rfl|⟨t,rfl⟩
      · exact ⟨_,point⟩
      · exact ⟨_,eq t⟩
  refine ⟨sphereStageCW d,?_⟩
  rw [sphereStageCW_space]
  exact ⟨h.homeomorph.symm, h.homeomorph.symm_apply_eq.mpr point.symm⟩

lemma disk_cw (d : ℕ) (hd : 0 < d) (hs : IsCGWH (Spaces.sphere d)) (j : ℕ) :
    HasCWStructure (F ⟨_,hs⟩ j).obj := by
  let X : Spaces.Objects := ⟨_,hs⟩
  have model (i) : ∃ (A : BasedCW.{0}) (e : A.toBasedSpace ≃ₜ (diskSphere X i).val),
      e A.point = (diskSphere X i).val.point := by
    induction i with
    | zero => exact sphere_model d hd
    | succ i ih =>
      obtain ⟨A,e,he⟩ := ih
      exact ⟨suspensionCW A,suspensionHomeomorph e he,suspensionHomeomorph_point _ _⟩
  obtain ⟨A,e,he⟩ := model j
  exact suspensionSpectrum_cw A e he

variable {J : Type}

def spaceWedge (X : Spaces.Objects.{0}) (J : Type) : Spaces.Objects.{0} :=
  ⟨wedgeSpace (fun _ : J => X.val),wedgeSpace_isCGWH _ (fun _ => X.property)⟩

def inc (X : Spaces.Objects.{0}) (j : J) :=
  freeMap (X := X) (Y := spaceWedge X J) (wedgeInclusion (fun _ => X.val) j)

def strictFreeWedge (X : Spaces.Objects.{0}) (J : Type) :
    IsColimit (Cofan.mk (suspensionSpectrumOf (spaceWedge X J)) (inc X (J := J))) := by
  let desc := fun t : Cofan (fun _ : J => suspensionSpectrumOf X) =>
    (⟨suspensionSpectrumExtension (X := (spaceWedge X J).val)
      (E := t.pt.obj) (wedgeSpaceDesc (X := fun _ : J => X.val)
        (fun j => (t.inj j).hom.level 0))⟩ :
      suspensionSpectrumOf (spaceWedge X J) ⟶ t.pt)
  have fac (t) (j : J) : inc X j ≫ desc t = t.inj j := by
    apply ObjectProperty.hom_ext convenientStages
    exact Triangles.free_ext (X := X.val) (fun _ => rfl)
  refine Cofan.IsColimit.mk _ desc fac ?_
  intro t m hm
  apply ObjectProperty.hom_ext convenientStages
  apply Triangles.free_ext (X := (spaceWedge X J).val)
  intro x
  refine Quot.inductionOn x ?_
  rintro (_|⟨j,x⟩)
  · exact (m.hom.level 0).point_eq.trans ((desc t).hom.level 0).point_eq.symm
  · exact congrArg (fun k : suspensionSpectrumOf X ⟶ t.pt => k.hom.level 0 x)
      ((hm j).trans (fac t j).symm)

lemma stable_free_wedge (X : Spaces.Objects.{0}) (J : Type)
    (hx : HasCWStructure (suspensionSpectrumOf X).obj) :
    Nonempty (IsColimit (Cofan.mk (L.obj (suspensionSpectrumOf (spaceWedge X J)))
      (fun j : J => L.map (inc X j)))) := by
  let E := fun _ : J => suspensionSpectrumOf X
  obtain ⟨h⟩ := JointGeometry.StableWedges.wedgeCoproduct E (fun _ => hx)
  let e := (strictWedgeCoproduct E).coconePointUniqueUpToIso (strictFreeWedge X J)
  refine ⟨IsColimit.ofIsoColimit h (Cofan.ext (L.mapIso e) (fun j => ?_))⟩
  change L.map (convenientWedgeSummand E j) ≫ L.map e.hom = L.map (inc X j)
  rw [← L.map_comp]
  exact congrArg L.map ((strictWedgeCoproduct E).fac _ ⟨j⟩)

open JointGeometry.StableModels

lemma homotopy_inverse {X Y : Spaces.Objects.{0}} (f : BasedMap X.val Y.val)
    (g : BasedMap Y.val X.val)
    (h : (g.comp f).hom.HomotopicRel (BasedMap.id X.val).hom {X.val.point}) :
    L.map (freeMap (X := X) (Y := Y) f) ≫ L.map (freeMap (X := Y) (Y := X) g) =
      𝟙 (L.obj (suspensionSpectrumOf X)) := by
  rw [← L.map_comp,← L.map_id]
  have comp : freeMap (X := X) (Y := Y) f ≫ freeMap (X := Y) (Y := X) g =
      freeMap (X := X) (Y := X) (g.comp f) := by
    apply ObjectProperty.hom_ext convenientStages
    exact Triangles.free_ext (X := X.val) (fun _ => rfl)
  have ident : 𝟙 (suspensionSpectrumOf X) = freeMap (X := X) (Y := X) (.id X.val) := by
    apply ObjectProperty.hom_ext convenientStages
    exact Triangles.free_ext (X := X.val) (fun _ => rfl)
  rw [comp,ident]
  exact localized_maps_eq_of_homotopy (suspensionSpectrumExtensionHomotopy h.some)

def WedgeEquivalence (X : BasedSpace.{0}) {Y : BasedSpace.{0}} (d : J → BasedMap X Y) : Prop :=
  let W := wedgeSpace (fun _ : J => X)
  ∃ (f : BasedMap W Y) (g : BasedMap Y W),
    (∀ j x, f (wedgeInclusion (fun _ : J => X) j x) = d j x) ∧
    (g.comp f).hom.HomotopicRel (BasedMap.id W).hom {W.point} ∧
    (f.comp g).hom.HomotopicRel (BasedMap.id Y).hom {Y.point}

lemma colimit_of_equivalence (X Y : Spaces.Objects.{0}) (d : J → BasedMap X.val Y.val)
    (hx : HasCWStructure (suspensionSpectrumOf X).obj) (h : WedgeEquivalence X.val d) :
    Nonempty (IsColimit (Cofan.mk (L.obj (suspensionSpectrumOf Y))
      (fun j => L.map (freeMap (X := X) (Y := Y) (d j))))) := by
  obtain ⟨hw⟩ := stable_free_wedge X J hx
  obtain ⟨f,g,fac,l,r⟩ := h
  let W := spaceWedge X J
  let e : L.obj (suspensionSpectrumOf W) ≅ L.obj (suspensionSpectrumOf Y) :=
    ⟨L.map (freeMap (X := W) (Y := Y) f), L.map (freeMap (X := Y) (Y := W) g),
      homotopy_inverse (X := W) (Y := Y) f g l,homotopy_inverse (X := Y) (Y := W) g f r⟩
  refine ⟨IsColimit.ofIsoColimit hw (Cofan.ext e (fun j => ?_))⟩
  change L.map (inc X j) ≫ L.map (freeMap (X := W) (Y := Y) f) = L.map _
  rw [← L.map_comp]
  apply congrArg L.map
  apply ObjectProperty.hom_ext convenientStages
  exact Triangles.free_ext (X := X.val) (fac j)

def DiskExcision (n r : ℕ) (b : Bool) (i : ℕ) : Prop :=
  ∀ (hs : IsCGWH (Spaces.sphere (n*r)))
    (labels : (Fin n → Spaces.sphere r) → Spaces.sphere (n*r)),
    IsQuotientMap labels →
    (∀ x, labels x = (Spaces.sphere (n*r)).point ↔ ∃ k, x k = (Spaces.sphere r).point) →
    (∀ x y, labels x = labels y → x = y ∨ labels x = (Spaces.sphere (n*r)).point) →
    let X : Spaces.Objects := ⟨_,hs⟩
    ∀ (d : Index n b i → BasedMap (diskSphere X i).val (mappingCone (step n r b i))),
      (∀ w, DiskMap (X := X) labels w (d w)) → WedgeEquivalence (diskSphere X i).val d

lemma frames_of_excision
    (h : ∀ (n r : ℕ) (b : Bool), (if b then 0 else 1) < n → 0 < r →
      ∀ i, Nonempty (Index n b i) → DiskExcision n r b i) : framesStatement := by
  apply frames_of_disks
  intro m hm r n b hn _ _ i hi hs l hq hb he X hc d hd
  have hr : 0 < r := by unfold r; omega
  exact colimit_of_equivalence (diskSphere X i) ⟨_,hc⟩ d
    (disk_cw _ (Nat.mul_pos (by omega) hr) hs i) (h n r b hn hr i hi hs l hq hb he d hd)

namespace BottomLayer
open Filter

lemma flat {l : List ℕ} (h : wt l = l.length) : l = List.replicate l.length 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [wt,List.length_cons] at h
    have := length_le l
    rw [List.length_cons,List.replicate_succ,show a = 0 by omega]
    exact congrArg (0 :: ·) (ih (by omega))

lemma unique_word (w v : Index n b 0) : w = v := by
  apply Subtype.ext
  have h (x : Index n b 0) : x.val = List.replicate n 0 := by
    have e := x.property.2.1
    rw [flat (l := x.val) (by rw [x.property.1]; omega)]
    rw [show x.val.length = n by omega]
  exact (h w).trans (h v).symm

lemma full (hn : 0 < n) (w : Index n b 0) : b = false := by
  cases b with
  | false => rfl
  | true =>
    have e := w.property.2.1
    have h := flat (l := w.val) (by rw [w.property.1]; omega)
    apply False.elim
    apply w.property.2.2 rfl (List.replicate (n-1) 0)
    rw [h,show w.val.length = n-1+1 by omega,List.replicate_succ]

def axis (z : Sites n) (j : Fin n) := (z.val j).1

lemma distinct (z : Sites n) : allowed false 1 z ↔ Function.Injective (axis z) := by
  have le : (coords z).card ≤ n := by
    simpa [coords,axis]  using! (Finset.card_image_le (s := Finset.univ) (f := axis z))
  have iff : (coords z).card = n ↔ Function.Injective (axis z) := by
    simpa [coords,axis] using! (Finset.card_image_iff (s := Finset.univ) (f := axis z))
  rw [← iff]
  simp only [allowed,Bool.false_eq_true,false_and,or_false]
  omega

abbrev Sorted (n : ℕ) := {z : Sites n // StrictMono (axis z)}
abbrev V (n r : ℕ) := Stage n r false 1
abbrev D (n r : ℕ) := Sorted n × (Fin n → Spaces.sphere r)

def param (p : D n r) : V n r :=
  q ⟨.inl (p.1.val,p.2),(distinct _).mpr p.1.property.injective⟩

lemma param_cont : Continuous (param (n := n) (r := r)) := by
  apply (quotient_q _ _ _ _).continuous.comp
  exact (continuous_inl.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd)).subtype_mk _

lemma param_point (p : D n r) (k : Fin n) (h : p.2 k = (Spaces.sphere r).point) :
    param p = (V n r).point := by
  apply Quot.sound
  exact Quot.sound (Identify.collapse _ _ k h)

def reorder (z : Sites n) (s : Equiv.Perm (Fin n)) : Sites n :=
  ⟨z.val ∘ s,z.property.comp s.injective⟩

lemma sort_strict (z : Sites n) (h : allowed false 1 z) :
    StrictMono (axis (reorder z (Tuple.sort (axis z)))) :=
  (Tuple.monotone_sort _).strictMono_of_injective
    (((distinct z).mp h).comp (Tuple.sort _).injective)

def split (z₀ : Sorted n) : Pieces n r false 1 → D n r
  | ⟨.inl (z,x),h⟩ => (⟨_,sort_strict z h⟩,x ∘ Tuple.sort (axis z))
  | ⟨.inr _,_⟩ => (z₀,fun _ => (Spaces.sphere r).point)

lemma split_eq (hn : 0 < n) (z₀ : Sorted n) :
    param ∘ (split (r := r) z₀) = q := by
  funext p
  rcases p with ⟨p,h⟩
  rcases p with ⟨z,x⟩|u
  · symm
    apply Quot.sound
    exact Quot.sound (Identify.perm z x (Tuple.sort (axis z)))
  · exact param_point _ ⟨0,hn⟩ rfl

def patch (s : Equiv.Perm (Fin n)) :=
  {p : Sites n × (Fin n → Spaces.sphere r) | StrictMono (axis (reorder p.1 s))}

lemma patch_allowed (s : Equiv.Perm (Fin n)) {z : Sites n}
    (h : StrictMono (axis (reorder z s))) : allowed false 1 z := by
  apply (distinct z).mpr
  intro j k e
  have he : s.symm j = s.symm k := by
    apply h.injective
    change axis z (s (s.symm j)) = axis z (s (s.symm k))
    simpa using e
  exact s.symm.injective he

def incl (s : Equiv.Perm (Fin n)) (p : patch (r := r) s) : Pieces n r false 1 :=
  ⟨.inl p.val,patch_allowed s p.property⟩

lemma incl_open (s : Equiv.Perm (Fin n)) :
    IsOpenEmbedding (incl (r := r) s) := by
  have h : Set.MapsTo Sum.inl (patch (r := r) s)
      {u : Raw n (Spaces.sphere r) | allowedRaw false 1 u} :=
    fun _ hp => patch_allowed s hp
  apply IsOpenEmbedding.inl.restrict h
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have c (k) : Continuous (fun v : Sites n × (Fin n → Spaces.sphere r) =>
      axis (reorder v.1 s) k) :=
    ((continuous_apply (s k)).comp (continuous_subtype_val.comp continuous_fst)).fst
  have hh : ∀ᶠ y : Sites n × (Fin n → Spaces.sphere r) in 𝓝 p,
      ∀ j k, j < k → axis (reorder y.1 s) j < axis (reorder y.1 s) k := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases e : j < k
    · exact ((isOpen_lt (c j) (c k)).eventually_mem (hp e)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (e h).elim
  exact hh.mono fun _ h _ _ => h _ _

lemma split_patch (z₀ : Sorted n) (s : Equiv.Perm (Fin n)) :
    Continuous (split (r := r) z₀ ∘ incl s) := by
  have he : split (r := r) z₀ ∘ incl s = fun p : patch (r := r) s =>
      ((⟨reorder p.val.1 s,p.property⟩ : Sorted n),p.val.2 ∘ s) := by
    funext p
    have h : (axis p.val.1) ∘ s = (axis p.val.1) ∘ Tuple.sort (axis p.val.1) :=
      Tuple.comp_sort_eq_comp_iff_monotone.mpr p.property.monotone
    have e : s = Tuple.sort (axis p.val.1) := Equiv.ext fun j =>
      ((distinct _).mp (patch_allowed s p.property)) (congrFun h j)
    apply Prod.ext
    · apply Subtype.ext
      change reorder p.val.1 (Tuple.sort (axis p.val.1)) = reorder p.val.1 s
      rw [← e]
    · exact congrArg (fun u : Equiv.Perm (Fin n) => p.val.2 ∘ u) e.symm
  rw [he]
  refine Continuous.prodMk (Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_pi fun j => ?_) _) _) (continuous_pi fun j => ?_)
  · exact (continuous_apply (s j)).comp (continuous_subtype_val.comp continuous_subtype_val.fst)
  · exact (continuous_apply (s j)).comp continuous_subtype_val.snd

lemma param_quot (hn : 0 < n) (z₀ : Sorted n) : IsQuotientMap (param (n := n) (r := r)) := by
  have hc : Continuous (split (r := r) z₀) := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨⟨z,v⟩|u,h⟩
    · let s := Tuple.sort (axis z)
      let p : patch (r := r) s := ⟨(z,v),sort_strict _ h⟩
      change Tendsto (split z₀) (𝓝 (incl s p)) _
      rw [← (incl_open s).map_nhds_eq,tendsto_map'_iff]
      exact (split_patch z₀ s).continuousAt
    · have f : Set.MapsTo Sum.inr (Set.univ : Set Unit)
          {u : Raw n (Spaces.sphere r) | allowedRaw false 1 u} := fun _ _ => trivial
      have e := IsOpenEmbedding.inr.restrict f isOpen_univ
      change Tendsto (split z₀) (𝓝 (f.restrict _ _ _ ⟨u,trivial⟩)) _
      rw [← e.map_nhds_eq,tendsto_map'_iff]
      exact tendsto_const_nhds
  exact IsQuotientMap.of_comp hc param_cont (by rw [split_eq hn]; exact quotient_q _ _ _ _)

def inOrbit (p : D n r) : Raw n (Spaces.sphere r) → Prop
  | .inl (z,x) => ∃ s : Equiv.Perm (Fin n), z.val = p.1.val.val ∘ s ∧ x = p.2 ∘ s
  | .inr _ => False

lemma param_cases (p p' : D n r) (h : param p = param p') :
    p = p' ∨ (∃ k, p.2 k = (Spaces.sphere r).point) ∧
      (∃ k, p'.2 k = (Spaces.sphere r).point) := by
  have one (u v : D n r) (e : param u = param v)
      (hu : ¬ ∃ k, u.2 k = (Spaces.sphere r).point) : u = v := by
    have inv (x y) (t : Identify n (Spaces.sphere r) x y) : inOrbit u x = inOrbit u y := by
      apply propext
      cases t with
      | collapse z a j hj =>
        refine ⟨?_,fun hf => False.elim hf⟩
        rintro ⟨s,_,rfl⟩
        exact hu ⟨s j,hj⟩
      | perm z a t =>
        constructor
        · rintro ⟨s,hz,ha⟩
          exact ⟨t.trans s,congrArg (· ∘ t) hz,congrArg (· ∘ t) ha⟩
        · rintro ⟨s,hz,ha⟩
          change z.val ∘ t = _ at hz
          exact ⟨t.symm.trans s,funext fun j => by simpa using congrFun hz (t.symm j),
            funext fun j => by simpa using congrFun ha (t.symm j)⟩
    let intoPower : V n r → power n r := Quot.lift image (fun _ _ e => e)
    have hv : inOrbit u (.inl (v.1.val,v.2)) :=
      (congrArg (Quot.lift _ inv) (congrArg intoPower e)).mp ⟨Equiv.refl _,rfl,rfl⟩
    obtain ⟨s,hz,ha⟩ := hv
    have hm : Monotone (axis u.1.val ∘ s) := by
      rw [show axis u.1.val ∘ s = axis v.1.val by unfold axis; rw [hz]; rfl]
      exact v.1.property.monotone
    have es := Tuple.unique_monotone (f := axis u.1.val) («σ» := s) (τ := Equiv.refl _) hm
      u.1.property.monotone
    have hs : s = Equiv.refl _ := Equiv.ext fun j => u.1.property.injective (congrFun es j)
    rw [hs] at hz ha
    exact Prod.ext (Subtype.ext (Subtype.ext hz.symm)) ha.symm
  by_cases a : ∃ k, p.2 k = (Spaces.sphere r).point
  · by_cases a' : ∃ k, p'.2 k = (Spaces.sphere r).point
    · exact Or.inr ⟨a,a'⟩
    · exact Or.inl (one _ _ h.symm a').symm
  · exact Or.inl (one _ _ h a)

lemma zero_small : Subsingleton (Stage n r false 0) := by
  have e (x : Stage n r false 0) : x = (Stage n r false 0).point := by
    obtain ⟨⟨a,h⟩,rfl⟩ := (quotient_q n r false 0).surjective x
    rcases a with ⟨z,v⟩|_
    · have le : (coords z).card ≤ n := by
        simpa [coords] using (Finset.card_image_le (s := Finset.univ) (f := fun j => (z.val j).1))
      rcases h with h|⟨h,_⟩
      · omega
      · contradiction
    · rfl
  exact ⟨fun x y => (e x).trans (e y).symm⟩

abbrev C (n r : ℕ) := mappingCone (step n r false 0)
abbrev gen (p : D n r) : C n r := coneInclusion (step n r false 0) (param p)

lemma gen_quot (hn : 0 < n) (z₀ : Sorted n) :
    IsQuotientMap (gen (n := n) (r := r)) ∧ Function.Injective (coneInclusion (step n r false 0)) := by
  let f := step n r false 0
  let g := Cofiber.glue f (BasedMap.id (V n r)) (ContinuousMap.const _ (V n r).point)
    (fun x => by rw [zero_small.elim x (Stage n r false 0).point]; rfl)
    (fun _ => rfl) (fun _ => rfl)
  have l : Function.LeftInverse g (coneInclusion f) := fun _ => rfl
  have u : Function.RightInverse g (coneInclusion f) := by
    intro y
    refine Cofiber.coneInd f (P := fun y => coneInclusion f (g y) = y) (fun _ => rfl) ?_ y
    intro t x
    rw [zero_small.elim x (Stage n r false 0).point,coneCylinder_point,g.point_eq,
      (coneInclusion _).point_eq]
  let e : V n r ≃ₜ C n r := ⟨⟨_,_,l,u⟩,(coneInclusion f).hom.continuous,g.hom.continuous⟩
  exact ⟨e.isQuotientMap.comp (param_quot hn z₀),l.injective⟩

def blend (z₀ : Sorted n) (t : I) (z : Sorted n) : Sorted n := by
  let v := fun j => (1-(t : ℝ)) • z₀.val.val j + (t : ℝ) • z.val.val j
  have h : StrictMono (fun j => (v j).1) := by
    intro j k hj
    have a : (z₀.val.val j).1 < (z₀.val.val k).1 := z₀.property hj
    have b : (z.val.val j).1 < (z.val.val k).1 := z.property hj
    change (1-(t : ℝ)) * (z₀.val.val j).1 + (t : ℝ) * (z.val.val j).1 <
      (1-(t : ℝ)) * (z₀.val.val k).1 + (t : ℝ) * (z.val.val k).1
    rcases (show 0 ≤ (t : ℝ) from t.property.1).eq_or_lt with e|e
    · simpa [← e] using a
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left a.le (sub_nonneg.mpr t.property.2))
      (mul_lt_mul_of_pos_left b e)
  exact ⟨⟨v,fun _ _ e => h.injective (congrArg Prod.fst e)⟩,h⟩

lemma blend_cont (z₀ : Sorted n) : Continuous (Function.uncurry (blend z₀)) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  have c : Continuous (fun p : I × Sorted n => p.2.val.val j) :=
    (continuous_apply j).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  exact ((continuous_const.sub continuous_fst.subtype_val).smul continuous_const).add
    (continuous_fst.subtype_val.smul c)

lemma gen_point (p : D n r) (h : ∃ k, p.2 k = (Spaces.sphere r).point) :
    gen p = (C n r).point := by
  obtain ⟨k,hk⟩ := h
  exact (congrArg (coneInclusion _) (param_point p k hk)).trans (coneInclusion _).point_eq

lemma retract (hn : 0 < n) (z₀ : Sorted n) (X : BasedSpace.{0})
    (l : (Fin n → Spaces.sphere r) → X)
    (hq : IsQuotientMap l) (hb : ∀ x, l x = X.point ↔ ∃ k, x k = (Spaces.sphere r).point)
    (d : BasedMap X (C n r)) (hd : ∀ x, d (l x) = gen (z₀,x)) :
    ∃ g : BasedMap (C n r) X, Function.LeftInverse g d ∧
      (d.comp g).hom.HomotopicRel (BasedMap.id (C n r)).hom {(C n r).point} := by
  obtain ⟨h,inj⟩ := gen_quot (r := r) hn z₀
  let pick := fun y => (h.surjective y).choose
  have rel (p : D n r) := param_cases (pick (gen p)) p (inj (h.surjective _).choose_spec)
  let k := fun y => l (pick y).2
  have eq (p) : k (gen p) = l p.2 := by
    rcases rel p with e|⟨e,e'⟩
    · unfold k; rw [e]
    · exact ((hb _).mpr e).trans ((hb _).mpr e').symm
  let p₀ : D n r := (z₀,fun _ => (Spaces.sphere r).point)
  have bp : gen p₀ = (C n r).point := gen_point _ ⟨⟨0,hn⟩,rfl⟩
  have ck : Continuous k := h.continuous_iff.mpr (by
    rw [show k ∘ gen = l ∘ Prod.snd from funext eq]; exact hq.continuous.comp continuous_snd)
  let g : BasedMap (C n r) X :=
    ⟨⟨k,ck⟩,by change k (C n r).point = X.point; rw [← bp,eq]; exact (hb _).mpr ⟨⟨0,hn⟩,rfl⟩⟩
  refine ⟨g,?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := hq.surjective x
    rw [hd]
    exact eq _
  let F := fun (t : I) (p : D n r) => gen (blend z₀ t p.1,p.2)
  let H := fun p : I × C n r => F p.1 (pick p.2)
  have val (t : I) (p : D n r) : H (t,gen p) = F t p := by
    change F t (pick (gen p)) = _
    rcases rel p with e|⟨e,e'⟩
    · rw [e]
    · exact (gen_point (blend z₀ t (pick (gen p)).1,(pick (gen p)).2) e).trans
        (gen_point (blend z₀ t p.1,p.2) e').symm
  have hc : Continuous H := by
    apply h.continuous_lift_prod_right
    simp only [val]
    exact h.continuous.comp (((blend_cont z₀).comp
      (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  refine ⟨⟨⟨⟨H,hc⟩,?_,?_⟩,?_⟩⟩
  · intro y
    obtain ⟨p,rfl⟩ := h.surjective y
    change H (0,gen p) = d (k (gen p))
    rw [val,eq,hd]
    have e : blend z₀ 0 p.1 = z₀ := by
      apply Subtype.ext
      apply Subtype.ext
      funext j
      simp [blend]
    unfold F
    rw [e]
  · intro y
    obtain ⟨p,rfl⟩ := h.surjective y
    change H (1,gen p) = gen p
    rw [val]
    have e : blend z₀ 1 p.1 = p.1 := by
      apply Subtype.ext
      apply Subtype.ext
      funext j
      simp [blend]
    unfold F
    rw [e]
  · rintro t y (rfl : y = (C n r).point)
    change H (t,(C n r).point) = (d.comp g) (C n r).point
    rw [(d.comp g).point_eq,← bp,val,bp]
    exact gen_point _ ⟨⟨0,hn⟩,rfl⟩

lemma bottom (hn : 0 < n) (w : Index n b 0) : DiskExcision n r b 0 := by
  obtain rfl := full hn w
  intro hs l hq hb _ X d hd
  obtain ⟨a,ha⟩ := hd w
  let t : Fin 0 → I := Fin.elim0
  obtain ⟨z,hz,he⟩ := ha t
  have strict : StrictMono (axis z) := by
    have fixed (j : Fin n) : j ∉ Set.range a.moving := by
      rintro ⟨k,_⟩
      exact Fin.elim0 k
    intro j k hj
    have e : a.col j < a.col k := lt_of_le_of_ne (a.sorted hj.le)
      (fun eq => fixed k ((a.moves k).mpr ⟨j,hj,eq⟩))
    unfold axis
    rw [hz.2.1 j (fixed j),hz.2.1 k (fixed k)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast Fin.lt_def.mp e) (by norm_num)
  let z₀ : Sorted n := ⟨z,strict⟩
  have hrad : radius t ≤ 1/2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)).mpr
    exact fun k => Fin.elim0 k
  have comp (x) : d w (l x) = gen (z₀,x) := by
    obtain ⟨_,e⟩ := (he x).1 hrad
    exact e
  obtain ⟨g,hl,hr⟩ := retract hn z₀ X.val l hq hb (d w) comp
  let W := wedgeSpace (fun _ : Index n false 0 => X.val)
  let f : BasedMap W (C n r) := wedgeSpaceDesc (X := fun _ => X.val) d
  let j : BasedMap X.val W := wedgeInclusion (fun _ => X.val) w
  refine ⟨f,j.comp g,fun _ _ => rfl,?_,hr⟩
  have eq : (j.comp g).comp f = BasedMap.id W := by
    apply BasedMap.ext
    intro y
    refine Quot.inductionOn y ?_
    rintro (_|⟨v,x⟩)
    · exact ((j.comp g).comp f).point_eq
    · rw [unique_word v w]
      exact congrArg j (hl x)
  rw [eq]
  exact ContinuousMap.HomotopicRel.refl _

end BottomLayer

/-- Only positive codimension, with at least two sites and a nonempty indexing
type, remains after removing stationary steps and the chamber calculation. -/
lemma frames_of_positive
    (h : ∀ (n r : ℕ) (b : Bool), 1 < n → 0 < r →
      ∀ i, 0 < i → i < n → Nonempty (Index n b i) → DiskExcision n r b i) :
    framesStatement := by
  apply frames_of_excision
  intro n r b hn hr i hi
  obtain ⟨w⟩ := hi
  by_cases hz : i = 0
  · subst i
    exact BottomLayer.bottom (by omega) w
  have pos : 0 < w.val.length := by
    apply List.length_pos_iff.mpr
    intro e
    have h0 := w.property.1
    rw [e,wt] at h0
    omega
  have := w.property.2.1
  exact h n r b (by omega) hr i (by omega) (by omega) ⟨w⟩

end IndexGeometry.TOP05.JamesWeights.Columns
end

noncomputable section
open JointGeometry.Spectra.Specs Topology Filter
open scoped unitInterval
namespace IndexGeometry.TOP05.JamesWeights.Columns
open Insertion JamesSplittingSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n r i : ℕ} {b : Bool} {w : Index n b i}


/-! ### Horizontal deviations, clearances, and uniqueness of the ordered tube -/

section
namespace Layout
variable (a : Layout w)

def group (c : Fin w.val.length) := Finset.univ.filter fun j => a.col j = c
lemma group_ne (c) : (a.group c).Nonempty :=
  Finset.card_pos.mp (by unfold group; rw [a.sizes]; omega)

def first (c) := (a.group c).min' (a.group_ne c)
@[simp] lemma col_first (c) : a.col (a.first c) = c :=
  (Finset.mem_filter.mp ((a.group c).min'_mem _)).2
lemma first_le (j) : a.first (a.col j) ≤ j :=
  Finset.min'_le _ _ (by simp [group])
lemma first_fixed (c) : a.first c ∉ Set.range a.moving := by
  rw [a.moves]
  rintro ⟨k,hk,e⟩
  have h := a.first_le k
  rw [e,a.col_first] at h
  exact hk.not_ge h

abbrev Cloud (n : ℕ) := Fin n → ℝ × ℝ
def base (z : Cloud n) (c) := (z (a.first c)).1
def dev (z : Cloud n) (j) := (z j).1 - a.base z (a.col j)
def vec (z : Cloud n) (l) := a.dev z (a.moving l)
def spanX (z : Cloud n) := 2 * ‖a.vec z‖
lemma dev_bound (z : Cloud n) (j) : |a.dev z j| ≤ ‖a.vec z‖ := by
  by_cases h : j ∈ Set.range a.moving
  · obtain ⟨k,rfl⟩ := h
    exact norm_le_pi_norm (a.vec z) k
  · have e : a.first (a.col j) = j := le_antisymm (a.first_le j)
      (le_of_not_gt fun ht => h ((a.moves j).mpr ⟨_,ht,a.col_first _⟩))
    simp [dev,base,e]

def test : Option (Fin n × Fin n) → Cloud n → ℝ
  | none,_ => 1
  | some (j,k),z =>
    if a.col j < a.col k then (a.base z (a.col k) - a.base z (a.col j))/4
    else if a.col j = a.col k ∧ j < k then (z k).2 - (z j).2 else 1

def gap (z : Cloud n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p => a.test p z)

@[fun_prop] lemma gap_cont : Continuous a.gap := by
  refine Continuous.finset_inf'_apply (f := a.test) _ ?_
  rintro (_|⟨j,k⟩) _
  · exact continuous_const
  · change Continuous (fun z => a.test (some (j,k)) z)
    simp only [test,base]
    split
    · fun_prop
    · split <;> fun_prop

@[fun_prop] lemma span_cont : Continuous a.spanX := by
  unfold spanX vec dev base
  fun_prop

lemma gap_le (z : Cloud n) (p) : a.gap z ≤ a.test p z :=
  Finset.inf'_le _ (Finset.mem_univ _)
lemma gap_x (z : Cloud n) {c d} (e : c < d) :
    4 * a.gap z ≤ a.base z d - a.base z c := by
  have h := a.gap_le z (some (a.first c,a.first d))
  simp only [test,col_first,ite_eq_left e] at h
  linarith
lemma gap_y (z : Cloud n) {j k} (e : a.col j = a.col k) (h : j < k) :
    a.gap z ≤ (z k).2 - (z j).2 := by
  simpa only [test,ite_eq_right (not_lt_of_ge e.ge),ite_eq_left (And.intro e h)] using
    a.gap_le z (some (j,k))

lemma gap_pos {z : Cloud n} (hx : StrictMono (a.base z))
    (hy : ∀ j k, a.col j = a.col k → j < k → (z j).2 < (z k).2) : 0 < a.gap z := by
  rw [gap,Finset.lt_inf'_iff]
  rintro (_|⟨j,k⟩) _
  · exact zero_lt_one
  · simp only [test]
    split
    · exact div_pos (sub_pos.mpr (hx ‹_›)) (by norm_num)
    · split
      · exact sub_pos.mpr (hy _ _ ‹_ ∧ _›.1 ‹_ ∧ _›.2)
      · exact zero_lt_one

lemma base_mono {z : Cloud n} (h : 0 < a.gap z) : StrictMono (a.base z) :=
  fun _ _ e => by linarith [a.gap_x z e]

lemma flat_eq {z : Cloud n} (h : a.spanX z ≤ 0) (j) : (z j).1 = a.base z (a.col j) := by
  have v := abs_le.mp (a.dev_bound z j)
  unfold dev at v
  unfold spanX at h
  linarith

lemma not_leader {z : Sites n} (hb : b = true) (hz : a.spanX z.val ≤ 0)
    (hg : 0 ≤ a.gap z.val) : ¬ Leader z := by
  rintro ⟨j,hj⟩
  have hh : 0 < w.val.length := lt_of_le_of_lt (Nat.zero_le _) (a.col j).isLt
  let c : Fin w.val.length := ⟨0,hh⟩
  have size : 1 < (a.group c).card := by
    unfold group
    rw [a.sizes]
    have h : w.val.get c ≠ 0 := by
      intro e
      apply w.property.2.2 hb w.val.tail
      refine (List.cons_head_tail (List.ne_nil_of_length_pos hh)).symm.trans (congrArg (· :: w.val.tail) ?_)
      rw [List.head_eq_getElem_zero]; exact e
    omega
  obtain ⟨k,hk,ne⟩ := Finset.exists_mem_ne size j
  have e := (Finset.mem_filter.mp hk).2
  have h := hj k ne
  rw [a.flat_eq hz,a.flat_eq hz,e] at h
  rcases (show c ≤ a.col j from Nat.zero_le _).eq_or_lt with he|he
  · rw [he] at h; exact lt_irrefl _ h
  · linarith [a.gap_x z.val he]


lemma coords_flat {z : Sites n} (h : a.spanX z.val ≤ 0) :
    coords z = Finset.univ.image (a.base z.val) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,(a.flat_eq h j).symm⟩
  · intro hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨a.first c,Finset.mem_univ _,rfl⟩

lemma flat_not_old {z : Sites n} (h : a.spanX z.val ≤ 0)
    (hg : 0 ≤ a.gap z.val) : ¬ allowed b i z := by
  rintro (e|⟨hb,hl⟩)
  · rw [a.coords_flat h] at e
    have hle := Finset.card_image_le (s := Finset.univ) (f := a.base z.val)
    rw [Finset.card_univ,Fintype.card_fin] at hle
    have := w.property.2.1
    omega
  · exact a.not_leader hb h hg hl

lemma tube_pos {z : Sites n} (h : a.spanX z.val ≤ a.gap z.val)
    (hz : allowed b (i+1) z) : 0 < a.gap z.val := by
  by_contra! e
  have hg : 0 ≤ a.gap z.val := le_trans (by unfold spanX; positivity) h
  have hf := h.trans e
  have hc : n < (coords z).card + (i+1) := hz.resolve_right fun he =>
    a.not_leader he.1 hf hg he.2
  have hi : Function.Injective (a.base z.val) := by
    rw [a.coords_flat hf] at hc
    apply Set.injOn_univ.mp
    rw [← Finset.coe_univ]
    apply Finset.card_image_iff.mp
    apply le_antisymm Finset.card_image_le
    rw [Finset.card_univ,Fintype.card_fin]
    have := w.property.2.1
    omega
  apply not_lt_of_ge e
  apply a.gap_pos
  · exact Monotone.strictMono_of_injective (monotone_iff_forall_lt.mpr
      fun _ _ lt => by linarith [a.gap_x z.val lt]) hi
  · intro j k he lt
    apply lt_of_le_of_ne (by linarith [a.gap_y z.val he lt])
    intro eq
    exact lt.ne (z.property (Prod.ext (by rw [a.flat_eq hf,a.flat_eq hf,he]) eq))

def Tube (z : Cloud n) := 0 < a.gap z ∧ a.spanX z ≤ a.gap z

lemma sep {z : Cloud n} (h : a.Tube z) {j k : Fin n} (e : a.col j < a.col k) :
    3 * a.gap z ≤ (z k).1 - (z j).1 := by
  have x := abs_le.mp (a.dev_bound z j)
  have y := abs_le.mp (a.dev_bound z k)
  have l := h.2
  unfold spanX at l
  unfold dev at x y
  linarith [a.gap_x z e]

lemma near {z : Cloud n} (h : a.Tube z) {j k : Fin n} (e : a.col j = a.col k) :
    (z k).1 - (z j).1 ≤ a.gap z := by
  have x := abs_le.mp (a.dev_bound z j)
  have y := abs_le.mp (a.dev_bound z k)
  have l := h.2
  unfold spanX at l
  unfold dev at x y
  rw [e] at x
  linarith


lemma overlap_le {v : Index n b i} (d : Layout v) {z : Cloud n}
    (s : Equiv.Perm (Fin n)) (h : a.Tube z) (hd : d.Tube (z ∘ s))
    (le : a.gap z ≤ d.gap (z ∘ s)) : w = v ∧ s = Equiv.refl _ := by

  have len : w.val.length = v.val.length := by
    have := w.property.2.1
    have := v.property.2.1
    omega
  have mono (j k : Fin n) (e : d.col j < d.col k) : a.col (s j) < a.col (s k) := by
    have big := d.sep hd e
    simp only [Function.comp_apply] at big
    rcases lt_trichotomy (a.col (s j)) (a.col (s k)) with l|l|l
    · exact l
    · linarith [a.near h l,h.1]
    · linarith [a.sep h l,h.1]
  let f := fun c => a.col (s (d.first c))
  have mf : StrictMono f := fun c c' e => mono _ _ (by simpa)
  have idf : (fun c => Fin.cast len (f c)) = id :=
    StrictMono.eq_id (fun _ _ e => mf e)
  have rank (j : Fin n) : a.col (s j) = f (d.col j) := by
    let c := Fin.cast len (a.col (s j))
    have fc : f c = a.col (s j) := Fin.ext (congrArg (fun j : Fin v.val.length => j.val) (congrFun idf c))
    rcases lt_trichotomy c (d.col j) with l|l|l
    · exact ((mono (d.first c) j (by rwa [d.col_first])).ne fc).elim
    · rw [← l,fc]
    · exact ((mono j (d.first c) (by rwa [d.col_first])).ne fc.symm).elim
  have ms : StrictMono s := by
    intro j k e
    rcases (d.sorted e.le).eq_or_lt with l|l
    · have ce : a.col (s k) = a.col (s j) := by rw [rank,rank,l]
      refine lt_of_not_ge fun he => ?_
      have y := a.gap_y z ce (he.lt_of_ne (s.injective.ne e.ne.symm))
      have y' := d.gap_y (z ∘ s) l e
      simp only [Function.comp_apply] at y'
      linarith [h.1]
    · exact lt_of_not_ge fun he => (mono j k l).not_ge (a.sorted he)
  have es : s = Equiv.refl _ := Equiv.ext fun j => congrFun ms.eq_id j
  subst s
  refine ⟨Subtype.ext (List.ext_getElem len ?_),rfl⟩
  intro j hj hk
  let c : Fin v.val.length := ⟨j,hk⟩
  have eq : a.group (f c) = d.group c := by
    ext k
    simp only [group,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (iff_of_eq (congrArg (· = f c) (rank k))).trans mf.injective.eq_iff
  have e := congrArg Finset.card eq
  unfold group at e
  rw [a.sizes,d.sizes] at e
  have ef : f c = ⟨j,hj⟩ := Fin.ext (congrArg (fun j : Fin v.val.length => j.val) (congrFun idf c))
  rw [ef] at e
  exact Nat.succ.inj e

lemma overlap {v : Index n b i} (d : Layout v) {z : Cloud n}
    (s : Equiv.Perm (Fin n)) (h : a.Tube z) (hd : d.Tube (z ∘ s)) :
    w = v ∧ s = Equiv.refl _ := by
  rcases le_total (a.gap z) (d.gap (z ∘ s)) with l|l
  · exact a.overlap_le d s h hd l
  · have e : (z ∘ s) ∘ s.symm = z := by funext j; simp
    obtain ⟨eq,es⟩ := d.overlap_le a s.symm hd (by rwa [e]) (by rwa [e])
    exact ⟨eq.symm,by simpa using congrArg Equiv.symm es⟩


lemma tube_inj {z : Cloud n} (h : a.Tube z) : Function.Injective z := by
  have ne (j k) (e : j < k) : z j ≠ z k := by
    intro eq
    rcases (a.sorted e.le).eq_or_lt with l|l
    · have := a.gap_y z l e
      rw [eq] at this
      linarith [h.1]
    · have := a.sep h l
      rw [eq] at this
      linarith [h.1]
  intro j k eq
  exact le_antisymm (le_of_not_gt (fun e => ne _ _ e eq.symm))
    (le_of_not_gt (fun e => ne _ _ e eq))

lemma tube_coords {z : Sites n} (_h : a.Tube z.val) :
    (Finset.univ.image (a.base z.val)) ⊆ coords z := by
  intro x hx
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨a.first c,Finset.mem_univ _,rfl⟩

lemma tube_new {z : Sites n} (h : a.Tube z.val) : allowed b (i+1) z := by
  have hle := Finset.card_le_card (a.tube_coords h)
  rw [Finset.card_image_of_injective _ (a.base_mono h.1).injective,
    Finset.card_univ,Fintype.card_fin] at hle
  have := w.property.2.1
  exact Or.inl (by omega)

lemma tube_old {z : Sites n} (h : a.Tube z.val) :
    allowed b i z ↔ 0 < a.spanX z.val := by
  refine ⟨fun e => lt_of_not_ge (fun l => a.flat_not_old l h.1.le e),fun p => Or.inl ?_⟩
  have hs : Finset.univ.image (a.base z.val) ⊂ coords z := by
    refine ⟨a.tube_coords h,fun sub => p.not_ge ?_⟩
    have hv : a.vec z.val = 0 := by
      ext k
      let j := a.moving k
      have hx := sub (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hx
      have ht : (z.val (a.first c)).1 = (z.val j).1 := hc
      rcases lt_trichotomy c (a.col j) with l|l|l
      · have := a.sep h (j := a.first c) (k := j) (by rwa [col_first])
        linarith [h.1]
      · exact sub_eq_zero.mpr (by rw [← l] at *; exact hc.symm)
      · have := a.sep h (k := a.first c) (j := j) (by rwa [col_first])
        linarith [h.1]
    simp [spanX,hv]
  have ht := Finset.card_lt_card hs
  rw [Finset.card_image_of_injective _ (a.base_mono h.1).injective,
    Finset.card_univ,Fintype.card_fin] at ht
  have := w.property.2.1
  omega

end Layout
end

/-! ### Sorting the sites on the new strata -/

section
namespace Tubes
open Layout

def vertical (z : Sites n) (x : ℝ) :=
  Finset.univ.filter fun j => (z.val j).1 = x

lemma columns {z : Sites n} (_hn : 0 < n)
    (h : allowed b (i+1) z) (ho : ¬ allowed b i z) :
    ∃ (w : Index n b i) (x : Fin w.val.length → ℝ), StrictMono x ∧
      ∀ k, (vertical z (x k)).card = w.val.get k + 1 := by
  have hn' : ¬ (b = true ∧ Leader z) := fun e => ho (.inr e)
  have he : (coords z).card + i = n := by
    have := h.resolve_right hn'
    have : ¬ n < (coords z).card + i := fun e => ho (.inl e)
    omega
  let m := (coords z).card
  let x : Fin m ↪o ℝ := (coords z).orderEmbOfFin rfl
  have img : Finset.univ.image x = coords z := Finset.image_orderEmbOfFin_univ _ _
  have ne (k) : 0 < (vertical z (x k)).card := by
    have hk : x k ∈ coords z := by rw [← img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hk
    exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let l := List.ofFn fun k => (vertical z (x k)).card - 1
  have len : l.length = m := List.length_ofFn
  let y : Fin l.length → ℝ := fun k => x (Fin.cast len k)
  have hy : StrictMono y := fun _ _ e => x.strictMono e
  have sizes (k : Fin l.length) : (vertical z (y k)).card = l.get k + 1 := by
    simp only [l,List.get_eq_getElem,List.getElem_ofFn]
    exact (Nat.sub_add_cancel (ne _)).symm
  have cover : Finset.univ.image y = coords z := by
    rw [← img]
    ext v
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun ⟨k,e⟩ => ⟨_,e⟩,fun ⟨k,e⟩ => ⟨Fin.cast len.symm k,by simpa [y] using e⟩⟩
  have wt' : wt l = n := by
    rw [← sum_slots]
    simp_rw [← sizes]
    rw [← Finset.sum_image hy.injective.injOn (f := fun u => (vertical z u).card),cover]
    simpa [vertical,coords] using
      (Finset.card_eq_sum_card_image (fun j => (z.val j).1) Finset.univ).symm
  refine ⟨⟨l,wt',by rw [len]; exact he,?_⟩,y,hy,sizes⟩
  intro hb t ht
  have lenpos : 0 < l.length := by rw [ht]; simp
  let c : Fin l.length := ⟨0,lenpos⟩
  have hc : l.get c = 0 := by
    change l[0] = 0
    simp [ht]
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp ((sizes c).trans (by rw [hc]))
  apply hn'
  refine ⟨hb,j,fun k hk => ?_⟩
  have ej : (z.val j).1 = y c :=
    (Finset.mem_filter.mp (show j ∈ vertical z (y c) by rw [hj]; simp)).2
  rw [ej]
  have mem : (z.val k).1 ∈ coords z := Finset.mem_image_of_mem _ (Finset.mem_univ k)
  rw [← cover] at mem
  obtain ⟨p,_,ep⟩ := Finset.mem_image.mp mem
  rw [← ep]
  apply hy
  refine lt_of_le_of_ne (show c ≤ p from Nat.zero_le _) ?_
  intro e
  rw [← e] at ep
  have : k ∈ vertical z (y c) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ep.symm⟩
  exact hk (Finset.mem_singleton.mp (hj ▸ this : k ∈ ({j} : Finset _)))

lemma order_vertical (z : Sites n) (a : Layout w) (x : Fin w.val.length → ℝ)
    (hx : StrictMono x) (hs : ∀ k, (vertical z (x k)).card = w.val.get k + 1) :
    ∃ s : Equiv.Perm (Fin n), (∀ j, (z.val (s j)).1 = x (a.col j)) ∧
      ∀ j k, a.col j = a.col k → j < k → (z.val (s j)).2 < (z.val (s k)).2 := by
  let ys := fun c => (vertical z (x c)).image (fun j => (z.val j).2)
  have card (c) : (ys c).card = (a.group c).card := by
    unfold ys group
    rw [Finset.card_image_iff.mpr _,hs,a.sizes]
    intro j hj k hk he
    exact z.property (Prod.ext ((Finset.mem_filter.mp hj).2.trans
      (Finset.mem_filter.mp hk).2.symm) he)
  let y (c) := ((a.group c).orderIsoOfFin rfl).symm.trans ((ys c).orderIsoOfFin (card c))
  let slot (j) : a.group (a.col j) := ⟨j,by simp [group]⟩
  have e (j) : ∃ k, (z.val k).1 = x (a.col j) ∧ (z.val k).2 = (y _ (slot j)).val := by
    obtain ⟨k,hk,ek⟩ := Finset.mem_image.mp (y _ (slot j)).property
    exact ⟨k,(Finset.mem_filter.mp hk).2,ek⟩
  choose s h using e
  have lt (j k) (eq : a.col j = a.col k) (l : j < k) :
      (z.val (s j)).2 < (z.val (s k)).2 := by
    rw [(h j).2,(h k).2]
    have lift (c d) (u : a.group c) (v : a.group d) (ec : c = d) (el : u.val < v.val) :
        (y c u).val < (y d v).val := by
      subst d
      exact (y c).strictMono el
    exact lift _ _ _ _ eq l
  have inj : Function.Injective s := by
    intro j k eq
    have he := (h j).1
    rw [eq,(h k).1] at he
    have ec := hx.injective he
    rcases lt_trichotomy j k with l|l|l
    · exact ((lt _ _ ec.symm l).ne (by rw [eq])).elim
    · exact l
    · exact ((lt _ _ ec l).ne (by rw [eq])).elim
  exact ⟨Equiv.ofBijective s (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨inj,rfl⟩),
    fun j => (h j).1,lt⟩

lemma cover {z : Sites n} (_hn : 0 < n) (h : allowed b (i+1) z) (ho : ¬ allowed b i z)
    (A : ∀ w : Index n b i, Layout w) :
    ∃ w s, (A w).spanX (z.val ∘ (s : Equiv.Perm (Fin n))) < (A w).gap (z.val ∘ s) := by
  obtain ⟨w,x,hx,hs⟩ := columns _hn h ho
  obtain ⟨s,ex,ey⟩ := order_vertical z (A w) x hx hs
  have e : (A w).base (z.val ∘ s) = x := by funext c; simp [base,ex]
  have ev : (A w).vec (z.val ∘ s) = 0 := by ext j; simp [vec,dev,ex,e]
  refine ⟨w,s,?_⟩
  rw [spanX,ev,norm_zero,mul_zero]
  exact (A w).gap_pos (by rwa [e]) ey
end Tubes
end

/-! ### Radial coordinates and extension along the cone cylinder -/

section
namespace Tubes
abbrev Cube (i : ℕ) := Fin i → I
def off (t : Cube i) (j : Fin i) : ℝ := (t j : ℝ) - 1/2

lemma rad (t : Cube i) : radius t = 2 * ‖off t‖ := by
  have e : (fun j => 2 * (t j : ℝ) - 1) = (2 : ℝ) • off t := by
    ext j
    simp only [Pi.smul_apply,off,smul_eq_mul]
    ring
  rw [radius,e,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]

lemma rad_nn (t : Cube i) : 0 ≤ radius t := norm_nonneg _

abbrev clip := Set.projIcc (0:ℝ) 1 zero_le_one

def encode (v : Fin i → ℝ) (D : ℝ) : Cube i := fun j => clip (v j / D + 1/2)
lemma encode_off {v : Fin i → ℝ} {D : ℝ} (hd : 0 < D) (hv : 2*‖v‖ ≤ D) :
    off (encode v D) = D⁻¹ • v := by
  funext j
  have h := abs_le.mp (show |v j| ≤ ‖v‖ from norm_le_pi_norm v j)
  have lo : -(1/2) ≤ v j / D := (le_div_iff₀ hd).mpr (by linarith)
  have hi : v j / D ≤ 1/2 := (div_le_iff₀ hd).mpr (by linarith)
  have e : v j / D + 1/2 ∈ I := ⟨by linarith,by linarith⟩
  have he : (clip (v j / D + 1/2) : ℝ) = v j / D + 1/2 :=
    congrArg Subtype.val (Set.projIcc_val _ (⟨_,e⟩ : I))
  simp only [off,encode,he,Pi.smul_apply,smul_eq_mul]
  ring

lemma encode_rad {v : Fin i → ℝ} {D : ℝ} (hd : 0 < D) (hv : 2*‖v‖ ≤ D) :
    radius (encode v D) = 2*‖v‖ / D := by
  rw [rad,encode_off hd hv,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le]
  ring

lemma off_inj : Function.Injective (off (i := i)) := by
  intro t u e
  funext j
  exact Subtype.ext (sub_left_inj.mp (congrFun e j))

lemma encode_one (t : Cube i) : encode (off t) 1 = t := by
  apply off_inj
  rw [encode_off zero_lt_one (by rw [← rad]; exact radius_le _),inv_one,one_smul]

@[fun_prop] lemma encode_cont {D : Type} [TopologicalSpace D] {v : D → Fin i → ℝ} {s : D → ℝ}
    (hv : Continuous v) (hs : Continuous s) (hp : ∀ p, 0 < s p) :
    Continuous (fun p => encode (v p) (s p)) := by
  exact continuous_pi fun j => continuous_projIcc.comp
    ((((continuous_apply j).comp hv).div hs (fun p => (hp p).ne')).add continuous_const)

def collar (t : Cube i) : I := clip (2 * radius t - 1)
lemma collar_cont : Continuous (collar (i := i)) :=
  continuous_projIcc.comp ((continuous_const.mul radius_cont).sub continuous_const)
lemma collar_zero {t : Cube i} (h : radius t ≤ 1/2) : collar t = 0 :=
  Set.projIcc_of_le_left zero_le_one (by linarith)
lemma collar_height {t : Cube i} (h : 1/2 ≤ radius t) : collar t = height t h :=
  Set.projIcc_val zero_le_one (height t h)
lemma collar_one {t : Cube i} (h : radius t = 1) : collar t = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)

def push (t : Cube i) (s : I) := encode (off t) (max (radius t) (1-(s:ℝ)))

lemma push_cont {D : Type} [TopologicalSpace D] {t : D → Cube i} {s : D → I}
    (ht : Continuous t) (hs : Continuous s) (hp : ∀ p, 0 < radius (t p) ∨ s p ≠ 1) :
    Continuous (fun p => push (t p) (s p)) := by
  refine encode_cont (v := fun p => off (t p)) ?_
    ((radius_cont.comp ht).max (continuous_const.sub hs.subtype_val)) ?_
  · unfold off; fun_prop
  · intro p
    rcases hp p with h|h
    · exact lt_max_of_lt_left h
    · exact lt_max_of_lt_right (sub_pos.mpr ((s p).property.2.lt_of_ne
        (fun e => h (Subtype.ext e))))

lemma push_zero (t : Cube i) : push t 0 = t := by
  unfold push
  rw [show ((0:I):ℝ) = 0 by rfl,sub_zero,max_eq_right (radius_le _),encode_one]

lemma push_pos {t : Cube i} (h : 0 < radius t) (s : I) : 0 < radius (push t s) := by
  have l : 0 < max (radius t) (1-(s:ℝ)) := lt_max_of_lt_left h
  rw [push,encode_rad l (by rw [← rad]; exact le_max_left _ _),← rad]
  exact div_pos h l

lemma push_top {t : Cube i} (h : 0 < radius t) (s : I) (e : radius t = 1 ∨ s = 1) :
    radius (push t s) = 1 := by
  have l : 1-(s:ℝ) ≤ radius t := by
    rcases e with e|rfl
    · linarith [s.property.1]
    · simp [h.le]
  rw [push,max_eq_left l,encode_rad h (by rw [← rad]),← rad,div_self h.ne']

lemma eval_cont (X : Spaces.Objects.{0}) (i : ℕ) :
    Continuous (fun p : Cube i × X.val => evaluate X i p.1 p.2) := by
  induction i with
  | zero => exact continuous_snd
  | succ i ih =>
    let f := fun p : Cube (i+1) × X.val => ((fun j : Fin i => p.1 j.succ),p.2)
    have hf : Continuous f := by unfold f; fun_prop
    exact (continuous_suspMk (diskSphere X i).val).comp
      (((continuous_apply 0).comp (show Continuous (fun p : Cube (i+1) × X.val => p.1) from continuous_fst)).prodMk (ih.comp hf))

lemma eval_pt (X : Spaces.Objects.{0}) (i : ℕ) (t : Cube i) (x : X.val)
    (h : x = X.val.point ∨ radius t = 1) :
    evaluate X i t x = (diskSphere X i).val.point := by
  have aux : x = X.val.point ∨ ∃ j, t j = 0 ∨ t j = 1 := by
    refine h.imp_right fun e => ?_
    by_contra! ne
    have l : radius t < 1 := by
      apply (pi_norm_lt_iff zero_lt_one).mpr
      intro j
      have l : (0:ℝ) < t j := (t j).property.1.lt_of_ne fun he => (ne j).1 (Subtype.ext he.symm)
      have u : (t j : ℝ) < 1 := (t j).property.2.lt_of_ne fun he => (ne j).2 (Subtype.ext he)
      rw [Real.norm_eq_abs,abs_lt]
      constructor <;> linarith
    exact l.ne e
  clear h
  induction i with
  | zero => exact aux.resolve_right (by rintro ⟨j,_⟩; exact Fin.elim0 j)
  | succ i ih =>
    apply suspMk_eq_point
    rcases aux with e|⟨j,hj⟩
    · exact .inr (.inr (ih _ (.inl e)))
    cases j using Fin.cases with
    | zero => exact hj.imp_right Or.inl
    | succ j => exact .inr (.inr (ih _ (.inr ⟨j,hj⟩)))

end Tubes
end

/-! ### Convex contraction to the prescribed normal disks -/

section
open Tubes
namespace Layout
variable (a : Layout w)

lemma sites_unique {t : Cube i} {z : Sites n} (h : NormalDisk a t z) : z = a.sitesAt t := by
  apply Subtype.ext
  funext j
  refine Prod.ext ?_ ((h.1 j).trans ((a.normal t).1 j).symm)
  by_cases hj : j ∈ Set.range a.moving
  · obtain ⟨k,rfl⟩ := hj
    exact (h.2.2 k).trans ((a.normal t).2.2 k).symm
  · exact (h.2.1 j hj).trans ((a.normal t).2.1 j hj).symm

lemma sites_base (t : Cube i) (c) : a.base (a.sitesAt t).val c = 4 * (c.val:ℝ) := by
  rw [base,(a.normal t).2.1 _ (a.first_fixed c),col_first]

lemma sites_gap (t : Cube i) : a.gap (a.sitesAt t).val = 1 := by
  refine le_antisymm (a.gap_le _ none) ?_
  rw [gap,Finset.le_inf'_iff]
  rintro (_|⟨j,k⟩) _
  · exact le_rfl
  · simp only [test,sites_base,(a.normal t).1]
    split
    · rename_i h
      have : ((a.col j).val:ℝ) + 1 ≤ (a.col k).val := by exact_mod_cast Fin.lt_def.mp h
      linarith
    · split
      · rename_i h
        have : (j.val:ℝ) + 1 ≤ k.val := by exact_mod_cast Fin.lt_def.mp h.2
        linarith
      · exact le_rfl

lemma sites_vec (t : Cube i) : a.vec (a.sitesAt t).val = off t := by
  ext k
  rw [vec,dev,(a.normal t).2.2,sites_base,off]
  ring

lemma sites_span (t : Cube i) : a.spanX (a.sitesAt t).val = radius t := by
  rw [spanX,sites_vec,rad]
lemma sites_tube (t : Cube i) : a.Tube (a.sitesAt t).val := by
  unfold Tube
  rw [sites_gap,sites_span]
  exact ⟨zero_lt_one,radius_le _⟩

def localCoord (z : Cloud n) := encode (a.vec z) (a.gap z)
lemma sites_coord (t : Cube i) : a.localCoord (a.sitesAt t).val = t := by
  rw [localCoord,sites_vec,sites_gap,encode_one]
lemma coord_rad {z : Cloud n} (h : a.Tube z) : radius (a.localCoord z) = a.spanX z / a.gap z :=
  encode_rad h.1 h.2

def mix (z : Cloud n) (t : Cube i) (u : I) :=
  (1-(u:ℝ)) • z + (u:ℝ) • (a.sitesAt t).val

lemma mix_vec (z : Cloud n) (t : Cube i) (u : I) :
    a.vec (a.mix z t u) = (1-(u:ℝ)) • a.vec z + (u:ℝ) • off t := by
  rw [← a.sites_vec t]
  ext l
  simp [mix,vec,dev,base]
  ring

lemma mix_tube {z : Cloud n} (h : a.Tube z) (t : Cube i) (u : I) :
    a.Tube (a.mix z t u) := by
  have hu := u.property.1
  have hv : 0 ≤ 1-(u:ℝ) := sub_nonneg.mpr u.property.2
  have l : (1-(u:ℝ)) * a.gap z + u ≤ a.gap (a.mix z t u) := by
    rw [show a.gap (a.mix z t u) = Finset.univ.inf' Finset.univ_nonempty (fun p => a.test p (a.mix z t u)) from rfl,Finset.le_inf'_iff]
    intro p _
    have h1 := mul_le_mul_of_nonneg_left (a.gap_le z p) hv
    have h2 := a.gap_le (a.sitesAt t).val p
    rw [sites_gap] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hu
    have he : a.test p (a.mix z t u) =
        (1-(u:ℝ)) * a.test p z + (u:ℝ) * a.test p (a.sitesAt t).val := by
      rcases p with _|⟨j,k⟩
      · simp only [test]; ring
      simp only [test]
      split
      · simp [mix,base]; ring
      · split <;> simp [mix]
        ring
    rw [he]
    linarith
  refine ⟨lt_of_lt_of_le ?_ l,le_trans ?_ l⟩
  · rcases (show 0 ≤ (u:ℝ) from hu).eq_or_lt with e|e
    · simpa [← e] using h.1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hv h.1.le) e
  · rw [spanX,mix_vec]
    have m := norm_add_le ((1-(u:ℝ)) • a.vec z) ((u:ℝ) • off t)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hv,Real.norm_of_nonneg hu] at m
    have e := radius_le t
    rw [rad] at e
    have f := h.2
    unfold spanX at f
    linarith [mul_le_mul_of_nonneg_left f hv,mul_le_mul_of_nonneg_left e hu]

lemma mix_pos {z : Cloud n} (h : a.Tube z) (hz : 0 < radius (a.localCoord z))
    (s u : I) : 0 < a.spanX (a.mix z (push (a.localCoord z) s) u) := by
  let t := a.localCoord z
  let D := max (radius t) (1-(s:ℝ))
  have hd : 0 < D := lt_max_of_lt_left hz
  have h1 : off (push t s) = D⁻¹ • off t :=
    encode_off hd (by rw [← rad]; exact le_max_left _ _)
  have h2 : off t = (a.gap z)⁻¹ • a.vec z := encode_off h.1 h.2
  have hp : 0 < (1-(u:ℝ)) + u * (D⁻¹ * (a.gap z)⁻¹) := by
    rcases (show 0 ≤ (u:ℝ) from u.property.1).eq_or_lt with e|e
    · simp [← e]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr u.property.2)
        (mul_pos e (mul_pos (inv_pos.mpr hd) (inv_pos.mpr h.1)))
  have hv : a.vec z ≠ 0 := by
    intro e
    rw [coord_rad _ h,spanX,e,norm_zero,mul_zero,zero_div] at hz
    exact lt_irrefl _ hz
  change 0 < 2 * ‖a.vec (a.mix z (push t s) u)‖
  rw [mix_vec,h1,h2,smul_smul,smul_smul,← add_smul,norm_smul]
  rw [mul_assoc (u:ℝ)]
  exact mul_pos (by norm_num) (mul_pos (norm_pos_iff.mpr hp.ne') (norm_pos_iff.mpr hv))
end Layout
end

/-! ### Descent through the labeling and permutation quotient -/

section
namespace Tubes
open Layout
abbrev Perm (n) := Equiv.Perm (Fin n)
abbrev Lab (n r) := Fin n → Spaces.sphere r
abbrev R (n r : ℕ) (b : Bool) (j : ℕ) :=
  {p : Sites n × Lab n r // allowed b j p.1}
variable {j : ℕ}
def mk (z : Sites n) (x : Lab n r) (h : allowed b j z) : Stage n r b j :=
  q ⟨.inl (z,x),h⟩

lemma mk_cont {D : Type} [TopologicalSpace D] {z : D → Sites n} {x : D → Lab n r}
    (hz : Continuous z) (hx : Continuous x) (h : ∀ u, allowed b j (z u)) :
    Continuous (fun u => mk (z u) (x u) (h u)) :=
  (quotient_q _ _ _ _).continuous.comp
    ((continuous_inl.comp (hz.prodMk hx)).subtype_mk _)

lemma mk_pt {z : Sites n} {x : Lab n r} (h : allowed b j z) {k}
    (e : x k = (Spaces.sphere r).point) : mk z x h = (Stage n r b j).point := by
  apply Quot.sound
  exact Quot.sound (Identify.collapse z x k e)

abbrev permute := @BottomLayer.reorder
lemma perm_allowed (z : Sites n) (s : Perm n) :
    allowed b j (permute z s) ↔ allowed b j z := by
  have e : coords (permute z s) = coords z := by
    ext u
    simp only [coords,Finset.mem_image,Finset.mem_univ,true_and]
    exact (s.surjective.exists (p := fun a => (z.val a).1 = u)).symm
  unfold allowed
  rw [e]
  have hl : Leader (permute z s) ↔ Leader z := by
    constructor
    · rintro ⟨k,h⟩
      refine ⟨s k,fun l hne => ?_⟩
      obtain ⟨l,rfl⟩ := s.surjective l
      exact h l (fun eq => hne (congrArg s eq))
    · rintro ⟨k,h⟩
      obtain ⟨k,rfl⟩ := s.surjective k
      exact ⟨k,fun l he => h (s l) (s.injective.ne he)⟩
  rw [hl]

lemma mk_perm (z : Sites n) (x : Lab n r) (s : Perm n) (h : allowed b j z) :
    mk (permute z s) (x ∘ s) ((perm_allowed z s).mpr h) = mk z x h := by
  symm
  apply Quot.sound
  exact Quot.sound (Identify.perm z x s)

lemma perm_cont {D : Type} [TopologicalSpace D] {z : D → Sites n} (hz : Continuous z)
    (s : Perm n) : Continuous (fun d => permute (z d) s) :=
  (continuous_pi fun k => (continuous_apply (s k)).comp
    (continuous_subtype_val.comp hz)).subtype_mk _

lemma stage_ind {P : Stage n r b j → Prop} (pt : P (Stage n r b j).point)
    (h : ∀ z x hz, P (mk z x hz)) (y) : P y := by
  obtain ⟨⟨p,hp⟩,rfl⟩ := (quotient_q n r b j).surjective y
  rcases p with ⟨z,x⟩|_
  · exact h _ _ _
  · exact pt

variable {P : Type} [TopologicalSpace P] [LocallyCompactSpace P] {Y : BasedSpace.{0}}
lemma open_allowed (b : Bool) (j n : ℕ) : IsOpen {z : Sites n | allowed b j z} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z (h|⟨e,k,h⟩)
  · have hn (c : coords z) : ∃ k, (z.val k).1 = c.val := by
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp c.property
      exact ⟨k,hk⟩
    choose rep hr using hn
    let g := fun (y : Sites n) (c : coords z) => (y.val (rep c)).1
    have gc (c) : Continuous (fun y => g y c) :=
      ((continuous_apply _).comp continuous_subtype_val).fst
    have hi : ∀ᶠ y in 𝓝 z, ∀ c d, c ≠ d → g y c ≠ g y d := by
      refine eventually_all.mpr fun c => eventually_all.mpr fun d => ?_
      by_cases e : c = d
      · exact Eventually.of_forall fun _ he => (he e).elim
      have ne : g z c ≠ g z d := by simp only [g,hr]; exact Subtype.val_injective.ne e
      exact ((isClosed_eq (gc c) (gc d)).isOpen_compl.eventually_mem ne).mono fun _ h _ => h
    refine hi.mono fun y hy => Or.inl ?_
    let f : coords z → coords y := fun c => ⟨g y c,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have le := Fintype.card_le_of_injective f (fun c d eq => by
      by_contra ne; exact hy c d ne (congrArg Subtype.val eq))
    simp only [Fintype.card_coe] at le
    omega
  · have c (l) : Continuous (fun y : Sites n => (y.val l).1) :=
      ((continuous_apply _).comp continuous_subtype_val).fst
    have he : ∀ᶠ y : Sites n in 𝓝 z, ∀ l, l ≠ k → (y.val k).1 < (y.val l).1 := by
      refine eventually_all.mpr fun l => ?_
      by_cases a : l = k
      · exact Eventually.of_forall fun _ he => (he a).elim
      exact ((isOpen_lt (c k) (c l)).eventually_mem (h l a)).mono fun _ h _ => h
    exact he.mono fun _ h => Or.inr ⟨e,k,h⟩

lemma descend
    (f : P → ∀ z : Sites n, Lab n r → allowed b j z → Y)
    (hc : Continuous (fun v : P × R n r b j => f v.1 v.2.val.1 v.2.val.2 v.2.property))
    (hp : ∀ p z x h k, x k = (Spaces.sphere r).point → f p z x h = Y.point)
    (he : ∀ p z x (h : allowed b j z) (s : Perm n),
      f p (permute z s) (x ∘ s) ((perm_allowed z s).mpr h) = f p z x h) :
    ∃ g : C(P × Stage n r b j,Y), (∀ p, g (p,(Stage n r b j).point) = Y.point) ∧
      ∀ p z x h, g (p,mk z x h) = f p z x h := by
  classical
  let k : P → Raw n (Spaces.sphere r) → Y := fun p v =>
    match v with
    | .inl (z,x) => if h : allowed b j z then f p z x h else Y.point
    | .inr _ => Y.point
  have rel (p u v) (e : Identify n (Spaces.sphere r) u v) : k p u = k p v := by
    cases e with
    | perm z x s =>
      by_cases h : allowed b j z
      · exact (dite_eq_left h).trans (((he p z x h s).symm).trans
          (dite_eq_left ((perm_allowed z s).mpr h)).symm)
      · simp only [k,dite_eq_right h]
        symm
        apply dite_eq_right
        exact mt (perm_allowed z s).mp h
    | collapse z x l e =>
      by_cases h : allowed b j z
      · exact (dite_eq_left h).trans (hp p z x h l e)
      · simp [k,h]
  let g (p : P × Stage n r b j) := Quot.lift (k p.1) (rel p.1)
    (Quot.lift image (fun _ _ e => e) p.2 : power n r)
  have eg (p z x h) : g (p,mk z x h) = f p z x h := dite_eq_left h
  refine ⟨⟨g,?_⟩,fun _ => rfl,eg⟩
  apply (quotient_q _ _ _ _).continuous_lift_prod_right
  let F := fun p : P × Pieces n r b j => g (p.1,q p.2)
  apply continuous_iff_continuousAt.mpr
  rintro ⟨p,⟨⟨z,x⟩|u,h⟩⟩
  · have M : Set.MapsTo Sum.inl {p : Sites n × Lab n r | allowed b j p.1}
        {v : Raw n (Spaces.sphere r) | allowedRaw b j v} := fun _ h => h
    have E := (IsOpenEmbedding.id (X := P)).prodMap
      (IsOpenEmbedding.inl.restrict M (by
        exact (open_allowed b j n).preimage continuous_fst))
    change Tendsto F (𝓝 (Prod.map id (M.restrict _ _ _) (p,⟨(z,x),h⟩))) _
    rw [← E.map_nhds_eq,tendsto_map'_iff]
    exact (hc.congr (fun v => (eg _ _ _ _).symm)).continuousAt
  · have M : Set.MapsTo Sum.inr (Set.univ : Set Unit)
        {v : Raw n (Spaces.sphere r) | allowedRaw b j v} := fun _ _ => trivial
    have E := (IsOpenEmbedding.id (X := P)).prodMap
      (IsOpenEmbedding.inr.restrict M isOpen_univ)
    change Tendsto F (𝓝 (Prod.map id (M.restrict _ _ _) (p,⟨u,trivial⟩))) _
    rw [← E.map_nhds_eq,tendsto_map'_iff]
    exact tendsto_const_nhds
end Tubes
end

/-! ### Finite closed cover of each stage and gluing across the tube boundaries -/

section
namespace Tubes
open Layout
variable {j : ℕ} {P : Type} [TopologicalSpace P] [LocallyCompactSpace P] {Y : BasedSpace.{0}}
variable {A : ∀ w : Index n b i, Layout w}

abbrev Zone (a : Layout w) (j : ℕ) := {z : Sites n // a.Tube z.val ∧ allowed b j z}
def Away (A : ∀ w : Index n b i, Layout w) (z : Sites n) :=
  ∀ w (s : Perm n), (A w).gap (z.val ∘ s) ≤ (A w).spanX (z.val ∘ s)

lemma away_perm {z : Sites n} (h : Away A z) (s : Perm n) : Away A (permute z s) :=
  fun w t => h w (t.trans s)

lemma away_old {z : Sites n} (hn : 0 < n) (h : allowed b (i+1) z) (e : Away A z) :
    allowed b i z := by
  by_contra h'
  obtain ⟨w,s,lt⟩ := cover hn h h' A
  exact lt.not_ge (e w s)

lemma cases_site (A : ∀ w : Index n b i, Layout w) (z : Sites n) :
    Away A z ∨ ∃ (w : Index n b i) (s : Perm n), (A w).Tube (z.val ∘ s) := by
  by_cases e : Away A z
  · exact Or.inl e
  unfold Away at e
  push Not at e
  obtain ⟨w,s,l⟩ := e
  exact Or.inr ⟨w,s,lt_of_le_of_lt (by unfold spanX; positivity) l,l.le⟩

lemma lower (hj : j = i ∨ j = i+1) {z : Sites n} (h : allowed b j z) : allowed b (i+1) z := by
  rcases hj with rfl|rfl
  · exact Or.imp_left (fun e => by omega) h
  · exact h

structure Data (A : ∀ w : Index n b i, Layout w) (j : ℕ) (r : ℕ)
    (P : Type) [TopologicalSpace P] (Y : BasedSpace.{0}) where
  ext : C(P × Stage n r b i,Y)
  pt : ∀ p, ext (p,(Stage n r b i).point) = Y.point
  val : ∀ w, C(P × Zone (A w) j × Lab n r,Y)
  base : ∀ p w z (x : Lab n r) k, x k = (Spaces.sphere r).point → val w (p,z,x) = Y.point
  seam : ∀ p w (z : Zone (A w) j) x (ho : allowed b i z.val),
    radius ((A w).localCoord z.val.val) = 1 → val w (p,z,x) = ext (p,mk z.val x ho)

namespace Data
variable (d : Data A j r P Y)
def Matches (p : P) (z : Sites n) (x : Lab n r) (h : allowed b j z) (y : Y) : Prop :=
  (Away A z → ∀ ho, y = d.ext (p,Tubes.mk z x ho)) ∧
  ∀ w (s : Perm n) (ht : (A w).Tube (z.val ∘ s)),
    y = d.val w (p,⟨permute z s,ht,(perm_allowed z s).mpr h⟩,x ∘ s)

omit [LocallyCompactSpace P] in
lemma exists_match (hn : 0 < n) (hj : j = i ∨ j = i+1) (p : P) (z : Sites n)
    (x : Lab n r) (h : allowed b j z) : ∃ y, d.Matches p z x h y := by
  rcases cases_site A z with e|⟨w,s,ht⟩
  · have ho := away_old hn (lower hj h) e
    refine ⟨d.ext (p,Tubes.mk z x ho),fun _ _ => rfl,fun w s ht => ?_⟩
    rw [d.seam _ _ _ _ ((perm_allowed z s).mpr ho) (by
      exact (coord_rad _ ht).trans <| (div_eq_one_iff_eq ht.1.ne').mpr (le_antisymm ht.2 (e w s))),
      mk_perm]
  · refine ⟨d.val w (p,⟨permute z s,ht,(perm_allowed z s).mpr h⟩,x ∘ s),?_,?_⟩
    · intro e ho
      rw [d.seam _ _ _ _ ((perm_allowed z s).mpr ho) (by
        exact (coord_rad _ ht).trans <| (div_eq_one_iff_eq ht.1.ne').mpr (le_antisymm ht.2 (e w s))),
        mk_perm]
    · intro v t hv
      have eq : (z.val ∘ s) ∘ (t.trans s.symm) = z.val ∘ t := by funext k; simp
      obtain ⟨rfl,es⟩ := (A w).overlap (A v) (t.trans s.symm) ht (by rwa [eq])
      have et : t = s := Equiv.ext fun k => by
        have h' := congrArg s (Equiv.congr_fun es k)
        simpa using h'
      subst t
      rfl

structure Laws (g : C(P × Stage n r b j,Y)) : Prop where
  pt : ∀ p, g (p,(Stage n r b j).point) = Y.point
  far : ∀ p z x hz ho, Away A z → g (p,Tubes.mk z x hz) = d.ext (p,Tubes.mk z x ho)
  on : ∀ p w (z : Zone (A w) j) x,
    g (p,Tubes.mk z.val x z.property.2) = d.val w (p,z,x)

lemma glue (hn : 0 < n) (hj : j = i ∨ j = i+1) :
    ∃ g : C(P × Stage n r b j,Y), d.Laws g := by
  classical
  let f := fun p z x h => (d.exists_match hn hj p z x h).choose
  have e (p z x h) : d.Matches p z x h (f p z x h) := (d.exists_match hn hj p z x h).choose_spec
  have hp (p z) (x : Lab n r) (h k) (hk : x k = (Spaces.sphere r).point) : f p z x h = Y.point := by
    rcases cases_site A z with hz|⟨w,s,ht⟩
    · rw [(e p z x h).1 hz (away_old hn (lower hj h) hz),mk_pt _ hk,d.pt]
    · rw [(e p z x h).2 w s ht]
      exact d.base _ _ _ _ (s.symm k) (by simpa using hk)
  have he (p z) (x : Lab n r) (h : allowed b j z) (s : Perm n) :
      f p (permute z s) (x ∘ s) ((perm_allowed z s).mpr h) = f p z x h := by
    rcases cases_site A (permute z s) with hz|⟨w,t,ht⟩
    · have hh : permute (permute z s) s.symm = z := Subtype.ext (funext fun k => by
        change z.val (s (s.symm k)) = _; simp)
      have h' : Away A z := hh ▸ away_perm hz s.symm
      have ho := away_old hn (lower hj h) h'
      rw [(e _ _ _ _).1 hz ((perm_allowed z s).mpr ho),mk_perm,(e p z x h).1 h' ho]
    · exact ((e _ _ _ _).2 w t ht).trans ((e p z x h).2 w (t.trans s) ht).symm
  have hc : Continuous (fun v : P × R n r b j => f v.1 v.2.val.1 v.2.val.2 v.2.property) := by
    let D := P × R n r b j
    let Z := fun v : D => v.2.val.1
    let X := fun v : D => v.2.val.2
    have cz : Continuous Z := (continuous_subtype_val.comp continuous_snd).fst
    have cx : Continuous X := (continuous_subtype_val.comp continuous_snd).snd
    have cp (s : Perm n) : Continuous (fun v => (Z v).val ∘ s) :=
      continuous_subtype_val.comp (perm_cont cz s)
    let U : Option (Index n b i × Perm n) → Set D
      | none => {v | Away A (Z v)}
      | some (w,s) => {v | (A w).spanX ((Z v).val ∘ s) ≤ (A w).gap ((Z v).val ∘ s)}
    have cl : ∀ l, IsClosed (U l) := by
      rintro (_|⟨w,s⟩)
      · simp only [U,Away,Set.ofPred_forall]
        exact isClosed_iInter fun w => isClosed_iInter fun s =>
          isClosed_le ((A w).gap_cont.comp (cp s)) ((A w).span_cont.comp (cp s))
      · exact isClosed_le ((A w).span_cont.comp (cp s)) ((A w).gap_cont.comp (cp s))
    have cov : ⋃ l, U l = Set.univ := by
      apply Set.eq_univ_of_forall
      intro v
      rcases cases_site A (Z v) with h|⟨w,s,h⟩
      · exact Set.mem_iUnion.mpr ⟨none,h⟩
      · exact Set.mem_iUnion.mpr ⟨some (w,s),h.2⟩
    apply (locallyFinite_of_finite U).continuous cov cl
    rintro (_|⟨w,s⟩) <;> rw [continuousOn_iff_continuous_domRestrict]
    · have ho (v : U none) : allowed b i (Z v.val) :=
        away_old hn (lower hj v.val.2.property) (A := A) v.property
      exact (d.ext.continuous.comp (continuous_subtype_val.fst.prodMk
        (mk_cont (cz.comp continuous_subtype_val) (cx.comp continuous_subtype_val) ho))).congr
        fun v => ((e _ _ _ _).1 v.property (ho v)).symm
    · let V := U (some (w,s))
      have ha (v : V) : allowed b j (permute (Z v.val) s) :=
        (perm_allowed _ _).mpr v.val.2.property
      have ht (v : V) : (A w).Tube ((Z v.val).val ∘ s) :=
        ⟨(A w).tube_pos (z := permute (Z v.val) s) v.property (lower hj (ha v)),v.property⟩
      let y : V → Zone (A w) j := fun v => ⟨permute (Z v.val) s,ht v,ha v⟩
      have cy : Continuous y := (perm_cont (cz.comp continuous_subtype_val) s).subtype_mk _
      have c' : Continuous (fun v : V => X v.val ∘ s) :=
        continuous_pi fun k => (continuous_apply (s k)).comp (cx.comp continuous_subtype_val)
      exact ((d.val w).continuous.comp (continuous_subtype_val.fst.prodMk (cy.prodMk c'))).congr
        fun v => ((e _ _ _ _).2 w s (ht v)).symm
  obtain ⟨g,pg,eg⟩ := descend f hc hp he
  exact ⟨g,pg,fun p z x hz ho a => (eg _ _ _ _).trans ((e _ _ _ _).1 a ho),
    fun p w z x => (eg _ _ _ _).trans ((e _ _ _ _).2 w (Equiv.refl _) z.property.1)⟩
end Data
end Tubes
end

/-! ### Compatible families on the two pieces of the mapping cone -/

section
namespace Tubes
open Layout
variable {j : ℕ} {P : Type} [TopologicalSpace P] [LocallyCompactSpace P] {Y : BasedSpace.{0}}
variable {A : ∀ w : Index n b i, Layout w}

abbrev Cone (n r : ℕ) (b : Bool) (i : ℕ) := mappingCone (step n r b i)
abbrev Up (a : Layout w) := Zone a (i+1)
abbrev Low (a : Layout w) := Zone a i
variable {a : Layout w}

def coord (z : Zone a j) := a.localCoord z.val.val
@[fun_prop] lemma coord_cont : Continuous (coord (a := a) (j := j)) := by
  have c : Continuous (fun z : Zone a j => z.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact encode_cont (v := fun z : Zone a j => a.vec z.val.val)
    (continuous_pi fun l => ((continuous_apply _).comp c).fst.sub ((continuous_apply _).comp c).fst) (a.gap_cont.comp c) (fun z => z.property.1.1)
lemma coord_pos (z : Low a) : 0 < radius (coord z) := by
  unfold coord
  rw [a.coord_rad z.property.1]
  exact div_pos ((a.tube_old z.property.1).mp z.property.2) z.property.1.1

def up (z : Low a) : Up a := ⟨z.val,z.property.1,a.tube_new z.property.1⟩
def entry (z : Zone a j) (x : Lab n r) := mk z.val x z.property.2
def incl (z : Up a) (x : Lab n r) := coneInclusion (step n r b i) (entry z x)
def cyl (s : I) (z : Low a) (x : Lab n r) := coneCylinder (step n r b i) (s,entry z x)
lemma cyl_zero (z : Low a) (x : Lab n r) : cyl 0 z x = incl (up z) x :=
  coneCylinder_zero _ _

lemma layer_cases (hn : 0 < n) (hj : j = i ∨ j = i+1) (A : ∀ w : Index n b i, Layout w)
    {Q : Stage n r b j → Prop}
    (p : Q (Stage n r b j).point)
    (far : ∀ z x (hz : allowed b j z) (_ : allowed b i z), Away A z → Q (mk z x hz))
    (on : ∀ w (z : Zone (A w) j) x, Q (entry z x)) (y) : Q y := by
  apply stage_ind p _ y
  intro z x hz
  rcases cases_site A z with e|⟨w,s,h⟩
  · exact far z x hz (away_old hn (lower hj hz) e) e
  rw [← mk_perm z x s hz]
  exact on w ⟨_,h,(perm_allowed z s).mpr hz⟩ _

structure Pair (A : ∀ w : Index n b i, Layout w) (r : ℕ) (Y : BasedSpace.{0}) where
  upper : Data A (i+1) r I Y
  lower : Data A i r (I × I) Y
  join_ext : ∀ u y, lower.ext ((u,0),y) = upper.ext (u,y)
  join_val : ∀ u w (z : Low (A w)) x, lower.val w ((u,0),z,x) = upper.val w (u,up z,x)
  top_ext : ∀ u y, lower.ext ((u,1),y) = Y.point
  top_val : ∀ u w z x, lower.val w ((u,1),z,x) = Y.point

namespace Pair
variable (d : Pair A r Y)
structure Laws (H : C(I × Cone n r b i,Y)) : Prop where
  pt : ∀ u, H (u,(Cone n r b i).point) = Y.point
  inside : ∀ u w (z : Up (A w)) x, H (u,incl z x) = d.upper.val w (u,z,x)
  side : ∀ u s w (z : Low (A w)) x, H (u,cyl s z x) = d.lower.val w ((u,s),z,x)
  far : ∀ u z x (hz : allowed b (i+1) z) (ho : allowed b i z), Away A z →
    H (u,coneInclusion (step n r b i) (Tubes.mk z x hz)) = d.upper.ext (u,Tubes.mk z x ho)
  far_side : ∀ u s z x (ho : allowed b i z), Away A z →
    H (u,coneCylinder (step n r b i) (s,Tubes.mk z x ho)) = d.lower.ext ((u,s),Tubes.mk z x ho)

lemma glue (hn : 0 < n) : ∃ H, d.Laws H := by
  obtain ⟨g,hg⟩ := d.upper.glue hn (Or.inr rfl)
  obtain ⟨f,hf⟩ := d.lower.glue hn (Or.inl rfl)
  let v : C(I × I × Stage n r b i,Y) := ⟨fun p => f ((p.1,p.2.1),p.2.2),
    f.continuous.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)⟩
  have bot (u : I) (y : Stage n r b i) : v (u,0,y) = g (u,step n r b i y) := by
    change f ((u,0),y) = _
    refine layer_cases hn (Or.inl rfl) A (Q := fun y => f ((u,0),y) = g (u,step n r b i y))
      ?_ ?_ ?_ y
    · exact (hf.pt _).trans (hg.pt _).symm
    · intro z x hz ho e
      exact (hf.far _ _ _ hz ho e).trans ((d.join_ext _ _).trans
        (hg.far _ z x (Tubes.lower (Or.inl rfl) hz) ho e).symm)
    · intro w z x
      exact (hf.on _ w z x).trans ((d.join_val _ _ _ _).trans (hg.on _ w (up z) x).symm)
  have top (u : I) (y : Stage n r b i) : v (u,1,y) = g (u,(Stage n r b (i+1)).point) := by
    rw [hg.pt]
    refine layer_cases hn (Or.inl rfl) A (Q := fun y => f ((u,1),y) = Y.point)
      (hf.pt _) ?_ ?_ y
    · intro z x hz ho e
      exact (hf.far _ _ _ hz ho e).trans (d.top_ext _ _)
    · intro w z x
      exact (hf.on _ w z x).trans (d.top_val _ _ _ _)
  let H := Cofiber.family (step n r b i) g v bot top
    (fun u s => (hf.pt _).trans (hg.pt _).symm)
  exact ⟨H,hg.pt,hg.on,fun u s => hf.on (u,s),hg.far,fun u s z x ho e => hf.far (u,s) z x ho ho e⟩
end Pair
end Tubes
end

/-! ### The map back to the wedge and its composite on each sphere -/

section
namespace Tubes
open Layout
variable {j : ℕ} {P : Type} [TopologicalSpace P] [LocallyCompactSpace P] {Y : BasedSpace.{0}}
variable {A : ∀ w : Index n b i, Layout w}

variable {a : Layout w} {X : Spaces.Objects.{0}}

abbrev W (n i : ℕ) (b : Bool) (X : Spaces.Objects.{0}) :=
  wedgeSpace (fun _ : Index n b i => (diskSphere X i).val)
abbrev put (w : Index n b i) (X : Spaces.Objects.{0}) :=
  wedgeInclusion (fun _ : Index n b i => (diskSphere X i).val) w

structure Labels (n r : ℕ) (X : Spaces.Objects.{0}) where
  l : Lab n r → X.val
  quot : IsQuotientMap l
  base : ∀ x, l x = X.val.point ↔ ∃ k, x k = (Spaces.sphere r).point

namespace Labels
variable (L : Labels n r X)
def v (w : Index n b i) (t : Cube i) (x : Lab n r) : W n i b X :=
  put w X (evaluate X i t (L.l x))
lemma v_pt (w : Index n b i) (t : Cube i) (x : Lab n r)
    (h : (∃ k, x k = (Spaces.sphere r).point) ∨ radius t = 1) :
    L.v w t x = (W n i b X).point := by
  rw [v,eval_pt _ _ _ _ (h.imp_left (L.base x).mpr),(put _ _).point_eq]
lemma v_cont {D : Type} [TopologicalSpace D] (w : Index n b i)
    {t : D → Cube i} {x : D → Lab n r} (ht : Continuous t) (hx : Continuous x) :
    Continuous (fun d => L.v w (t d) (x d)) :=
  (put w X).hom.continuous.comp ((eval_cont X i).comp (ht.prodMk (L.quot.continuous.comp hx)))

def inversePair (A : ∀ w : Index n b i, Layout w) : Pair A r (W n i b X) where
  upper := {
    ext := ContinuousMap.const _ (W n i b X).point
    pt := fun _ => rfl
    val := fun w => ⟨fun p => L.v w (coord p.2.1) p.2.2,
      L.v_cont w (coord_cont.comp continuous_snd.fst) continuous_snd.snd⟩
    base := fun _ _ _ _ k h => L.v_pt _ _ _ (.inl ⟨k,h⟩)
    seam := fun _ _ _ _ _ h => L.v_pt _ _ _ (.inr h) }
  lower := {
    ext := ContinuousMap.const _ (W n i b X).point
    pt := fun _ => rfl
    val := fun w => ⟨fun p => L.v w (push (coord p.2.1) p.1.2) p.2.2,
      L.v_cont w (push_cont (coord_cont.comp continuous_snd.fst) continuous_fst.snd
        (fun p => Or.inl (coord_pos p.2.1))) continuous_snd.snd⟩
    base := fun _ _ _ _ k h => L.v_pt _ _ _ (.inl ⟨k,h⟩)
    seam := fun _ _ z _ _ h => L.v_pt _ _ _ (.inr (push_top (coord_pos z) _ (.inl h))) }
  join_ext := fun _ _ => rfl
  join_val := fun _ w z x => congrArg (fun t => L.v w t x) (push_zero (coord z))
  top_ext := fun _ _ => rfl
  top_val := fun _ _ z _ => L.v_pt _ _ _ (.inr (push_top (coord_pos z) _ (.inr rfl)))

structure Inverse (A : ∀ w : Index n b i, Layout w)
    (g : BasedMap (Cone n r b i) (W n i b X)) : Prop where
  inside : ∀ w (z : Up (A w)) x, g (incl z x) = L.v w (coord z) x
  side : ∀ s w (z : Low (A w)) x, g (cyl s z x) = L.v w (push (coord z) s) x
  far : ∀ z x hz, Away A z → g (coneInclusion (step n r b i) (Tubes.mk z x hz)) = (W n i b X).point
  far_side : ∀ s z x ho, Away A z → g (coneCylinder (step n r b i) (s,Tubes.mk z x ho)) = (W n i b X).point

lemma inverse (hn : 0 < n) (A : ∀ w : Index n b i, Layout w) :
    ∃ g, L.Inverse A g := by
  obtain ⟨H,h⟩ := (L.inversePair A).glue hn
  exact ⟨⟨⟨fun y => H (0,y),H.continuous.comp (continuous_const.prodMk continuous_id)⟩,h.pt 0⟩,
    h.inside 0,h.side 0,fun z x hz e => h.far _ z x hz (away_old hn hz e) e,h.far_side 0⟩

end Labels

def Realizes (L : Labels n r X) (A : ∀ w : Index n b i, Layout w)
    (f : BasedMap (W n i b X) (Cone n r b i)) : Prop :=
  ∀ w t x, f (L.v w t x) = (A w).rawDisk (t,x)

lemma inverse_realizes {L : Labels n r X}
    {f : BasedMap (W n i b X) (Cone n r b i)} {g : BasedMap (Cone n r b i) (W n i b X)}
    (hf : Realizes L A f) (hg : L.Inverse A g) (w : Index n b i) (t : Cube i) (x : Lab n r) :
    g (f (L.v w t x)) = L.v w (push t (collar t)) x := by
  rw [hf]
  let a := A w
  rcases le_total (radius t) (1/2) with h|h
  · let z : Up a := ⟨a.sitesAt t,a.sites_tube t,a.inside t⟩
    rw [collar_zero h,push_zero,a.inner (t,x) h]
    exact (hg.inside w z x).trans (congrArg (fun u => L.v w u x) (a.sites_coord t))
  · let z : Low a := ⟨a.sitesAt t,a.sites_tube t,a.outside t (by linarith)⟩
    rw [collar_height h,a.outer (t,x) h]
    exact (hg.side (height t h) w z x).trans
      (congrArg (fun u => L.v w (push u (height t h)) x) (a.sites_coord t))

lemma eval_surj (X : Spaces.Objects.{0}) (j : ℕ) :
    ∀ y : (diskSphere X j).val, ∃ t x, evaluate X j t x = y := by
  induction j with
  | zero => exact fun y => ⟨default,y,rfl⟩
  | succ j hj =>
    intro y
    refine Cofiber.susInd (diskSphere X j).val (P := fun y => ∃ t x, evaluate X (j+1) t x = y) ?_ y
    intro s z
    obtain ⟨t,x,rfl⟩ := hj z
    exact ⟨Fin.cons s t,x,by simp [evaluate]⟩
end Tubes

namespace Tubes
open private wedgeSpaceDesc from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges

lemma from_wedge {J : Type} {Z Y : BasedSpace.{0}}
    {u v : BasedMap (wedgeSpace (fun _ : J => Z)) Y}
    (h : ∀ j, (u.comp (wedgeInclusion (fun _ : J => Z) j)).hom.HomotopicRel
      (v.comp (wedgeInclusion (fun _ : J => Z) j)).hom {Z.point}) :
    u.hom.HomotopicRel v.hom {(wedgeSpace (fun _ : J => Z)).point} := by
  let H := fun j => (h j).some
  have hp (t : I) (j) : H j (t,Z.point) = Y.point :=
    ((H j).eq_fst t (Set.mem_singleton _)).trans (u.comp _).point_eq
  let m : (Σ _ : J, Z × I) → Y := fun p => H p.1 (p.2.2,p.2.1)
  have hm : Continuous m := continuous_sigma fun j => (H j).continuous.comp continuous_swap
  let k : C(I × (Σ _ : J, Z), Y) :=
    ⟨fun p => H p.2.1 (p.1,p.2.2),
      (hm.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)).congr
        (by rintro ⟨t,⟨j,x⟩⟩; rfl)⟩
  let l : C(I × (PUnit ⊕ Σ _ : J, Z), Y) :=
    ⟨fun p => p.2.elim (fun _ => Y.point) (fun q => k (p.1,q)),
      ((continuous_sumElim.2 ⟨continuous_const (y := Y.point),k.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,x|x⟩ <;> rfl)⟩
  let g := liftInterval (r := wedgeRel (fun _ : J => Z)) l
    (by rintro t _ _ ⟨j,rfl,rfl⟩; exact hp t j)
  refine ⟨⟨⟨g,?_,?_⟩,?_⟩⟩
  · intro y
    induction y using Quot.ind with
    | _ p => rcases p with _|⟨j,x⟩; exact u.point_eq.symm; exact (H j).apply_zero x
  · intro y
    induction y using Quot.ind with
    | _ p => rcases p with _|⟨j,x⟩; exact v.point_eq.symm; exact (H j).apply_one x
  · rintro t y (rfl : y = _)
    exact u.point_eq.symm

lemma left_homotopy {L : Labels n r X}
    {f : BasedMap (W n i b X) (Cone n r b i)} {g : BasedMap (Cone n r b i) (W n i b X)}
    (hf : Realizes L A f) (hg : L.Inverse A g) :
    (g.comp f).hom.HomotopicRel (BasedMap.id _).hom {(W n i b X).point} := by
  apply ContinuousMap.HomotopicRel.symm
  apply from_wedge
  intro w
  let k := fun (u : I) (t : Cube i) (x : X.val) =>
    put w X (evaluate X i (push t (u * collar t)) x)
  have c : Continuous (fun p : I × Cube i × X.val => k p.1 p.2.1 p.2.2) := by
    apply (put w X).hom.continuous.comp
    refine (eval_cont X i).comp (f := fun p : I × Cube i × X.val =>
      (push p.2.1 (p.1 * collar p.2.1),p.2.2)) (Continuous.prodMk ?_ continuous_snd.snd)
    apply push_cont continuous_snd.fst (continuous_fst.mul (collar_cont.comp continuous_snd.fst))
    intro p
    rcases lt_or_ge 0 (radius p.2.1) with h|h
    · exact Or.inl h
    · right
      simp [collar_zero (t := p.2.1) (by linarith)]
  obtain ⟨G,hc,e⟩ := disk_desc X (W n i b X) i k c
    (fun u t => by unfold k; rw [eval_pt _ _ _ _ (Or.inl rfl),(put _ _).point_eq])
    (fun u t j h x => by
      have ht : radius t = 1 := by
        have hj := norm_le_pi_norm (fun l => 2 * (t l : ℝ) - 1) j
        refine le_antisymm (radius_le t) ?_
        rcases h with h|h <;> simpa [radius,h,Real.norm_eq_abs,show (2:ℝ)-1=1 by norm_num] using hj
      unfold k
      rw [eval_pt _ _ _ _ (Or.inr (push_top (by rw [ht]; norm_num) _ (Or.inl ht))),
        (put _ _).point_eq])
  refine ⟨⟨⟨⟨_,hc⟩,?_,?_⟩,?_⟩⟩
  · intro y
    obtain ⟨t,x,rfl⟩ := eval_surj X i y
    exact (e 0 _ _).trans (by simp [k,push_zero]; rfl)
  · intro y
    obtain ⟨t,x,rfl⟩ := eval_surj X i y
    obtain ⟨x,rfl⟩ := L.quot.surjective x
    refine (e 1 _ _).trans ?_
    unfold k
    rw [one_mul]
    exact (inverse_realizes hf hg w t x).symm
  · rintro t _ (rfl : _ = (diskSphere X i).val.point)
    exact (G t).point_eq.trans (put w X).point_eq.symm
end Tubes
end

/-! ### Raising the exterior to the cone point -/

section
namespace Tubes
open Layout
variable {j : ℕ} {P : Type} [TopologicalSpace P] [LocallyCompactSpace P] {Y : BasedSpace.{0}}
variable {A : ∀ w : Index n b i, Layout w}

variable {a : Layout w} {X : Spaces.Objects.{0}}

lemma incl_cont {D : Type} [TopologicalSpace D] {z : D → Up a} {x : D → Lab n r}
    (hz : Continuous z) (hx : Continuous x) : Continuous (fun p => incl (z p) (x p)) :=
  (coneInclusion _).hom.continuous.comp
    (mk_cont (continuous_subtype_val.comp hz) hx (fun p => (z p).property.2))

lemma cyl_cont {D : Type} [TopologicalSpace D] {z : D → Low a} {x : D → Lab n r} {s : D → I}
    (hs : Continuous s) (hz : Continuous z) (hx : Continuous x) :
    Continuous (fun p => cyl (s p) (z p) (x p)) :=
  (coneCylinder _).continuous.comp (hs.prodMk
    (mk_cont (continuous_subtype_val.comp hz) hx (fun p => (z p).property.2)))

def moved (z : Zone a j) (s v : I) : Up a :=
  let h := a.mix_tube z.property.1 (push (coord z) s) v
  let y : Sites n := ⟨_,a.tube_inj h⟩
  ⟨y,h,a.tube_new h⟩

def movedLow (z : Zone a j) (s v : I) (h : 0 < radius (coord z)) : Low a :=
  let y := moved z s v
  ⟨y.val,y.property.1,(a.tube_old y.property.1).mpr (a.mix_pos z.property.1 h s v)⟩

lemma moved_cont {D : Type} [TopologicalSpace D] {z : D → Zone a j} {s v : D → I}
    (hz : Continuous z) (hv : Continuous v)
    (ht : Continuous (fun p => push (coord (z p)) (s p))) :
    Continuous (fun p => moved (z p) (s p) (v p)) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact ((continuous_const.sub hv.subtype_val).smul
    (continuous_subtype_val.comp (continuous_subtype_val.comp hz))).add
      (hv.subtype_val.smul (continuous_subtype_val.comp (a.sites_continuous.comp ht)))

lemma moved_zero (z : Zone a j) (s : I) : (moved z s 0).val = z.val := by
  apply Subtype.ext
  change a.mix z.val.val _ 0 = _
  simp [mix]
lemma moved_one (z : Zone a j) (s : I) :
    (moved z s 1).val = a.sitesAt (push (coord z) s) := by
  apply Subtype.ext
  change a.mix z.val.val _ 1 = _
  simp [mix]

lemma move_low_cont {D : Type} [TopologicalSpace D] {z : D → Low a} {s v : D → I}
    (hz : Continuous z) (hs : Continuous s) (hv : Continuous v) :
    Continuous (fun p => movedLow (z p) (s p) (v p) (coord_pos (z p))) :=
  (continuous_subtype_val.comp (moved_cont hz hv
    (push_cont (coord_cont.comp hz) hs fun _ => Or.inl (coord_pos _)))).subtype_mk _

def liftSite (u v : I) (z : Up a) (x : Lab n r) : Cone n r b i :=
  if h : radius (coord z) ≤ 1/2 then incl (moved z 0 v) x
  else cyl (u * collar (coord z)) (movedLow z 0 v (by linarith)) x

lemma lift_inner (u v : I) (z : Up a) (x : Lab n r) (h : radius (coord z) ≤ 1/2) :
    liftSite u v z x = incl (moved z 0 v) x := dite_eq_left h

lemma lift_outer (u v : I) (z : Up a) (x : Lab n r) (h : 1/2 ≤ radius (coord z)) :
    liftSite u v z x =
      cyl (u * collar (coord z)) (movedLow z 0 v (by linarith)) x := by
  unfold liftSite
  split
  · rename_i l
    rw [collar_zero l,mul_zero,cyl_zero]
    rfl
  · rfl

lemma lift_cont {D : Type} [TopologicalSpace D] {z : D → Up a} {x : D → Lab n r} {u v : D → I}
    (hu : Continuous u) (hv : Continuous v) (hz : Continuous z) (hx : Continuous x) :
    Continuous (fun p => liftSite (u p) (v p) (z p) (x p)) := by
  have hm : Continuous (fun p => moved (z p) 0 (v p)) :=
    moved_cont hz hv (by simp only [push_zero]; exact coord_cont.comp hz)
  let T := {p | radius (coord (z p)) ≤ 1/2}
  let U := {p | 1/2 ≤ radius (coord (z p))}
  have hr : Continuous (fun p => radius (coord (z p))) := radius_cont.comp (coord_cont.comp hz)
  have e : T ∪ U = Set.univ := Set.eq_univ_of_forall fun p => le_total (radius (coord (z p))) (1/2)
  rw [← continuousOn_univ,← e]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hr continuous_const)
    (isClosed_le continuous_const hr)
  · exact (incl_cont hm hx).continuousOn.congr fun p h => lift_inner _ _ _ _ h
  · rw [continuousOn_iff_continuous_domRestrict]
    let y : U → Low a := fun p => movedLow (z p.val) 0 (v p.val)
      (by have : 1/2 ≤ radius (coord (z p.val)) := p.property; linarith)
    have hy : Continuous y :=
      (continuous_subtype_val.comp (hm.comp continuous_subtype_val)).subtype_mk _
    exact (cyl_cont ((hu.mul (collar_cont.comp (coord_cont.comp hz))).comp continuous_subtype_val)
      hy (hx.comp continuous_subtype_val)).congr fun p => (lift_outer _ _ _ _ p.property).symm

lemma cyl_base (s : I) (z : Low a) (x : Lab n r) {k} (hk : x k = (Spaces.sphere r).point) :
    cyl s z x = (Cone n r b i).point := by
  rw [cyl,entry,mk_pt _ hk,coneCylinder_point]
lemma lift_base (u v : I) (z : Up a) (x : Lab n r) {k} (hk : x k = (Spaces.sphere r).point) :
    liftSite u v z x = (Cone n r b i).point := by
  unfold liftSite
  split
  · rw [incl,entry,mk_pt _ hk,(coneInclusion _).point_eq]
  · exact cyl_base _ _ _ hk

lemma lift_join (u v : I) (z : Low a) (x : Lab n r) :
    cyl (u * collar (coord z)) (movedLow z 0 v (coord_pos z)) x = liftSite u v (up z) x := by
  rcases le_total (radius (coord z)) (1/2) with h|h
  · rw [lift_inner u v (up z) x h,collar_zero h,mul_zero,cyl_zero]
    rfl
  · exact (lift_outer u v (up z) x h).symm

lemma lift_start (z : Up a) (x : Lab n r) : liftSite 0 0 z x = incl z x := by
  have e : moved z 0 0 = z := Subtype.ext (moved_zero _ _)
  unfold liftSite
  split
  · rw [e]
  · rw [zero_mul,cyl_zero]
    exact congrArg (fun y => incl y x) e

lemma lift_finish (z : Up a) (x : Lab n r) :
    liftSite 1 1 z x = a.rawDisk (coord z,x) := by
  have e := moved_one z 0
  rw [push_zero] at e
  rcases le_total (radius (coord z)) (1/2) with h|h
  · rw [lift_inner 1 1 z x h,a.inner (coord z,x) h]
    exact congrArg (fun y : Up a => incl y x) (Subtype.ext e :
      moved z 0 1 = ⟨a.sitesAt (coord z),a.sites_tube (coord z),a.inside (coord z)⟩)
  · rw [lift_outer 1 1 z x h,a.outer (coord z,x) h,one_mul,collar_height h]
    exact congrArg (fun y : Low a => cyl (height (coord z) h) y x)
      (Subtype.ext e : movedLow z 0 1 (by linarith) =
        ⟨a.sitesAt (coord z),a.sites_tube (coord z),a.outside (coord z) (by linarith)⟩)

end Tubes
end

/-! ### Deformation of the surviving tubes onto the normal disks -/

section
namespace Tubes
open Layout
variable {j : ℕ} {P : Type} [TopologicalSpace P] [LocallyCompactSpace P] {Y : BasedSpace.{0}}
variable {A : ∀ w : Index n b i, Layout w}

variable {a : Layout w} {X : Spaces.Objects.{0}}

def interp (u s t : I) := clip ((1-(u:ℝ)) * (s:ℝ) + (u:ℝ) * (t:ℝ))
lemma interp_cont {D : Type} [TopologicalSpace D] {u s t : D → I}
    (hu : Continuous u) (hs : Continuous s) (ht : Continuous t) :
    Continuous (fun p => interp (u p) (s p) (t p)) := by
  apply continuous_projIcc.comp
  fun_prop
lemma interp_start (s t : I) : interp 0 s t = s := by
  unfold interp
  simp only [show ((0:I):ℝ) = 0 by rfl,sub_zero,one_mul,zero_mul,add_zero]
  exact Set.projIcc_val _ _
lemma interp_end (s t : I) : interp 1 s t = t := by
  unfold interp
  simp only [show ((1:I):ℝ) = 1 by rfl,sub_self,one_mul,zero_mul,zero_add]
  exact Set.projIcc_val _ _
lemma interp_self (u t : I) : interp u t t = t := by
  unfold interp
  rw [show (1-(u:ℝ)) * (t:ℝ) + (u:ℝ) * (t:ℝ) = t by ring]
  exact Set.projIcc_val _ _

def level (v s : I) (z : Low a) :=
  interp v (max s (collar (coord z))) (collar (push (coord z) s))
def slide (v s : I) (z : Low a) (x : Lab n r) :=
  cyl (level v s z) (movedLow z s v (coord_pos z)) x
lemma slide_cont : Continuous (fun p : (I × I) × Low a × Lab n r =>
    slide p.1.1 p.1.2 p.2.1 p.2.2) := by
  refine cyl_cont ?_ (move_low_cont continuous_snd.fst continuous_fst.snd continuous_fst.fst)
    continuous_snd.snd
  exact interp_cont continuous_fst.fst
    (continuous_fst.snd.max (collar_cont.comp (coord_cont.comp continuous_snd.fst)))
    (collar_cont.comp (push_cont (coord_cont.comp continuous_snd.fst) continuous_fst.snd
      (fun p => Or.inl (coord_pos p.2.1))))
lemma slide_join (v : I) (z : Low a) (x : Lab n r) :
    slide v 0 z x = liftSite 1 v (up z) x := by
  rw [slide,level,max_eq_right (show 0 ≤ collar (coord z) from (collar _).property.1),
    push_zero,interp_self,← lift_join,one_mul]
lemma slide_pt (v s : I) (z : Low a) (x : Lab n r) (h : radius (coord z) = 1 ∨ s = 1) :
    slide v s z x = (Cone n r b i).point := by
  have e : max s (collar (coord z)) = 1 := by
    rcases h with h|rfl
    · rw [collar_one h,max_eq_right (show s ≤ 1 from s.property.2)]
    · exact max_eq_left (collar _).property.2
  rw [slide,level,e,collar_one (push_top (coord_pos z) s h),interp_self,cyl,coneCylinder_one]

lemma slide_start (s : I) (z : Low a) (x : Lab n r) :
    slide 0 s z x = cyl (max s (collar (coord z))) z x := by
  rw [slide,level,interp_start,show movedLow z s 0 (coord_pos z) = z from
    Subtype.ext (moved_zero z s)]
lemma slide_finish (s : I) (z : Low a) (x : Lab n r) :
    slide 1 s z x = a.rawDisk (push (coord z) s,x) := by
  let t := push (coord z) s
  have h := push_pos (coord_pos z) s
  let y : Low a := ⟨a.sitesAt t,a.sites_tube t,a.outside t h⟩
  rw [slide,level,interp_end,show movedLow z s 1 (coord_pos z) = y from Subtype.ext (moved_one z s)]
  rcases le_total (radius t) (1/2) with l|l
  · rw [collar_zero l,cyl_zero]
    exact (a.inner (t,x) l).symm
  · rw [collar_height l]
    exact (a.outer (t,x) l).symm

lemma lift_seam (u : I) (z : Up a) (x : Lab n r) (ho : allowed b i z.val)
    (e : radius (coord z) = 1) :
    liftSite u 0 z x = coneCylinder (step n r b i) (u,mk z.val x ho) := by
  rw [lift_outer u 0 z x (by linarith),collar_one e,mul_one]
  exact congrArg (fun y : Low a => cyl u y x)
    (Subtype.ext (moved_zero z 0) : movedLow z 0 0 (by linarith) = ⟨z.val,z.property.1,ho⟩)

def liftPair (A : ∀ w : Index n b i, Layout w) (r : ℕ) : Pair A r (Cone n r b i) where
  upper := {
    ext := coneCylinder (step n r b i)
    pt := coneCylinder_point _
    val := fun w => ⟨fun p => liftSite p.1 0 p.2.1 p.2.2,
      lift_cont continuous_fst continuous_const continuous_snd.fst continuous_snd.snd⟩
    base := fun _ _ _ _ _ h => lift_base _ _ _ _ h
    seam := fun u _ z x ho e => lift_seam u z x ho e }
  lower := {
    ext := ⟨fun p => coneCylinder (step n r b i) (max p.1.2 p.1.1,p.2),
      (coneCylinder _).continuous.comp
        ((continuous_fst.snd.max continuous_fst.fst).prodMk continuous_snd)⟩
    pt := fun _ => coneCylinder_point _ _
    val := fun w => ⟨fun p => cyl (max p.1.2 (p.1.1 * collar (coord p.2.1))) p.2.1 p.2.2,
      cyl_cont (continuous_fst.snd.max (continuous_fst.fst.mul
        (collar_cont.comp (coord_cont.comp continuous_snd.fst)))) continuous_snd.fst continuous_snd.snd⟩
    base := fun _ _ _ _ _ h => cyl_base _ _ _ h
    seam := fun p w z x ho h => by
      change cyl (max p.2 (p.1 * collar (coord z))) z x = cyl (max p.2 p.1) z x
      change radius (coord z) = 1 at h
      rw [collar_one h,mul_one] }
  join_ext := fun u y => congrArg (fun t => coneCylinder (step n r b i) (t,y))
    (max_eq_right (show 0 ≤ u from u.property.1))
  join_val := fun u w z x => by
    change cyl (max 0 (u * collar (coord z))) z x = liftSite u 0 (up z) x
    rw [max_eq_right (show 0 ≤ u * collar (coord z) from (u * collar (coord z)).property.1),
      ← lift_join,show movedLow z 0 0 (coord_pos z) = z from Subtype.ext (moved_zero _ _)]
  top_ext := fun u y => by
    change coneCylinder (step n r b i) (max 1 u,y) = _
    rw [max_eq_left (show u ≤ 1 from u.property.2),coneCylinder_one]
  top_val := fun u w z x => by
    change cyl (max 1 (u * collar (coord z))) z x = _
    rw [max_eq_left (show u * collar (coord z) ≤ 1 from (u * collar (coord z)).property.2),
      cyl,coneCylinder_one]

def slidePair (A : ∀ w : Index n b i, Layout w) (r : ℕ) : Pair A r (Cone n r b i) where
  upper := {
    ext := ContinuousMap.const _ (Cone n r b i).point
    pt := fun _ => rfl
    val := fun w => ⟨fun p => liftSite 1 p.1 p.2.1 p.2.2,
      lift_cont continuous_const continuous_fst continuous_snd.fst continuous_snd.snd⟩
    base := fun _ _ _ _ _ h => lift_base _ _ _ _ h
    seam := fun v w z x ho h => by
      change radius (coord z) = 1 at h
      change liftSite 1 v z x = (Cone n r b i).point
      rw [lift_outer 1 v z x (by linarith),collar_one h,one_mul,cyl,coneCylinder_one] }
  lower := {
    ext := ContinuousMap.const _ (Cone n r b i).point
    pt := fun _ => rfl
    val := fun w => ⟨_,slide_cont⟩
    base := fun _ _ _ _ _ h => cyl_base _ _ _ h
    seam := fun p _ z x _ h => slide_pt p.1 p.2 z x (Or.inl h) }
  join_ext := fun _ _ => rfl
  join_val := fun u _ z x => slide_join u z x
  top_ext := fun _ _ => rfl
  top_val := fun u _ z x => slide_pt u 1 z x (Or.inr rfl)
end Tubes
end

/-! ### Excision for the open filtration and the resulting stable coproduct -/

section
namespace Tubes
open Layout
variable {j : ℕ} {P : Type} [TopologicalSpace P] [LocallyCompactSpace P] {Y : BasedSpace.{0}}
variable {A : ∀ w : Index n b i, Layout w}

variable {a : Layout w} {X : Spaces.Objects.{0}}

lemma cone_cases (hn : 0 < n) (A : ∀ w : Index n b i, Layout w)
    {Q : Cone n r b i → Prop}
    (p : Q (Cone n r b i).point)
    (inside : ∀ w (z : Up (A w)) x, Q (incl z x))
    (side : ∀ s w (z : Low (A w)) x, Q (cyl s z x))
    (far : ∀ z x (hz : allowed b (i+1) z) (_ : allowed b i z), Away A z →
      Q (coneInclusion (step n r b i) (mk z x hz)))
    (far_side : ∀ s z x ho, Away A z → Q (coneCylinder (step n r b i) (s,mk z x ho)))
    (y) : Q y := by
  refine Cofiber.coneInd (step n r b i) (P := Q) ?_ ?_ y
  · exact layer_cases hn (Or.inr rfl) A (Q := fun u => Q (coneInclusion (step n r b i) u))
      p far inside
  · intro s
    exact layer_cases hn (Or.inl rfl) A
      (Q := fun u => Q (coneCylinder (step n r b i) (s,u)))
      (by rw [coneCylinder_point]; exact p) (fun z x ho _ => far_side s z x ho) (side s)

variable {F G : C(I × Cone n r b i,Cone n r b i)}
lemma first_start (hn : 0 < n) (h : (liftPair A r).Laws F) (y) : F (0,y) = y := by
  refine cone_cases hn A (Q := fun y => F (0,y) = y) (h.pt 0) ?_ ?_ ?_ ?_ y
  · intro w z x
    exact (h.inside 0 w z x).trans (lift_start z x)
  · intro s w z x
    rw [h.side]
    change cyl (max s (0 * collar (coord z))) z x = cyl s z x
    rw [zero_mul,max_eq_left (show 0 ≤ s from s.property.1)]
  · intro z x hz ho e
    exact (h.far 0 z x hz ho e).trans (coneCylinder_zero (step n r b i) (mk z x ho))
  · intro s z x ho e
    rw [h.far_side 0 s z x ho e]
    change coneCylinder (step n r b i) (max s 0,mk z x ho) = _
    rw [max_eq_left (show 0 ≤ s from s.property.1)]

lemma middle (hn : 0 < n) (h : (liftPair A r).Laws F) (k : (slidePair A r).Laws G) (y) :
    F (1,y) = G (0,y) := by
  refine cone_cases hn A (Q := fun y => F (1,y) = G (0,y))
    ((h.pt 1).trans (k.pt 0).symm) ?_ ?_ ?_ ?_ y
  · intro w z x
    exact (h.inside _ w z x).trans (k.inside _ w z x).symm
  · intro s w z x
    rw [h.side,k.side]
    change cyl (max s (1 * collar (coord z))) z x = slide 0 s z x
    rw [one_mul,slide_start]
  · intro z x hz ho e
    rw [h.far 1 z x hz ho e,k.far 0 z x hz ho e]
    exact coneCylinder_one (step n r b i) (mk z x ho)
  · intro s z x ho e
    rw [h.far_side 1 s z x ho e,k.far_side 0 s z x ho e]
    change coneCylinder (step n r b i) (max s 1,mk z x ho) = (Cone n r b i).point
    rw [max_eq_right (show s ≤ 1 from s.property.2),coneCylinder_one]

variable {L : Labels n r X}
    {f : BasedMap (W n i b X) (Cone n r b i)} {g : BasedMap (Cone n r b i) (W n i b X)}

lemma second_end (hn : 0 < n) (k : (slidePair A r).Laws G)
    (hf : Realizes L A f) (hg : L.Inverse A g) (y) : G (1,y) = f (g y) := by
  refine cone_cases hn A (Q := fun y => G (1,y) = f (g y))
    ((k.pt 1).trans (f.comp g).point_eq.symm) ?_ ?_ ?_ ?_ y
  · intro w z x
    rw [hg.inside,hf]
    exact (k.inside _ w z x).trans (lift_finish z x)
  · intro s w z x
    rw [hg.side,hf]
    exact (k.side _ s w z x).trans (slide_finish s z x)
  · intro z x hz ho e
    rw [hg.far z x hz e,f.point_eq]
    exact k.far _ z x hz ho e
  · intro s z x ho e
    rw [hg.far_side s z x ho e,f.point_eq]
    exact k.far_side _ s z x ho e

lemma right_homotopy (hn : 0 < n) (hf : Realizes L A f) (hg : L.Inverse A g) :
    (f.comp g).hom.HomotopicRel (BasedMap.id _).hom {(Cone n r b i).point} := by
  obtain ⟨F,h⟩ := (liftPair A r).glue hn
  obtain ⟨G,k⟩ := (slidePair A r).glue hn
  let m : C(Cone n r b i,Cone n r b i) := ⟨fun y => G (0,y),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  apply ContinuousMap.HomotopicRel.symm
  refine ContinuousMap.HomotopicRel.trans (g := m)
    ⟨⟨⟨F,first_start hn h,middle hn h k⟩,?_⟩⟩
    ⟨⟨⟨G,fun _ => rfl,second_end hn k hf hg⟩,?_⟩⟩
  · rintro t _ (rfl : _ = (Cone n r b i).point)
    exact h.pt t
  · rintro t _ (rfl : _ = (Cone n r b i).point)
    exact (k.pt t).trans (k.pt 0).symm

open private wedgeSpaceDesc from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableWedges

lemma excision (hn : 0 < n) : DiskExcision n r b i := by
  intro hs l hq hb _ X d hd
  choose A hA using hd
  let L : Labels n r X := ⟨l,hq,hb⟩
  let f : BasedMap (W n i b X) (Cone n r b i) :=
    wedgeSpaceDesc (X := fun _ => (diskSphere X i).val) d
  have hf : Realizes L A f := by
    intro w t x
    change d w (evaluate X i t (l x)) = (A w).rawDisk (t,x)
    obtain ⟨z,hz,e⟩ := hA w t
    have h := (A w).sites_unique hz
    subst z
    rcases le_total (radius t) (1/2) with h|h
    · obtain ⟨_,eq⟩ := (e x).1 h
      exact eq.trans ((A w).inner (t,x) h).symm
    · obtain ⟨_,s,es,eq⟩ := (e x).2 h
      have eh : s = height t h := Subtype.ext es
      subst s
      exact eq.trans ((A w).outer (t,x) h).symm
  obtain ⟨g,hg⟩ := L.inverse hn A
  exact ⟨f,g,fun _ _ => rfl,left_homotopy hf hg,right_homotopy hn hf hg⟩
end Tubes

theorem frames : framesStatement := by
  apply frames_of_positive
  intro n r b hn _ i _ _ _
  exact Tubes.excision (by omega)
end

end IndexGeometry.TOP05.JamesWeights.Columns
end
