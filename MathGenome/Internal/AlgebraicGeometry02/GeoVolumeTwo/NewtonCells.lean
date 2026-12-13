import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.NewtonCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
noncomputable section
namespace GeoVolumeTwo.NewtonCells
open Toric Trop Newton Set Filter Topology
open scoped Classical
universe u

private theorem minimum {α : Type} {s : Set α} (hs : s.Finite) (hn : s.Nonempty)
    (g : α → ℝ) : (mins s g).Nonempty := by
  obtain ⟨a,ha,h⟩ := hs.toFinset.exists_min_image g (by simpa using hn)
  exact ⟨a, by simpa using ha, fun b hb => h b (by simpa using hb)⟩

private theorem mhull {E : Type} [AddCommGroup E] [Module ℝ E] {α : Type}
    {s : Set α} (hs : s.Finite) (hn : s.Nonempty) (p : α → E) (g : E → ℝ)
    (lin : ∀ a b : ℝ, ∀ x y, g (a • x + b • y) = a * g x + b * g y) :
    mins (convexHull ℝ (p '' s)) g = convexHull ℝ (p '' mins s (g ∘ p)) := by
  obtain ⟨i,hi,h⟩ := minimum hs hn (g ∘ p)
  let C := convexHull ℝ (p '' mins s (g ∘ p))
  let r := g (p i)
  have bound : convexHull ℝ (p '' s) ⊆ {x | r ≤ g x ∧ (g x = r → x ∈ C)} := by
    apply convexHull_min
    · rintro _ ⟨j,hj,rfl⟩
      exact ⟨h j hj, fun e => subset_convexHull _ _ ⟨j, ⟨hj, fun k hk =>
        (show g (p j) = r from e).le.trans (h k hk)⟩, rfl⟩⟩
    · intro x hx y hy a b ha hb hab
      change r ≤ g x ∧ _ at hx
      change r ≤ g y ∧ _ at hy
      change r ≤ g _ ∧ (g _ = r → _)
      rw [lin]
      constructor
      · nlinarith [congrArg (fun z => z * r) hab, mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
      intro he
      rcases ha.eq_or_lt with e|ha'
      · subst a
        simp at hab
        subst b
        simpa using hy.2 (by simpa using he)
      rcases hb.eq_or_lt with e|hb'
      · subst b
        simp at hab
        subst a
        simpa using hx.2 (by simpa using he)
      refine convex_convexHull ℝ _ ?_ ?_ ha hb hab
      · apply hx.2
        nlinarith [congrArg (fun z => z * r) hab, mul_le_mul_of_nonneg_left hy.1 hb]
      · apply hy.2
        nlinarith [congrArg (fun z => z * r) hab, mul_le_mul_of_nonneg_left hx.1 ha]
  apply Subset.antisymm
  · intro x hx
    exact (bound hx.1).2 (le_antisymm (hx.2 _ (subset_convexHull _ _ ⟨i,hi,rfl⟩)) (bound hx.1).1)
  · have sub : C ⊆ convexHull ℝ (p '' s) :=
      convexHull_mono (image_mono (fun _ h => h.1))
    have le : C ⊆ {x | g x ≤ r} := by
      apply convexHull_min
      · rintro _ ⟨j,hj,rfl⟩
        exact hj.2 _ hi
      · intro x hx y hy a b ha hb hab
        change g _ ≤ r
        rw [lin]
        change g x ≤ r at hx
        change g y ≤ r at hy
        nlinarith [congrArg (fun z => z * r) hab, mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
    exact fun _ hx => ⟨sub hx, fun _ hy => le_trans (le hx) (bound hy).1⟩

private theorem perturb {s : Set M} (hs : s.Finite) (hn : s.Nonempty) (g h : M → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, mins s (fun a => g a + t * h a) = mins (mins s g) h := by
  obtain ⟨a,ha,hh⟩ := minimum (hs.subset (show mins s g ⊆ s from fun _ k => k.1))
    (minimum hs hn g) h
  have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ b ∈ s, g a < g b → g a + t*h a < g b + t*h b := by
    apply (eventually_all_finite hs).2
    intro b _
    by_cases k : g a < g b
    · have e := (show Continuous (fun t : ℝ => g b + t*h b - (g a + t*h a)) by fun_prop).continuousAt
        (x := 0) |>.eventually (lt_mem_nhds (show 0 < g b + 0*h b - (g a + 0*h a) by simpa using k))
      exact e.mono fun _ ht _ => sub_pos.mp ht
    exact Eventually.of_forall fun _ h' => (k h').elim
  filter_upwards [ev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
  have pos : 0 < t := ht'
  have aux : ∀ b ∈ s, g a + t*h a ≤ g b + t*h b := by
    intro b hb
    rcases (ha.2 b hb).eq_or_lt with e|e
    · rw [e]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hh b ⟨hb,fun j hj =>
        e.ge.trans (ha.2 j hj)⟩) pos.le) _
    exact (ht b hb e).le
  ext b
  constructor
  · intro k
    have l := k.2 a ha.1
    change g b + t*h b ≤ g a + t*h a at l
    have e := (ha.2 b k.1).eq_or_lt.resolve_right fun q => (ht b k.1 q).not_ge l
    rw [e] at l
    exact ⟨⟨k.1,fun j hj => e.ge.trans (ha.2 j hj)⟩, fun j hj =>
      (le_of_mul_le_mul_left (le_of_add_le_add_left l) pos).trans (hh j hj)⟩
  · intro k
    exact ⟨k.1.1,fun j hj => le_trans (add_le_add (k.1.2 _ ha.1)
      (mul_le_mul_of_nonneg_left (k.2 a ha) pos.le)) (aux j hj)⟩

variable {K : Type u} [Field K] (v : RealVal K) (f : CoordLaurent K 2)
private abbrev supp := (f.coeff.support : Set M)
private theorem sn (hf : f ≠ 0) : (supp f).Nonempty :=
  Finsupp.support_nonempty_iff.mpr (fun e => hf (AddMonoidAlgebra.coeff_injective e))
private def score (w : P) (a : M) := (liftPt v f a).2 + valAt w a
private theorem act (w : P) : active v f w = mins (supp f) (score v f w) := by
  have e (m : M) (hm : m ∈ f.coeff.support) :
      weight v f w m = ↑(score v f w m) := by
    simp [weight, nu, Finsupp.mem_support_iff.mp hm, score, liftPt, valAt, pt,
      dot, Trop.pairing, Fin.sum_univ_two, WithTop.coe_add]
  ext m
  simp only [active, mins, mem_ofPred_eq, supp, Finset.mem_coe]
  apply and_congr_right
  intro hm
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [e m hm,e j hj,WithTop.coe_le_coe]

private theorem an (hf : f ≠ 0) (w : P) : (active v f w).Nonempty := by
  rw [act]
  exact minimum (Finset.finite_toSet _) (sn f hf) _

private theorem projection (hf : f ≠ 0) (w : P) :
    Prod.fst '' lower v f w = cell v f w := by
  unfold lower hull cell
  rw [mhull (Finset.finite_toSet _) (sn f hf) _ _ (by
    intros; simp [dot]; ring), act]
  exact (LinearMap.fst ℝ P ℝ).image_convexHull _ |>.trans (by rw [image_image]; rfl)

private theorem pe (hf : f ≠ 0) (w d : P) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, active v f (w + t • d) = face (active v f w) d := by
  filter_upwards [perturb (Finset.finite_toSet _) (sn f hf) (score v f w) (valAt d)] with t ht
  rw [act,act,face,← ht]
  congr 1
  funext a
  simp [score,valAt,dot]
  ring

private abbrev L := P × ℝ
private def mix (g : L → ℝ) (p q : L) : L :=
  (-g q / (g p - g q)) • p + (g p / (g p - g q)) • q

private def slice (s : Set L) (g : L → ℝ) :=
  {p ∈ s | g p = 0} ∪ image2 (mix g) {p ∈ s | 0 < g p} {p ∈ s | g p < 0}

private def affine (g : L → ℝ) :=
  ∀ (p q : L) (a b : ℝ), a+b = 1 → g (a • p + b • q) = a*g p + b*g q

private theorem slice_fin {s : Set L} (hs : s.Finite) (g : L → ℝ) :
    (slice s g).Finite :=
  (hs.sep _).union ((hs.sep _).image2 _ (hs.sep _))

private theorem slice_mem {s : Set L} {g : L → ℝ} (hg : affine g) {p : L}
    (hp : p ∈ slice s g) : g p = 0 ∧ p ∈ convexHull ℝ s := by
  rcases hp with ⟨hp,e⟩|⟨x,⟨hx,u⟩,y,⟨hy,v⟩,rfl⟩
  · exact ⟨e,subset_convexHull _ _ hp⟩
  have d : 0 < g x - g y := by linarith
  have e : -g y/(g x-g y) + g x/(g x-g y) = 1 := by field_simp; ring
  constructor
  · rw [mix,hg _ _ _ _ e]; ring
  · exact convex_convexHull ℝ _ (subset_convexHull _ _ hx) (subset_convexHull _ _ hy)
      (div_nonneg (by linarith) d.le) (div_nonneg u.le d.le) e

private theorem eliminate {s : Set L} (hs : s.Finite) (g h : L → ℝ) (hh : affine h)
    (h0 : ∀ p ∈ slice s g, 0 ≤ h p) : ∃ t : ℝ, ∀ p ∈ s, 0 ≤ h p + t*g p := by
  let A := {p ∈ s | 0 < g p}
  let B := {p ∈ s | g p < 0}
  have sep : ∃ t : ℝ, (∀ p ∈ A, -h p/g p ≤ t) ∧ (∀ q ∈ B, t ≤ -h q/g q) := by
    by_cases ha : A.Nonempty
    · obtain ⟨x,hx,m⟩ := minimum (hs.sep _) ha (fun x => -(-h x / g x))
      refine ⟨-h x / g x, fun p hp => neg_le_neg_iff.mp (m p hp), ?_⟩
      intro y hy
      have u := hx.2
      have v := hy.2
      have d : 0 < g x - g y := by linarith
      have e : -g y/(g x-g y) + g x/(g x-g y) = 1 := by field_simp; ring
      have r := h0 _ (Or.inr ⟨x,hx,y,hy,rfl⟩)
      rw [mix,hh _ _ _ _ e] at r
      field_simp at r
      rw [div_le_iff₀ u,div_mul_eq_mul_div,le_div_iff_of_neg v]
      linarith
    by_cases hb : B.Nonempty
    · obtain ⟨y,hy,m⟩ := minimum (hs.sep _) hb (fun y => -h y / g y)
      exact ⟨_,fun x hx => (ha ⟨x,hx⟩).elim,m⟩
    exact ⟨0,fun x hx => (ha ⟨x,hx⟩).elim,fun y hy => (hb ⟨y,hy⟩).elim⟩
  obtain ⟨t,lo,hi⟩ := sep
  refine ⟨t,fun p hp => ?_⟩
  rcases lt_trichotomy (g p) 0 with a|a|a
  · linarith [(le_div_iff_of_neg a).mp (hi _ ⟨hp,a⟩)]
  · simpa [a] using h0 p (Or.inl ⟨hp,a⟩)
  · linarith [(div_le_iff₀ a).mp (lo _ ⟨hp,a⟩)]

private theorem supportPlane {s : Set L} (hs : s.Finite) (p : L)
    (hp : ∀ q ∈ convexHull ℝ s, q.1 = p.1 → p.2 ≤ q.2) :
    ∃ w : P, ∀ q ∈ convexHull ℝ s, p.2 + dot w p.1 ≤ q.2 + dot w q.1 := by
  let g (i : Fin 2) (q : L) := q.1 i - p.1 i
  have ga (i) : affine (g i) := by
    intro x y a b e
    simp [g]
    nlinarith [congrArg (fun t => t * p.1 i) e]
  have aux : ∀ q ∈ slice (slice s (g 0)) (g 1), 0 ≤ q.2 - p.2 := by
    intro q hq
    obtain ⟨e,h⟩ := slice_mem (ga 1) hq
    have sub : convexHull ℝ (slice s (g 0)) ⊆ {x | g 0 x = 0} ∩ convexHull ℝ s := by
      apply convexHull_min (fun _ hx => slice_mem (ga 0) hx)
      refine Convex.inter ?_ (convex_convexHull _ _)
      intro x hx y hy a b _ _ hab
      change g 0 _ = 0
      rw [ga 0 _ _ _ _ hab,show g 0 x = 0 from hx,show g 0 y = 0 from hy]
      ring
    apply sub_nonneg.mpr (hp _ (sub h).2 _)
    funext i
    fin_cases i
    · exact sub_eq_zero.mp (sub h).1
    · exact sub_eq_zero.mp e
  obtain ⟨b,hb⟩ := eliminate (slice_fin hs (g 0)) (g 1) (fun q => q.2-p.2) (by
    intro x y a b e; simp; nlinarith [congrArg (fun t => t * p.2) e]) aux
  obtain ⟨a,ha⟩ := eliminate hs (g 0) (fun q => q.2-p.2 + b*g 1 q) (by
    intro x y a c e; dsimp only; rw [ga 1 _ _ _ _ e]; simp
    nlinarith [congrArg (fun t => t * p.2) e]) hb
  let w : P := ![a,b]
  let k (q : L) := q.2 + dot w q.1
  refine ⟨w,show convexHull ℝ s ⊆ {q | k p ≤ k q} from convexHull_min ?_ ?_⟩
  · intro q hq
    change k p ≤ k q
    specialize ha q hq
    simp [k,w,dot,g] at ha ⊢
    linarith
  · intro x hx y hy c d hc hd e
    change k p ≤ k _
    have eq : k (c • x + d • y) = c*k x+d*k y := by simp [k,dot]; ring
    rw [eq]
    nlinarith [mul_le_mul_of_nonneg_left (show k p ≤ k x from hx) hc,
      mul_le_mul_of_nonneg_left (show k p ≤ k y from hy) hd, congrArg (fun t => t*k p) e]

private theorem coverage (hf : f ≠ 0) :
    (⋃ w, cell v f w) = convexHull ℝ (pt '' supp f) := by
  have ep : Prod.fst '' hull v f = convexHull ℝ (pt '' supp f) :=
    (LinearMap.fst ℝ P ℝ).image_convexHull _ |>.trans (by rw [image_image]; rfl)
  rw [← ep]
  apply Subset.antisymm
  · apply iUnion_subset
    intro w
    rw [← projection v f hf]
    exact image_mono fun _ hx => hx.1
  rintro _ ⟨x,hx,rfl⟩
  have fin := (Finset.finite_toSet f.coeff.support).image (liftPt v f)
  obtain ⟨p,hp,hmin⟩ := ((fin.isCompact_convexHull ℝ).inter_right
    (isClosed_eq continuous_fst (continuous_const (y := x.1)))).exists_isMinOn
    ⟨x,hx,rfl⟩ continuous_snd.continuousOn
  obtain ⟨w,hw⟩ := supportPlane fin p (fun q hq e => hmin ⟨hq,e.trans hp.2⟩)
  exact mem_iUnion.mpr ⟨w,by rw [← projection v f hf]; exact ⟨p,⟨hp.1,hw⟩,hp.2⟩⟩

private theorem common {w z : P} {p : L} (hp : p ∈ lower v f w)
    (h : p.1 ∈ cell v f z) (hf : f ≠ 0) : p ∈ lower v f z := by
  rw [← projection v f hf] at h
  obtain ⟨q,hq,e⟩ := h
  refine ⟨hp.1,fun r hr => le_trans ?_ (hq.2 r hr)⟩
  have k := hp.2 q hq.1
  dsimp only at k ⊢
  rw [e] at k ⊢
  linarith

private theorem interFace (hf : f ≠ 0) (w z : P)
    (h : (cell v f w ∩ cell v f z).Nonempty) :
    cell v f w ∩ cell v f z = mins (cell v f w) (dot (z-w)) := by
  obtain ⟨x,hx,hz⟩ := h
  rw [← projection v f hf] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  have hq := common v f hp hz hf
  have eq (q : L) (hq' : q ∈ lower v f w) :
      q.2 + dot z q.1 - (p.2 + dot z p.1) = dot (z-w) q.1 - dot (z-w) p.1 := by
    have e := le_antisymm (hp.2 q hq'.1) (hq'.2 p hp.1)
    simp [dot] at e ⊢
    linarith
  have m : p.1 ∈ mins (cell v f w) (dot (z-w)) := by
    rw [← projection v f hf]
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    rintro _ ⟨q,h,rfl⟩
    exact sub_nonneg.mp ((eq q h) ▸ sub_nonneg.mpr (hq.2 q h.1) :
      0 ≤ dot (z-w) q.1 - dot (z-w) p.1)
  ext y
  simp only [mins,mem_inter_iff,mem_ofPred_eq]
  apply and_congr_right
  intro hy
  rw [← projection v f hf] at hy
  obtain ⟨q,h,rfl⟩ := hy
  constructor
  · intro k x hx
    apply le_trans _ (m.2 x hx)
    apply sub_nonpos.mp
    rw [← eq q h]
    exact sub_nonpos.mpr ((common v f h k hf).2 p hp.1)
  · intro k
    rw [← projection v f hf]
    refine ⟨q,⟨h.1,fun r hr => le_trans ?_ (hq.2 r hr)⟩,rfl⟩
    apply sub_nonpos.mp
    rw [eq q h]
    exact sub_nonpos.mpr (k _ m.1)

private theorem orderCell (hf : f ≠ 0) (w z : P) :
    cell v f w ⊆ cell v f z ↔ dual v f z ⊆ dual v f w := by
  constructor
  · intro h t ht a ha
    apply ht
    have e : liftPt v f a ∈ lower v f w := by
      unfold lower hull
      rw [mhull (Finset.finite_toSet _) (sn f hf) _ _ (by intros; simp [dot]; ring)]
      rw [act] at ha
      exact subset_convexHull _ _ ⟨a,ha,rfl⟩
    have l := common v f e (h (subset_convexHull _ _ ⟨a,ha,rfl⟩)) hf
    rw [act]
    exact ⟨ha.1,fun b hb => l.2 _ (subset_convexHull _ _ ⟨b,hb,rfl⟩)⟩
  · intro h
    exact convexHull_mono (image_mono (show active v f w ⊆ active v f z from
      h (show z ∈ dual v f z from Subset.rfl)))

private theorem sameFace {s : Set M} {d : P} :
    face s d = s ↔ ∀ a ∈ s, ∀ b ∈ s, valAt d a = valAt d b := by
  constructor
  · intro e a ha b hb
    exact le_antisymm ((show a ∈ face s d from e.symm ▸ ha).2 b hb)
      ((show b ∈ face s d from e.symm ▸ hb).2 a ha)
  exact fun h => Subset.antisymm (fun _ k => k.1) (fun a ha => ⟨ha,fun b hb => (h a ha b hb).le⟩)

private theorem constFace {w z : P} (hz : z ∈ dual v f w) :
    face (active v f w) (z-w) = active v f w := by
  apply sameFace.mpr
  change active v f w ⊆ active v f z at hz
  rw [act,act] at hz
  rw [act]
  intro a ha b hb
  have e := le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)
  have e' := le_antisymm ((hz ha).2 b hb.1) ((hz hb).2 a ha.1)
  simp [score,valAt,dot] at e e' ⊢
  linarith

private theorem dualClosure (hf : f ≠ 0) (w : P) :
    closure {z | active v f z = active v f w} = dual v f w := by
  apply Subset.antisymm
  · apply closure_minimal (fun z h => (show active v f z = active v f w from h).ge)
    have eq : dual v f w = ⋂ a ∈ active v f w, ⋂ b ∈ supp f,
        {z | score v f z a ≤ score v f z b} := by
      ext z
      simp only [dual,mem_ofPred_eq,mem_iInter]
      rw [act v f z]
      exact ⟨fun h a ha => (h ha).2,fun h a ha => ⟨ha.1,h a ha⟩⟩
    change IsClosed (dual v f w)
    rw [eq]
    exact isClosed_biInter fun i _ => isClosed_biInter fun j _ =>
      isClosed_le (by unfold score valAt dot; fun_prop) (by unfold score valAt dot; fun_prop)
  · intro z hz
    -- Approach z from w along the segment, using strictness at w.
    have ht : Tendsto (fun t : ℝ => z + t • (w-z)) (𝓝[>] 0) (𝓝 z) := by
      simpa using (show Continuous (fun t : ℝ => z + t • (w-z)) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    apply mem_closure_of_tendsto ht
    filter_upwards [pe v f hf z (w-z)] with t h
    rw [h]
    change active v f w ⊆ active v f z at hz
    obtain ⟨a,ha⟩ := an v f hf w
    rw [act,act] at hz
    rw [act] at ha
    rw [act,act]
    have rel {x y} (hx : x ∈ mins (supp f) (score v f z)) (hy : y ∈ mins (supp f) (score v f z)) :
        valAt (w-z) x ≤ valAt (w-z) y ↔ score v f w x ≤ score v f w y := by
      have k := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
      simp [score,valAt,dot] at k ⊢
      constructor <;> intro <;> linarith
    exact Subset.antisymm (fun x hx => ⟨hx.1.1,fun b hb =>
      ((rel hx.1 (hz ha)).mp (hx.2 a (hz ha))).trans (ha.2 b hb)⟩)
      (fun x hx => ⟨hz hx,fun y hy => (rel (hz hx) hy).mpr (hx.2 y hy.1)⟩)

private theorem inj : Function.Injective pt := by
  intro x y h
  funext i
  simpa [pt] using congrFun h i

theorem subdivision : Newton.subdivision.{u} := by
  intro K _ v f hf
  refine ⟨?_,coverage v f hf,fun w => ⟨an v f hf w,projection v f hf w,?_,
    interFace v f hf w,?_,orderCell v f hf w,dualClosure v f hf w,?_⟩⟩
  · exact ((Finset.finite_toSet f.coeff.support).powerset.image
      (fun s => convexHull ℝ (pt '' s))).subset (by
        rintro _ ⟨w,rfl⟩
        exact ⟨active v f w,fun a ha => ha.1,rfl⟩)
  · intro d
    obtain ⟨t,h⟩ := (pe v f hf w d).exists
    refine ⟨w + t • d,?_⟩
    unfold cell
    rw [h,mhull ((Finset.finite_toSet f.coeff.support).subset
      (show active v f w ⊆ supp f from fun _ ha => ha.1)) (an v f hf w) _ _
      (by intros; simp [dot]; ring)]
    rfl
  · constructor
    · rintro ⟨a,ha,b,hb,ne⟩
      exact ⟨pt a,subset_convexHull _ _ ⟨a,ha,rfl⟩,pt b,
        subset_convexHull _ _ ⟨b,hb,rfl⟩,inj.ne ne⟩
    · intro h
      by_contra k
      obtain ⟨a,ha⟩ := an v f hf w
      have e : active v f w = {a} := eq_singleton_iff_unique_mem.mpr
        ⟨ha,fun b hb => by_contra fun ne => k ⟨b,hb,a,ha,ne⟩⟩
      simp [cell,e] at h
  · intro d
    obtain ⟨ε,hε,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (pe v f hf w d)
    exact ⟨ε,hε,fun t ht h' => h ⟨ht,h'⟩⟩

private def turn (d : P) : P := ![-d 1,d 0]
private def len (d : P) := d 0 * d 0 + d 1 * d 1
private theorem pos {d : P} (h : d ≠ 0) : 0 < len d := by
  unfold len
  by_cases e : d 0 = 0
  · have k : d 1 ≠ 0 := fun k => h (by funext i; fin_cases i <;> assumption)
    nlinarith [sq_pos_of_ne_zero k]
  nlinarith [sq_pos_of_ne_zero e]

private theorem orth {d x : P} (hd : d ≠ 0) :
    dot x d = 0 ↔ x ∈ spanLine (turn d) := by
  constructor
  · intro e
    refine ⟨dot x (turn d) / len d,?_⟩
    have l := pos hd
    funext i
    fin_cases i <;> simp [turn,dot] at e ⊢ <;> field_simp <;> unfold len
    · nlinarith [congrArg (fun t => t*d 0) e]
    · nlinarith [congrArg (fun t => t*d 1) e]
  · rintro ⟨t,rfl⟩
    simp [turn,dot]; ring

private theorem norm_eq (a b : M) : pt (rot (b-a)) = turn (pt b - pt a) := by
  funext i; fin_cases i <;> simp [rot,turn,pt]

private theorem onLine {d : P} {a b : M} (ne : a ≠ b) :
    valAt d a = valAt d b ↔ d ∈ spanLine (pt (rot (b-a))) := by
  rw [norm_eq,← orth (sub_ne_zero.mpr (inj.ne ne.symm))]
  simp [valAt,dot]
  constructor <;> intro <;> linarith

private theorem line_eq {d x : P} (h : d ∈ spanLine x) (hd : d ≠ 0) :
    spanLine d = spanLine x := by
  obtain ⟨t,rfl⟩ := h
  have ht : t ≠ 0 := by rintro rfl; simp at hd
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u*t,(mul_smul _ _ _).symm⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u/t,by rw [← mul_smul,div_mul_cancel₀ _ ht]⟩

private theorem segVal {a b c : M} (h : pt c ∈ segment ℝ (pt a) (pt b)) (d : P) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y = 1 ∧ valAt d c = x*valAt d a+y*valAt d b ∧
      pt c = x • pt a + y • pt b := by
  obtain ⟨x,y,hx,hy,e,k⟩ := h
  refine ⟨x,y,hx,hy,e,?_,k.symm⟩
  unfold valAt
  rw [← k]
  simp [dot]; ring

private theorem endFace {s : Set M} {a b : M} (e : ends s a b) (d : P) :
    face s d = s ↔ valAt d a = valAt d b := by
  rw [sameFace]
  refine ⟨fun k => k _ e.1 _ e.2.1,fun k => ?_⟩
  have aux (c) (hc : c ∈ s) : valAt d c = valAt d b := by
    obtain ⟨x,y,_,_,h,l,_⟩ := segVal (e.2.2.2 c hc) d
    rw [l,k,← add_mul,h,one_mul]
  exact fun c hc j hj => (aux c hc).trans (aux j hj).symm

private theorem splitPrim {a : M} (h : a ≠ 0) :
    ∃ (r : ℕ) (u : M), 0 < r ∧ primitive u ∧ primitive (rot u) ∧ a = r • u := by
  let r := Int.gcd (a 0) (a 1)
  have hr : 0 < r := by
    by_cases e : a 0 = 0
    · exact Int.gcd_pos_of_ne_zero_right _ (fun k => h (by funext i; fin_cases i <;> assumption))
    exact Int.gcd_pos_of_ne_zero_left _ e
  obtain ⟨x,hx⟩ := Int.gcd_dvd_left (a 0) (a 1)
  obtain ⟨y,hy⟩ := Int.gcd_dvd_right (a 0) (a 1)
  change a 0 = (r : ℤ)*x at hx
  change a 1 = (r : ℤ)*y at hy
  let A := Int.gcdA (a 0) (a 1)
  let B := Int.gcdB (a 0) (a 1)
  have eq : A*x + B*y = 1 := by
    have k : (r : ℤ) = a 0*A+a 1*B := Int.gcd_eq_gcd_ab _ _
    rw [hx,hy] at k
    apply mul_left_cancel₀ (show (r : ℤ) ≠ 0 by positivity)
    linarith
  refine ⟨r,![x,y],hr,⟨A,B,eq⟩,⟨-B,A,?_⟩,?_⟩
  · simp [rot]; linarith
  · funext i
    fin_cases i <;> simp <;> assumption

theorem degeneracies : Newton.degeneracies.{u} := by
  intro K _ v f _
  refine ⟨fun h => eq_empty_of_forall_notMem (fun w hw => h ?_),?_,?_⟩
  · obtain ⟨a,ha,b,hb,ne⟩ := hw
    exact ⟨a,ha.1,b,hb.1,ne⟩
  · intro d hd he w hw
    obtain ⟨a,ha,b,hb,ne⟩ := hw
    ext z
    change z ∈ dual v f w ↔ z-w ∈ spanLine d
    constructor
    · intro hz
      rw [line_eq ((onLine ne).mp (sameFace.mp he a ha.1 b hb.1)) hd]
      exact (onLine ne).mp (sameFace.mp (constFace v f hz) a ha b hb)
    · rintro ⟨t,e⟩
      change active v f w ⊆ active v f z
      rw [act,act]
      intro x hx
      refine ⟨hx.1,fun y hy => ?_⟩
      have eq := sameFace.mp he x hx.1 y hy
      have k := hx.2 y hy
      rw [show z = t • d + w from (sub_eq_iff_eq_add.mp e)]
      simp [score,valAt,dot] at k eq ⊢
      linarith [congrArg (fun r => t*r) eq]
  · intro w h
    exact eq_singleton_iff_unique_mem.mpr ⟨Subset.rfl,fun z hz =>
      by_contra fun ne => h ⟨z-w,sub_ne_zero.mpr ne,constFace v f hz⟩⟩

private theorem coords {d x y : P} (hd : d ≠ 0) (e : dot d x = dot d y)
    (k : dot (turn d) x = dot (turn d) y) : x = y := by
  have h : dot (x-y) d = 0 := by simp [dot] at e ⊢; linarith
  obtain ⟨t,ht⟩ := (orth hd).mp h
  have l : dot (turn d) (x-y) = 0 := by simp [dot] at k ⊢; linarith
  rw [ht,show dot (turn d) (t • turn d) = t*len d by simp [dot,turn,len]; ring] at l
  rw [(mul_eq_zero.mp l).resolve_right (pos hd).ne',zero_smul] at ht
  exact sub_eq_zero.mp ht

private theorem lineEnds {s : Set M} (hs : s.Finite) (hn : s.Nontrivial)
    {d : P} (hd : d ≠ 0) (e : face s d = s) :
    ∃ a b, ends s a b ∧ valAt (turn d) b < valAt (turn d) a := by
  let g := valAt (turn d)
  obtain ⟨a,ha,ma⟩ := minimum hs hn.nonempty (fun x => -g x)
  obtain ⟨b,hb,mb⟩ := minimum hs hn.nonempty g
  have top (x) (hx : x ∈ s) : g x ≤ g a := neg_le_neg_iff.mp (ma x hx)
  have const := sameFace.mp e
  have lt : g b < g a := by
    apply lt_of_le_of_ne (mb a ha)
    intro k
    obtain ⟨x,hx,y,hy,ne⟩ := hn
    exact ne (inj (coords hd (const x hx y hy)
      (le_antisymm ((top x hx).trans (k.ge.trans (mb y hy)))
        ((top y hy).trans (k.ge.trans (mb x hx))))))
  refine ⟨a,b,⟨ha,hb,fun eq => lt.ne (congrArg g eq.symm),?_⟩,lt⟩
  intro x hx
  let t := (g x - g b)/(g a-g b)
  have p : 0 < g a - g b := sub_pos.mpr lt
  have h : 0 ≤ t := div_nonneg (sub_nonneg.mpr (mb x hx)) p.le
  have h' : t ≤ 1 := (div_le_one p).mpr (by linarith [top x hx])
  refine ⟨t,1-t,h,sub_nonneg.mpr h',by ring,coords hd ?_ ?_⟩
  · have u := const a ha x hx
    have v := const b hb x hx
    simp [valAt,dot] at u v ⊢
    linarith [congrArg (fun r => t*r) u,congrArg (fun r => t*r) v]
  · have u : t*(g a-g b) = g x-g b := div_mul_cancel₀ _ p.ne'
    simp [g,valAt,dot] at u ⊢
    linarith

private theorem fconst (s : Set M) (d : P) : face (face s d) d = face s d :=
  sameFace.mpr fun _ ha _ hb => le_antisymm (ha.2 _ hb.1) (hb.2 _ ha.1)

private theorem oriented {s : Set M} (hs : s.Finite) {d : P} (hd : d ≠ 0)
    (hn : (face s d).Nontrivial) :
    ∃ a b, side s a b ∧ ends (face s d) a b ∧
      ∃ t : ℝ, 0 < t ∧ d = t • pt (rot (b-a)) := by
  obtain ⟨a,b,h,k⟩ := lineEnds (hs.subset (fun _ hx => hx.1)) hn hd (fconst s d)
  obtain ⟨t,e⟩ := (onLine h.2.2.1).mp ((endFace h d).mp (fconst s d))
  have tp : 0 < t := by
    rw [norm_eq] at e
    rw [e] at k
    have l := pos (sub_ne_zero.mpr (inj.ne h.2.2.1.symm))
    by_contra! r
    have := mul_nonpos_of_nonpos_of_nonneg r l.le
    simp [valAt,turn,dot,len] at k this
    linarith
  refine ⟨a,b,?_,h,t,tp,e⟩
  have he : face s d = face s (pt (rot (b-a))) := by
    rw [e]
    ext x
    simp only [face,mins,mem_ofPred_eq]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro y
    apply forall_congr'
    intro _
    have sc (n : P) (a : M) : valAt (t • n) a = t*valAt n a := by simp [valAt,dot]; ring
    rw [sc,sc,mul_le_mul_iff_right₀ tp]
  rw [he] at h
  exact h

private theorem pointMin {s : Set M} {d : P} {a : M} :
    face s d = {a} ↔ a ∈ s ∧ ∀ b ∈ s, b ≠ a → valAt d a < valAt d b := by
  rw [eq_singleton_iff_unique_mem]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h.1,fun b hb ne => lt_of_le_of_ne (h.2 b hb) fun e =>
      ne (k b ⟨hb,fun c hc => e.ge.trans (h.2 c hc)⟩)⟩
  · rintro ⟨ha,k⟩
    refine ⟨⟨ha,fun b hb => ?_⟩,fun b hb => by_contra fun ne =>
      (k b hb.1 ne).not_ge (hb.2 a ha)⟩
    by_cases h : b = a
    · rw [h]
    exact (k b hb h).le

private theorem cornerMem {s : Set M} {a : M} (h : corner s a) : a ∈ s := by
  obtain ⟨d,e⟩ := h
  exact (pointMin.mp e).1

private theorem inh {s : Set M} (hs : s.Finite) (hn : s.Nonempty) {d : P}
    {a : M} (h : corner (face s d) a) : corner s a := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨t,ht⟩ := (perturb hs hn (valAt d) (valAt w)).exists
  refine ⟨d + t • w,?_⟩
  rw [← hw,face,face,face,← ht]
  congr 1
  funext i
  simp [valAt,dot]; ring

private theorem segCorner {s : Set M} {a b : M} (e : ends s a b) :
    corner s a := by
  let d := pt a - pt b
  have lt : valAt d a > valAt d b := by
    have h := pos (sub_ne_zero.mpr (inj.ne e.2.2.1))
    simp [valAt,d,dot,len] at h ⊢
    linarith
  refine ⟨-d,pointMin.mpr ⟨e.1,?_⟩⟩
  intro x hx ne
  obtain ⟨u,v,hu,hv,eq,k,l⟩ := segVal (e.2.2.2 x hx) d
  have p : 0 < v := hv.lt_of_ne fun h => ne (inj (by
    rw [← h] at l eq
    simpa [show u = 1 by linarith] using l))
  have g : valAt d x < valAt d a := by
    nlinarith [mul_lt_mul_of_pos_left lt p,congrArg (fun r => r * valAt d a) eq]
  simp [valAt,dot] at g ⊢
  linarith

private theorem sideCorners {s : Set M} (hs : s.Finite) {a b : M} (h : side s a b) :
    corner s a ∧ corner s b := by
  have hn : s.Nonempty := ⟨a,h.1.1⟩
  refine ⟨inh hs hn (segCorner h),inh hs hn (d := pt (rot (b-a))) (segCorner (b := a) ⟨h.2.1,h.1,h.2.2.1.symm,fun c hc => by rw [segment_symm]; exact h.2.2.2 c hc⟩)⟩

private theorem onlyEnds {s t : Set M} {a b x : M} (sub : t ⊆ s)
    (h : ends t a b) (hx : x ∈ t) (c : corner s x) : x = a ∨ x = b := by
  obtain ⟨d,hd⟩ := c
  by_contra! ne
  have l := (pointMin.mp hd).2 a (sub h.1) ne.1.symm
  have r := (pointMin.mp hd).2 b (sub h.2.1) ne.2.symm
  obtain ⟨u,v,hu,hv,eq,k,_⟩ := segVal (h.2.2.2 x hx) d
  rcases hu.eq_or_lt with e|p
  · rw [← e] at eq k
    rw [show v = 1 by linarith] at k
    linarith
  nlinarith [mul_lt_mul_of_pos_left l p,mul_le_mul_of_nonneg_left r.le hv,
    congrArg (fun z => z*valAt d x) eq]

private theorem crossVal (a b c : M) :
    valAt (pt (rot (b-a))) c - valAt (pt (rot (b-a))) a =
    -(valAt (pt (rot (c-a))) b - valAt (pt (rot (c-a))) a) := by
  simp [norm_eq,valAt,turn,dot]; ring

private theorem uniqueOut {s : Set M} (hs : s.Finite) {a b c : M}
    (h : side s a b) (k : side s a c) : c = b := by
  have l := h.1.2 c k.2.1.1
  have r := k.1.2 b h.2.1.1
  have hc : c ∈ face s (pt (rot (b-a))) :=
    ⟨k.2.1.1,fun x hx => le_trans (by linarith [crossVal a b c]) (h.1.2 x hx)⟩
  exact (onlyEnds (fun _ hm => hm.1) h hc (sideCorners hs k).2).resolve_left k.2.2.1.symm

private theorem uniqueIn {s : Set M} (hs : s.Finite) {a b c : M}
    (h : side s b a) (k : side s c a) : c = b := by
  have l := h.2.1.2 c k.1.1
  have r := k.2.1.2 b h.1.1
  have eq : valAt (pt (rot (a-b))) c - valAt (pt (rot (a-b))) a =
      -(valAt (pt (rot (a-c))) b - valAt (pt (rot (a-c))) a) := by
    simp [norm_eq,valAt,turn,dot]; ring
  have hc : c ∈ face s (pt (rot (a-b))) :=
    ⟨k.1.1,fun x hx => le_trans (by linarith) (h.2.1.2 x hx)⟩
  exact (onlyEnds (fun _ hm => hm.1) h hc (sideCorners hs k).1).resolve_right k.2.2.1

private def adj (s : Set M) (a b : M) := side s a b ∨ side s b a
private theorem adjMem {s : Set M} {a b : M} (h : adj s a b) : b ∈ s ∧ b ≠ a := by
  rcases h with h|h
  · exact ⟨h.2.1.1,h.2.2.1.symm⟩
  · exact ⟨h.1.1,h.2.2.1⟩

private theorem adjCorner {s : Set M} (hs : s.Finite) {a b : M} (h : adj s a b) :
    corner s b :=
  h.elim (fun k => (sideCorners hs k).2) (fun k => (sideCorners hs k).1)

private theorem nontriv {s : Set M} (h : ¬ flat s) : s.Nontrivial := by
  by_contra k
  exact h ⟨![1,0],fun e => by simpa using congrFun e 0,
    sameFace.mpr fun a ha b hb => congrArg _ (by_contra fun ne => k ⟨a,ha,b,hb,ne⟩)⟩

private theorem nextOrConst {s : Set M} (hs : s.Finite) (nf : ¬ flat s)
    {a : M} {n : P} (hn : face s n = {a}) (g : P) :
    ∃ k : ℝ, (∀ x ∈ s, k * (valAt n x - valAt n a) ≤ valAt g x - valAt g a) ∧
      (g = k • n ∨ ∃ b, adj s a b ∧ k * (valAt n b - valAt n a) = valAt g b - valAt g a) := by
  have ha := pointMin.mp hn
  have ne : {x ∈ s | x ≠ a}.Nonempty := by
    obtain ⟨x,hx,y,hy,e⟩ := nontriv nf
    by_cases h : x = a
    · exact ⟨y,hy,fun k => e (h.trans k.symm)⟩
    exact ⟨x,hx,h⟩
  let R (x : M) := (valAt g x - valAt g a)/(valAt n x - valAt n a)
  obtain ⟨x,hx,m⟩ := minimum (hs.sep _) ne R
  let k := R x
  have eq : k*(valAt n x - valAt n a) = valAt g x - valAt g a :=
    div_mul_cancel₀ _ (sub_pos.mpr (ha.2 x hx.1 hx.2)).ne'
  have lo (y) (hy : y ∈ s) : k*(valAt n y - valAt n a) ≤ valAt g y - valAt g a := by
    by_cases e : y = a
    · simp [e]
    exact (le_div_iff₀ (sub_pos.mpr (ha.2 y hy e))).mp (m y ⟨hy,e⟩)
  refine ⟨k,lo,?_⟩
  by_cases he : g = k • n
  · exact Or.inl he
  right
  let d := g - k • n
  have ev (y : M) : valAt d y = valAt g y - k*valAt n y := by
    simp [valAt,d,dot]; ring
  have am : a ∈ face s d := by
    refine ⟨ha.1,fun y hy => ?_⟩
    rw [ev,ev]
    linarith [lo y hy]
  have xm : x ∈ face s d := by
    refine ⟨hx.1,fun y hy => le_trans ?_ (am.2 y hy)⟩
    rw [ev,ev]
    linarith
  obtain ⟨b,c,hbc,e,_⟩ := oriented hs (sub_ne_zero.mpr he) ⟨x,xm,a,am,hx.2⟩
  have aux (y) (hy : y ∈ face s d) :
      k*(valAt n y-valAt n a) = valAt g y-valAt g a := by
    have h := le_antisymm (hy.2 a am.1) (am.2 y hy.1)
    rw [ev,ev] at h
    linarith
  rcases onlyEnds (fun _ h => h.1) e am (show corner s a from ⟨n,hn⟩) with rfl|rfl
  · exact ⟨c,Or.inl hbc,aux c e.2.1⟩
  · exact ⟨b,Or.inr hbc,aux b e.1⟩

private theorem hasAdj {s : Set M} (hs : s.Finite) (nf : ¬ flat s)
    {a : M} (h : corner s a) : ∃ b, adj s a b := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨k,_,e|⟨b,hb,_⟩⟩ := nextOrConst hs nf hn (turn n)
  · have nn : n ≠ 0 := by
      intro eq
      obtain ⟨x,hx,y,hy,ne⟩ := nontriv nf
      have uniq (b) (hb : b ∈ s) : b = a := by
        by_contra h
        have l := (pointMin.mp hn).2 b hb h
        simp [eq,valAt,dot] at l
      exact ne ((uniq x hx).trans (uniq y hy).symm)
    have l := pos nn
    have u := congrFun e 0
    have v := congrFun e 1
    simp [turn] at u v
    unfold len at l
    nlinarith [congrArg (fun r => r*n 1) u,congrArg (fun r => r*n 0) v]
  · exact ⟨b,hb⟩

private theorem descent {s : Set M} (hs : s.Finite) (nf : ¬ flat s)
    {a : M} (h : corner s a) (g : P) {x : M} (hx : x ∈ s) (lt : valAt g x < valAt g a) :
    ∃ b, adj s a b ∧ valAt g b < valAt g a := by
  obtain ⟨y,hy⟩ := hasAdj hs nf h
  obtain ⟨n,hn⟩ := h
  obtain ⟨k,lo,alt⟩ := nextOrConst hs nf hn g
  have p := (pointMin.mp hn).2 x hx (fun e => lt.ne (congrArg _ e))
  have neg : k < 0 := by
    by_contra! hk
    linarith [lo x hx,mul_nonneg hk (sub_nonneg.mpr p.le)]
  have dec (b) (hb : adj s a b) : k*(valAt n b-valAt n a) < 0 :=
    mul_neg_of_neg_of_pos neg (sub_pos.mpr ((pointMin.mp hn).2 b (adjMem hb).1 (adjMem hb).2))
  rcases alt with e|⟨b,hb,eq⟩
  · refine ⟨y,hy,?_⟩
    rw [e]
    have l := dec y hy
    simp [valAt,dot] at l ⊢
    linarith
  · exact ⟨b,hb,by linarith [dec b hb]⟩

private theorem other {s : Set M} (hs : s.Finite) (nf : ¬ flat s)
    {a b : M} (ha : corner s a) {d : P} (hd : d ≠ 0)
    (am : a ∈ face s d) (bm : b ∈ face s d) : ∃ c, adj s a c ∧ c ≠ b := by
  have ex : ∃ x ∈ s, valAt d a < valAt d x := by
    by_contra! h
    exact nf ⟨d,hd,Subset.antisymm (fun _ hx => hx.1)
      (fun x hx => ⟨hx,fun y hy => (h x hx).trans (am.2 y hy)⟩)⟩
  obtain ⟨x,hx,lt⟩ := ex
  have neg (y) : valAt (-d) y = -valAt d y := by simp [valAt,dot]; ring
  obtain ⟨c,hc,l⟩ := descent hs nf ha (-d) hx (by rw [neg,neg]; linarith)
  refine ⟨c,hc,fun e => ?_⟩
  rw [e,neg,neg] at l
  linarith [bm.2 a am.1]

private theorem normalNe {a b : M} (h : a ≠ b) : pt (rot (b-a)) ≠ 0 := by
  rw [norm_eq]
  intro e
  have u := congrFun e 0
  have v := congrFun e 1
  simp [turn] at u v
  exact h (inj (by funext i; fin_cases i <;> simp <;> linarith))

private theorem twoSides {s : Set M} (hs : s.Finite) (nf : ¬ flat s)
    {a : M} (ha : corner s a) : (∃! b, side s a b) ∧ (∃! b, side s b a) := by
  suffices both : (∃ b, side s a b) ∧ (∃ b, side s b a) by
    obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := both
    exact ⟨⟨b,hb,fun _ h => uniqueOut hs hb h⟩,⟨c,hc,fun _ h => uniqueIn hs hc h⟩⟩
  obtain ⟨b,h|h⟩ := hasAdj hs nf ha
  · obtain ⟨c,hc,ne⟩ := other hs nf ha (normalNe h.2.2.1) h.1 h.2.1
    exact ⟨⟨b,h⟩,c,hc.resolve_left (fun k => ne (uniqueOut hs h k))⟩
  · obtain ⟨c,hc,ne⟩ := other hs nf ha (normalNe h.2.2.1) h.2.1 h.1
    exact ⟨⟨c,hc.resolve_right (fun k => ne (uniqueIn hs h k))⟩,b,h⟩

private theorem cycle {s : Set M} (hs : s.Finite) (hn : s.Nonempty) (nf : ¬ flat s) :
    cyclic s := by
  refine ⟨?_,fun _ _ => sideCorners hs,fun _ => twoSides hs nf,?_⟩
  · let d : P := ![1,0]
    obtain ⟨x,hx⟩ := minimum hs hn (valAt d)
    by_cases e : (face s d).Nontrivial
    · obtain ⟨a,b,h,_⟩ := oriented hs (by intro k; simpa [d] using congrFun k 0) e
      exact ⟨a,(sideCorners hs h).1⟩
    exact ⟨x,d,eq_singleton_iff_unique_mem.mpr
      ⟨hx,fun y hy => by_contra fun ne => e ⟨y,hy,x,hx,ne⟩⟩⟩
  · rintro t ⟨a,ha,ca⟩ closed x ⟨g,hg⟩
    let U := {b ∈ t | corner s b}
    have fin := hs.subset (show U ⊆ s from fun _ h => cornerMem h.2)
    obtain ⟨b,hb,m⟩ := minimum fin ⟨a,ha,ca⟩ (valAt g)
    by_contra h
    have ne : b ≠ x := fun e => h (e ▸ hb.1)
    have l := pointMin.mp hg
    obtain ⟨c,hc,k⟩ := descent hs nf hb.2 g l.1 (l.2 b (cornerMem hb.2) ne)
    have ct : c ∈ t := hc.elim (fun q => (closed b c q).mp hb.1)
      (fun q => (closed c b q).mpr hb.1)
    exact k.not_ge (m c ⟨ct,adjCorner hs hc⟩)

theorem directions : Newton.directions := by
  intro s hs hn
  refine ⟨?_,?_,fun nf => ⟨cycle hs hn nf,fun _ hd h => oriented hs hd h⟩⟩
  · rintro ⟨d,hd,e⟩ h
    obtain ⟨a,b,k,_⟩ := lineEnds hs h hd e
    exact ⟨a,b,k⟩
  · intro a b h
    obtain ⟨r,u,hr,hu,hrot,eq⟩ := splitPrim (sub_ne_zero.mpr h.2.2.1.symm)
    refine ⟨r,u,hr,hu,hrot,eq,fun d => ?_⟩
    rw [endFace h,onLine h.2.2.1,line_eq (x := pt (rot u)) _ (normalNe h.2.2.1)]
    refine ⟨r,?_⟩
    rw [eq]
    funext i
    fin_cases i <;> simp [pt,rot]


/-- Bézout primitivity implies the lattice convention used for fan rays. -/
theorem latticePrimitive {a : M} (h : primitive a) : Toric.Primitive a := by
  obtain ⟨x,y,e⟩ := h
  refine ⟨fun k => by simp [k] at e,?_⟩
  intro n z he
  rw [he] at e
  simp at e
  have k : (n : ℤ) ∣ 1 := ⟨x*z 0 + y*z 1,by linarith⟩
  simpa using (Int.ofNat_dvd_left.mp k)

theorem tieUnion : tieLocus v f = ⋃ w ∈ {w | (cell v f w).Nontrivial}, dual v f w := by
  by_cases hf : f = 0
  · subst f
    simp [tieLocus,cell,active]
  have h := (subdivision v f hf).2.2
  ext w
  simp only [mem_iUnion,mem_ofPred_eq]
  constructor
  · intro hw
    exact ⟨w,((h w).2.2.2.2.1).mp hw,Subset.rfl⟩
  · rintro ⟨z,hz,hw⟩
    have l : (active v f z).Nontrivial := ((h z).2.2.2.2.1).mpr hz
    exact l.mono hw

/-- The closed dual cell is cut out by finitely many affine inequalities. -/
theorem dualInequalities (w : P) :
    dual v f w = ⋂ a ∈ active v f w, ⋂ b ∈ (f.coeff.support : Set M),
      {z | dot z (pt a - pt b) ≤ (liftPt v f b).2 - (liftPt v f a).2} := by
  ext z
  simp only [dual,mem_ofPred_eq,mem_iInter]
  rw [act v f z]
  have e (a b : M) : score v f z a ≤ score v f z b ↔
      dot z (pt a - pt b) ≤ (liftPt v f b).2 - (liftPt v f a).2 := by
    simp [score,valAt,dot]
    constructor <;> intro <;> linarith
  exact ⟨fun h a ha b hb => (e a b).mp ((h ha).2 b hb),
    fun h a ha => ⟨ha.1,fun b hb => (e a b).mpr (h a ha b hb)⟩⟩

/-- The whole dual lies on the normal line, and locally both signs occur. -/
theorem edgeLine (hf : f ≠ 0) (w : P) {a b : M} (h : ends (active v f w) a b) :
    ∃ (r : ℕ) (u : M), 0 < r ∧ primitive u ∧ primitive (rot u) ∧ b-a = r • u ∧
      (∀ z ∈ dual v f w, z-w ∈ spanLine (pt (rot u))) ∧
      ∀ d ∈ spanLine (pt (rot u)), ∀ᶠ t : ℝ in 𝓝[>] 0,
        active v f (w + t • d) = active v f w := by
  have fin := (Finset.finite_toSet f.coeff.support).subset
    (show active v f w ⊆ supp f from fun _ ha => ha.1)
  obtain ⟨r,u,p,k,l,e,q⟩ := (directions _ fin (an v f hf w)).2.1 a b h
  refine ⟨r,u,p,k,l,e,fun _ hz => (q _).mp (constFace v f hz),fun d hd => ?_⟩
  exact (pe v f hf w d).mono fun _ ht => ht.trans ((q d).mpr hd)

/-- Every oriented side gives the outgoing *primitive* tropical direction,
with all its marked exponents retained. -/
theorem outgoing (hf : f ≠ 0) (w : P) {a b : M} (h : side (active v f w) a b) :
    ∃ (r : ℕ) (u : M), 0 < r ∧ primitive u ∧ primitive (rot u) ∧ b-a = r • u ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ends (active v f (w + t • pt (rot u))) a b := by
  obtain ⟨r,u,p,k,l,e⟩ := splitPrim (sub_ne_zero.mpr h.2.2.1.symm)
  refine ⟨r,u,p,k,l,e,?_⟩
  have eq : pt (rot (b-a)) = (r : ℝ) • pt (rot u) := by
    rw [e]
    funext i
    fin_cases i <;> simp [pt,rot]
  unfold side at h
  rw [eq] at h
  have sc (x : M) : valAt ((r : ℝ) • pt (rot u)) x = (r : ℝ)*valAt (pt (rot u)) x := by
    simp [valAt,dot]; ring
  have he : face (active v f w) ((r : ℝ) • pt (rot u)) =
      face (active v f w) (pt (rot u)) := by
    ext x
    simp only [face,mins,mem_ofPred_eq,sc,mul_le_mul_iff_right₀ (show 0 < (r : ℝ) by positivity)]
  rw [he] at h
  filter_upwards [pe v f hf w (pt (rot u))] with t ht
  rw [ht]
  exact h

end GeoVolumeTwo.NewtonCells
