import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FaceLimits
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PolyhedralStacks
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StackGluing

namespace JointGeometry.GEO13.StackGluing

open Set Filter Topology
open Specs.JointGeometry.GEO13_PolyhedralStacks
open Specs.JointGeometry.GEO13_StackGluing
open JointGeometry.GEO13.PolyhedralStacks

noncomputable section

universe u
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

local instance : TopologicalSpace F := Preorder.topology F
local instance : OrderTopology F := ⟨rfl⟩

private def rescale (a b c d t : F) : F :=
  if a = b then c else c + ((t - a) / (b - a)) * (d - c)

private theorem rescale_mem {a b c d t : F} (ht : t ∈ Icc a b) (hcd : c ≤ d) :
    rescale a b c d t ∈ Icc c d := by
  by_cases hab : a = b
  · simp [rescale, hab, hcd]
  · rw [rescale, ite_eq_right hab]
    have hp : 0 < b - a := sub_pos.mpr ((ht.1.trans ht.2).lt_of_ne hab)
    have hnon : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) hp.le
    have hone : (t - a) / (b - a) ≤ 1 := (div_le_one hp).mpr (by linarith [ht.2])
    have hd := sub_nonneg.mpr hcd
    exact ⟨le_add_of_nonneg_right (mul_nonneg hnon hd),
      by linarith [mul_le_mul_of_nonneg_right hone hd]⟩

private theorem rescale_inverse {a b c d t : F} (ht : t ∈ Icc a b)
    (he : a = b ↔ c = d) :
    rescale c d a b (rescale a b c d t) = t := by
  by_cases hab : a = b
  · have ht' : a = t := le_antisymm ht.1 (hab ▸ ht.2)
    simp [rescale, hab, he.mp hab, ← ht']
  · have hc : c ≠ d := fun h => hab (he.mpr h)
    have hab' : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hcd' : d - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    simp only [rescale, ite_eq_right hab, ite_eq_right hc]
    field_simp
    ring

private theorem rescale_mem_open {a b c d t : F} (hab : a < b) (hcd : c < d) :
    rescale a b c d t ∈ Ioo c d ↔ t ∈ Ioo a b := by
  rw [rescale, ite_eq_right hab.ne]
  have hp : 0 < b - a := sub_pos.mpr hab
  have hq : 0 < d - c := sub_pos.mpr hcd
  constructor
  · intro h
    have hlo : 0 < ((t - a) / (b - a)) * (d - c) := by linarith [h.1]
    have hhi : ((t - a) / (b - a)) * (d - c) < 1 * (d - c) := by
      linarith [h.2]
    exact ⟨sub_pos.mp ((div_pos_iff_of_pos_right hp).mp
      (pos_of_mul_pos_left hlo hq.le)),
      by
        have hr := lt_of_mul_lt_mul_right hhi hq.le
        have hs := (div_lt_one hp).mp hr
        linarith⟩
  · intro h
    have hlo := mul_pos (div_pos (sub_pos.mpr h.1) hp) hq
    have ht : t - a < b - a := sub_lt_sub_right h.2 a
    have hhi := mul_lt_mul_of_pos_right ((div_lt_one hp).mpr ht) hq
    exact ⟨by linarith, by linarith⟩

section Bands

variable {X : Type*} [TopologicalSpace X] {D : Set X}
  {a b c d : X → F}

private def band (D : Set X) (a b : X → F) : Set (X × F) :=
  {p | p.1 ∈ D ∧ p.2 ∈ Icc (a p.1) (b p.1)}

private def bandRescale (a b c d : X → F) (p : X × F) : X × F :=
  (p.1, rescale (a p.1) (b p.1) (c p.1) (d p.1) p.2)

private theorem bandRescale_mapsTo (hcd : ∀ x ∈ D, c x ≤ d x) :
    MapsTo (bandRescale a b c d) (band D a b) (band D c d) :=
  fun _ hp => ⟨hp.1, rescale_mem hp.2 (hcd _ hp.1)⟩

private theorem bandRescale_continuousOn
    (ha : ContinuousOn a D) (hb : ContinuousOn b D)
    (hc : ContinuousOn c D) (hd : ContinuousOn d D)
    (hcd : ∀ x ∈ D, c x ≤ d x) (he : ∀ x ∈ D, a x = b x ↔ c x = d x) :
    ContinuousOn (bandRescale a b c d) (band D a b) := by
  have hbase : MapsTo Prod.fst (band D a b) D := fun _ hp => hp.1
  have hA := ha.comp continuous_fst.continuousOn hbase
  have hB := hb.comp continuous_fst.continuousOn hbase
  have hC := hc.comp continuous_fst.continuousOn hbase
  have hD := hd.comp continuous_fst.continuousOn hbase
  intro p hp
  apply continuous_fst.continuousWithinAt.prodMk
  change ContinuousWithinAt (fun q : X × F =>
    rescale (a q.1) (b q.1) (c q.1) (d q.1) q.2) (band D a b) p
  by_cases hab : a p.1 = b p.1
  · have hcol := (he _ hp.1).mp hab
    rw [ContinuousWithinAt]
    simp only [rescale, ite_eq_left hab] at ⊢
    have hD' : Tendsto (fun q : X × F => d q.1) (𝓝[band D a b] p) (𝓝 (c p.1)) := by
      rw [hcol]
      exact hD p hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hC p hp) hD' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact (rescale_mem hq.2 (hcd _ hq.1)).1
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact (rescale_mem hq.2 (hcd _ hq.1)).2
  · have hn : b p.1 - a p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hv : ContinuousWithinAt
        (fun q : X × F => c q.1 + ((q.2 - a q.1) / (b q.1 - a q.1)) * (d q.1 - c q.1))
        (band D a b) p :=
      (hC p hp).add (((continuous_snd.continuousWithinAt.sub (hA p hp)).div
        ((hB p hp).sub (hA p hp)) hn).mul ((hD p hp).sub (hC p hp)))
    have hne : ∀ᶠ q in 𝓝[band D a b] p, b q.1 - a q.1 ≠ 0 :=
      ((hB p hp).sub (hA p hp)).eventually_ne hn
    apply hv.congr_of_eventuallyEq
    · filter_upwards [hne] with q hq
      have hq' : a q.1 ≠ b q.1 := fun h => hq (sub_eq_zero.mpr h.symm)
      simp [rescale, hq']
    · simp [rescale, hab]

/-- Fiberwise affine interpolation between two bands with the same collapsed
fibers. Continuity on a collapsed fiber follows from the two bounding sections. -/
private def bandHomeomorph
    (ha : ContinuousOn a D) (hb : ContinuousOn b D)
    (hc : ContinuousOn c D) (hd : ContinuousOn d D)
    (hab : ∀ x ∈ D, a x ≤ b x) (hcd : ∀ x ∈ D, c x ≤ d x)
    (he : ∀ x ∈ D, a x = b x ↔ c x = d x) :
    band D a b ≃ₜ band D c d where
  toFun := (bandRescale_mapsTo hcd).restrict _ _ _
  invFun := (bandRescale_mapsTo hab).restrict _ _ _
  left_inv p := Subtype.ext (Prod.ext rfl (rescale_inverse p.property.2
    (he _ p.property.1)))
  right_inv p := Subtype.ext (Prod.ext rfl (rescale_inverse p.property.2
    (he _ p.property.1).symm))
  continuous_toFun := (bandRescale_continuousOn ha hb hc hd hcd he).mapsToRestrict _
  continuous_invFun := (bandRescale_continuousOn hc hd ha hb hab
    (fun x hx => (he x hx).symm)).mapsToRestrict _

end Bands

section Cells

variable {n : ℕ} {K : FiniteSimplicialComplex F n} {R : FaceRanks K}
  {g : ∀ s : Face K, Fin (R.count s) → (Fin n → F) → F}

private def splitHeight : (Fin (n + 1) → F) ≃ₜ ((Fin n → F) × F) where
  toFun p := (Fin.init p, p (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv p := Fin.snoc_init_self p
  right_inv p := by
    change (Fin.init (Fin.snoc (α := fun _ => F) p.1 p.2),
      Fin.snoc (α := fun _ => F) p.1 p.2 (Fin.last n)) = p
    simp
  continuous_toFun :=
    (continuous_pi fun j => continuous_apply j.castSucc).prodMk (continuous_apply _)
  continuous_invFun := continuous_pi fun j => by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa only [Fin.snoc_last] using continuous_snd (X := (Fin n → F)) (Y := F)
    · simpa only [Fin.snoc_castSucc, Function.comp_def] using
        (continuous_apply k).comp (continuous_fst (X := (Fin n → F)) (Y := F))

private theorem closedHeight_le
    (hstrict : ∀ s x, x ∈ openBase s → StrictMono (fun i => g s i x))
    (hagrees : ∀ {t s : Face K} (h : FaceLE t s) i,
      EqOn (g s i) (g t (R.restrict h i)) (closedBase t))
    (s : Face K) {x : Fin n → F} (hx : x ∈ closedBase s) :
    Monotone (fun i => g s i x) := by
  obtain ⟨t, hts, ht⟩ := exists_openBase_subface hx
  have hxt := openBase_subset_closedBase t ht
  intro i j hij
  change g s i x ≤ g s j x
  rw [hagrees hts i hxt, hagrees hts j hxt]
  exact (hstrict t x ht).monotone (R.monotone hts hij)

private theorem closedHeight_collapses (M : SectionModel R)
    (hstrict : ∀ s x, x ∈ openBase s → StrictMono (fun i => g s i x))
    (hagrees : ∀ {t s : Face K} (h : FaceLE t s) i,
      EqOn (g s i) (g t (R.restrict h i)) (closedBase t))
    (c : Cell R) {x : Fin n → F} (hx : x ∈ closedBase c.face) :
    M.height c.face c.lower x = M.height c.face c.upper x ↔
      g c.face c.lower x = g c.face c.upper x := by
  obtain ⟨t, hts, ht⟩ := exists_openBase_subface hx
  have hxt := openBase_subset_closedBase t ht
  rw [fiber_collapses_iff M c hts ht, hagrees hts c.lower hxt, hagrees hts c.upper hxt]
  exact (hstrict t x ht).injective.eq_iff.symm

private def firstCellHomeomorph (M : SectionModel R)
    (hcont : ∀ s i, ContinuousOn (g s i) (closedBase s))
    (hstrict : ∀ s x, x ∈ openBase s → StrictMono (fun i => g s i x))
    (hagrees : ∀ {t s : Face K} (h : FaceLE t s) i,
      EqOn (g s i) (g t (R.restrict h i)) (closedBase t))
    (c : Cell R) : closedCell M c ≃ₜ targetClosedCell g c := by
  let B := closedBase c.face
  let a := M.height c.face c.lower
  let b := M.height c.face c.upper
  let lo := g c.face c.lower
  let hi := g c.face c.upper
  have hle : c.lower ≤ c.upper := by change c.lower.val ≤ c.upper.val; rcases c.adjacent with h|h <;> omega
  let hm : closedCell M c ≃ₜ band B a b := splitHeight.subtype (by
    intro p
    change (Fin.init p ∈ B ∧ a (Fin.init p) ≤ p (Fin.last n) ∧
      p (Fin.last n) ≤ b (Fin.init p)) ↔ _
    rfl)
  let hg : targetClosedCell g c ≃ₜ band B lo hi := splitHeight.subtype (fun _ => Iff.rfl)
  exact hm.trans ((bandHomeomorph (M.continuous _ _) (M.continuous _ _)
    (hcont _ _) (hcont _ _) (fun x hx => M.weak_order _ x hx hle)
    (fun x hx => closedHeight_le hstrict @hagrees _ hx hle)
    (fun _ hx => closedHeight_collapses M hstrict @hagrees c hx)).trans hg.symm)

private theorem firstCellHomeomorph_base (M : SectionModel R)
    (hcont : ∀ s i, ContinuousOn (g s i) (closedBase s))
    (hstrict : ∀ s x, x ∈ openBase s → StrictMono (fun i => g s i x))
    (hagrees : ∀ {t s : Face K} (h : FaceLE t s) i,
      EqOn (g s i) (g t (R.restrict h i)) (closedBase t))
    (c : Cell R) (p : closedCell M c) :
    Fin.init (firstCellHomeomorph M hcont hstrict @hagrees c p).val = Fin.init p.val := by
  change Fin.init (Fin.snoc (Fin.init p.val) _) = Fin.init p.val
  simp

private theorem firstCellHomeomorph_open (M : SectionModel R)
    (hcont : ∀ s i, ContinuousOn (g s i) (closedBase s))
    (hstrict : ∀ s x, x ∈ openBase s → StrictMono (fun i => g s i x))
    (hagrees : ∀ {t s : Face K} (h : FaceLE t s) i,
      EqOn (g s i) (g t (R.restrict h i)) (closedBase t))
    (c : Cell R) (p : closedCell M c) :
    (firstCellHomeomorph M hcont hstrict @hagrees c p).val ∈ targetOpenCell g c ↔
      p.val ∈ openCell M c := by
  classical
  let x := Fin.init p.val
  let z := p.val (Fin.last n)
  let a := M.height c.face c.lower x
  let b := M.height c.face c.upper x
  let lo := g c.face c.lower x
  let hi := g c.face c.upper x
  let q := rescale a b lo hi z
  change
    (Fin.init (Fin.snoc (α := fun _ => F) x q) ∈ openBase c.face ∧
      if c.lower = c.upper then Fin.snoc (α := fun _ => F) x q (Fin.last n) = g c.face c.lower (Fin.init (Fin.snoc (α := fun _ => F) x q))
      else g c.face c.lower (Fin.init (Fin.snoc (α := fun _ => F) x q)) < Fin.snoc (α := fun _ => F) x q (Fin.last n) ∧
        Fin.snoc (α := fun _ => F) x q (Fin.last n) < g c.face c.upper (Fin.init (Fin.snoc (α := fun _ => F) x q))) ↔ _
  simp only [Fin.init_snoc, Fin.snoc_last]
  change (x ∈ openBase c.face ∧ (if c.lower = c.upper then q = lo else lo < q ∧ q < hi)) ↔
    (x ∈ openBase c.face ∧ (if c.lower = c.upper then z = a else a < z ∧ z < b))
  refine and_congr_right fun hx => ?_
  by_cases he : c.lower = c.upper
  · have hab : a = b := congrArg (fun i => M.height c.face i x) he
    have hz : z = a := le_antisymm (p.property.2.2.trans_eq hab.symm) p.property.2.1
    simp [he, q, rescale, hab, hz]
  · have hlt : c.lower < c.upper := by
      rcases c.adjacent with e | e
      · exact (he (Fin.ext e.symm)).elim
      · change c.lower.val < c.upper.val
        omega
    simpa only [ite_eq_right he, mem_Ioo] using
      (rescale_mem_open (M.strict_order _ x hx hlt) (hstrict _ x hx hlt) (t := z))

end Cells


section Incidence

variable {n : ℕ} {K : FiniteSimplicialComplex F n} {R : FaceRanks K}
  {g : ∀ s : Face K, Fin (R.count s) → (Fin n → F) → F}

private theorem lower_cut {m : ℕ} {h : Fin m → F} (hm : StrictMono h)
    {l u : Fin m} {z : F} (hadj : u.val = l.val ∨ u.val = l.val + 1)
    (hz : if l = u then z = h l else h l < z ∧ z < h u)
    (i : Fin m) : h i ≤ z ↔ i ≤ l := by
  by_cases he : l = u
  · rw [ite_eq_left he] at hz
    rw [hz, hm.le_iff_le]
  · rw [ite_eq_right he] at hz
    constructor
    · intro hi
      by_contra hnot
      have hli : l.val < i.val := lt_of_not_ge hnot
      have hui : u ≤ i := by
        change u.val ≤ i.val
        rcases hadj <;> omega
      exact (not_lt_of_ge ((hm.monotone hui).trans hi)) hz.2
    · exact fun hi => (hm.monotone hi).trans hz.1.le

private theorem upper_cut {m : ℕ} {h : Fin m → F} (hm : StrictMono h)
    {l u : Fin m} {z : F} (hadj : u.val = l.val ∨ u.val = l.val + 1)
    (hz : if l = u then z = h l else h l < z ∧ z < h u)
    (i : Fin m) : z ≤ h i ↔ u ≤ i := by
  by_cases he : l = u
  · rw [ite_eq_left he] at hz
    rw [hz, hm.le_iff_le, he]
  · rw [ite_eq_right he] at hz
    constructor
    · intro hi
      by_contra hnot
      have hiu : i.val < u.val := lt_of_not_ge hnot
      have hil : i ≤ l := by
        change i.val ≤ l.val
        rcases hadj <;> omega
      exact (not_lt_of_ge (hi.trans (hm.monotone hil))) hz.1
    · exact fun hi => hz.2.le.trans (hm.monotone hi)

/-- Closed-cell incidence depends on the ranks of the sections at the unique
open base face, so any points in corresponding open cells over the same base
have the same membership in each closed cell. -/
private theorem corresponding_closedCell_mem (M : SectionModel R)
    (hstrict : ∀ s x, x ∈ openBase s → StrictMono (fun i => g s i x))
    (hagrees : ∀ {t s : Face K} (h : FaceLE t s) i,
      EqOn (g s i) (g t (R.restrict h i)) (closedBase t))
    {c d : Cell R} {p q : Fin (n + 1) → F}
    (hp : p ∈ openCell M d) (hq : q ∈ targetOpenCell g d)
    (he : Fin.init q = Fin.init p) :
    p ∈ closedCell M c ↔ q ∈ targetClosedCell g c := by
  classical
  let x := Fin.init p
  have hx : x ∈ openBase d.face := hp.1
  have hx' := openBase_subset_closedBase d.face hx
  have hq' : if d.lower = d.upper then q (Fin.last n) = g d.face d.lower x
      else g d.face d.lower x < q (Fin.last n) ∧ q (Fin.last n) < g d.face d.upper x := by
    have hh := hq.2
    rw [he] at hh
    exact hh
  change (x ∈ closedBase c.face ∧ M.height c.face c.lower x ≤ p (Fin.last n) ∧
      p (Fin.last n) ≤ M.height c.face c.upper x) ↔
    (Fin.init q ∈ closedBase c.face ∧ g c.face c.lower (Fin.init q) ≤ q (Fin.last n) ∧
      q (Fin.last n) ≤ g c.face c.upper (Fin.init q))
  rw [he]
  refine and_congr_right fun hxc => ?_
  have hdc := closedBase_openBase_faceLE hx hxc
  rw [M.agrees hdc c.lower x hx', M.agrees hdc c.upper x hx',
    hagrees hdc c.lower hx', hagrees hdc c.upper hx']
  rw [lower_cut (M.strict_order d.face x hx) d.adjacent hp.2,
    upper_cut (M.strict_order d.face x hx) d.adjacent hp.2,
    lower_cut (hstrict d.face x hx) d.adjacent hq',
    upper_cut (hstrict d.face x hx) d.adjacent hq']

open private rank_interval_cover cell_lower_le_upper
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PolyhedralStacks

private theorem exists_model_point (M : SectionModel R) (d : Cell R)
    {x : Fin n → F} (hx : x ∈ openBase d.face) :
    ∃ p ∈ openCell M d, Fin.init p = x := by
  classical
  let a := M.height d.face d.lower x
  let b := M.height d.face d.upper x
  let z := (a + b) / 2
  refine ⟨Fin.snoc x z, ⟨?_, ?_⟩, by simp⟩
  · simpa using hx
  · simp only [Fin.snoc_last, Fin.init_snoc]
    change if d.lower = d.upper then z = a else a < z ∧ z < b
    by_cases he : d.lower = d.upper
    · rw [ite_eq_left he]
      have hab : a = b := congrArg (fun i => M.height d.face i x) he
      dsimp [z]
      linarith
    · rw [ite_eq_right he]
      have hab : a < b := M.strict_order d.face x hx
        ((cell_lower_le_upper d).lt_of_ne he)
      constructor <;> dsimp [z] <;> linarith

private theorem targetOpenCell_mem_closedCell_iff (M : SectionModel R)
    (hstrict : ∀ s x, x ∈ openBase s → StrictMono (fun i => g s i x))
    (hagrees : ∀ {t s : Face K} (h : FaceLE t s) i,
      EqOn (g s i) (g t (R.restrict h i)) (closedBase t))
    {c d : Cell R} {q : Fin (n + 1) → F}
    (hq : q ∈ targetOpenCell g d) :
    q ∈ targetClosedCell g c ↔ d = c ∨
      cellLevel d < cellLevel c ∧ closedCell M d ⊆ cellBoundary M c := by
  obtain ⟨p, hp, he⟩ := exists_model_point M d hq.1
  exact (corresponding_closedCell_mem M hstrict @hagrees hp hq he.symm).symm.trans
    (openCell_mem_closedCell_iff M hp)

private theorem targetClosedCell_cover
    (hstrict : ∀ s x, x ∈ openBase s → StrictMono (fun i => g s i x))
    (hagrees : ∀ {t s : Face K} (h : FaceLE t s) i,
      EqOn (g s i) (g t (R.restrict h i)) (closedBase t))
    {c : Cell R} {q : Fin (n + 1) → F} (hq : q ∈ targetClosedCell g c) :
    ∃ d, q ∈ targetOpenCell g d := by
  let x := Fin.init q
  obtain ⟨t, htc, hxt⟩ := exists_openBase_subface hq.1
  have hxc := openBase_subset_closedBase t hxt
  have hlow := hq.2.1
  have hhigh := hq.2.2
  rw [hagrees htc c.lower hxc] at hlow
  rw [hagrees htc c.upper hxc] at hhigh
  obtain ⟨l, u, _, _, hadj, hy⟩ := rank_interval_cover
    (f := fun i => g t i x) (R.restrict htc c.lower) (R.restrict htc c.upper)
      (q (Fin.last n)) (R.monotone htc (cell_lower_le_upper c)) hlow hhigh
  exact ⟨⟨t, l, u, hadj⟩, hxt, hy⟩

private theorem targetOpenCell_unique (M : SectionModel R)
    (hstrict : ∀ s x, x ∈ openBase s → StrictMono (fun i => g s i x))
    (hagrees : ∀ {t s : Face K} (h : FaceLE t s) i,
      EqOn (g s i) (g t (R.restrict h i)) (closedBase t))
    {c d : Cell R} {q : Fin (n + 1) → F}
    (hc : q ∈ targetOpenCell g c) (hd : q ∈ targetOpenCell g d) : c = d := by
  have hsub : ∀ {e : Cell R}, q ∈ targetOpenCell g e → q ∈ targetClosedCell g e :=
    fun h => (targetOpenCell_mem_closedCell_iff M hstrict @hagrees h).mpr (Or.inl rfl)
  rcases (targetOpenCell_mem_closedCell_iff M hstrict @hagrees hc).mp (hsub hd) with
    he | ⟨hlt, _⟩
  · exact he
  rcases (targetOpenCell_mem_closedCell_iff M hstrict @hagrees hd).mp (hsub hc) with
    he | ⟨hlt', _⟩
  · exact he.symm
  exact (lt_asymm hlt hlt').elim

end Incidence


section Radial

variable {n : ℕ} {K : FiniteSimplicialComplex F n} {R : FaceRanks K}
  (M : SectionModel R) (c : Cell R)
variable [IsRealClosed F]

open private segmentPoint_one segmentPoint_zero init_segmentPoint
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PolyhedralStacks

private def rayPoint :
    Option (cellBoundary M c × Ioc (0 : F) 1) → closedCell M c
  | none => ⟨cellCenter M c,
      openCell_subset_closedCell M c (cell_rays M c).1⟩
  | some (y, t) => ⟨segmentPoint (cellCenter M c) y.val t.val,
      ((cell_rays M c).2.1 y.val y.property t.val t.property.1.le).1.mpr
        ⟨t.property.1.le, t.property.2⟩⟩

private theorem rayPoint_ne_center (y : cellBoundary M c) (t : Ioc (0 : F) 1) :
    (rayPoint M c (some (y, t))).val ≠ cellCenter M c := by
  change segmentPoint (cellCenter M c) y.val t.val ≠ cellCenter M c
  intro h
  have hne : y.val ≠ cellCenter M c := fun e => y.property.2 (e.symm ▸ (cell_rays M c).1)
  apply hne
  funext j
  have hj := congrFun h j
  change (1 - t.val) * cellCenter M c j + t.val * y.val j = cellCenter M c j at hj
  have hmul : t.val * (y.val j - cellCenter M c j) = 0 := by linear_combination hj
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left t.property.1.ne')

private theorem rayPoint_bijective : Function.Bijective (rayPoint M c) := by
  constructor
  · intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact (rayPoint_ne_center M c b.1 b.2 (congrArg Subtype.val h).symm).elim
    | some a =>
      cases b with
      | none => exact (rayPoint_ne_center M c a.1 a.2 (congrArg Subtype.val h)).elim
      | some b =>
        obtain ⟨q, _, hu⟩ := (cell_rays M c).2.2 _ (rayPoint M c (some a)).property
          (rayPoint_ne_center M c a.1 a.2)
        have ha := hu (a.1.val, a.2.val) ⟨a.1.property, a.2.property, rfl⟩
        have hb := hu (b.1.val, b.2.val) ⟨b.1.property, b.2.property, congrArg Subtype.val h⟩
        exact congrArg some (Prod.ext (Subtype.ext (congrArg Prod.fst (ha.trans hb.symm)))
          (Subtype.ext (congrArg Prod.snd (ha.trans hb.symm))))
  · intro p
    by_cases hp : p.val = cellCenter M c
    · exact ⟨none, Subtype.ext hp.symm⟩
    · obtain ⟨q, ⟨hy, ht, he⟩, _⟩ := (cell_rays M c).2.2 _ p.property hp
      exact ⟨some (⟨q.1, hy⟩, ⟨q.2, ht⟩), Subtype.ext he.symm⟩

private def rayEquiv : Option (cellBoundary M c × Ioc (0 : F) 1) ≃ closedCell M c :=
  Equiv.ofBijective (rayPoint M c) (rayPoint_bijective M c)

private def extendBoundaryEquiv (f : cellBoundary M c ≃ cellBoundary M c) :
    closedCell M c ≃ closedCell M c :=
  (rayEquiv M c).symm.trans
    ((Equiv.optionCongr (Equiv.prodCongr f (Equiv.refl _))).trans (rayEquiv M c))

private theorem extendBoundaryEquiv_onRay (f : cellBoundary M c ≃ cellBoundary M c)
    (y : cellBoundary M c) (t : Ioc (0 : F) 1) :
    extendBoundaryEquiv M c f (rayPoint M c (some (y, t))) =
      rayPoint M c (some (f y, t)) := by
  change extendBoundaryEquiv M c f (rayEquiv M c (some (y, t))) = _
  simp [extendBoundaryEquiv, rayEquiv, Equiv.ofBijective_apply]

private theorem extendBoundaryEquiv_onCenter (f : cellBoundary M c ≃ cellBoundary M c) :
    extendBoundaryEquiv M c f (rayPoint M c none) = rayPoint M c none := by
  change extendBoundaryEquiv M c f (rayEquiv M c none) = _
  simp [extendBoundaryEquiv, rayEquiv, Equiv.ofBijective_apply]

private theorem extendBoundaryEquiv_base (f : cellBoundary M c ≃ cellBoundary M c)
    (hf : ∀ y, Fin.init (f y).val = Fin.init y.val) (p : closedCell M c) :
    Fin.init (extendBoundaryEquiv M c f p).val = Fin.init p.val := by
  obtain ⟨a, rfl⟩ := (rayPoint_bijective M c).surjective p
  rcases a with _ | ⟨y, t⟩
  · rw [extendBoundaryEquiv_onCenter]
  · rw [extendBoundaryEquiv_onRay]
    change Fin.init (segmentPoint (cellCenter M c) (f y).val t.val) =
      Fin.init (segmentPoint (cellCenter M c) y.val t.val)
    rw [init_segmentPoint, init_segmentPoint, hf]

private theorem extendBoundaryEquiv_onBoundary (f : cellBoundary M c ≃ cellBoundary M c)
    (y : cellBoundary M c) :
    (extendBoundaryEquiv M c f ⟨y.val, y.property.1⟩).val = (f y).val := by
  let one : Ioc (0 : F) 1 := ⟨1, zero_lt_one, le_rfl⟩
  have hy : rayPoint M c (some (y, one)) = ⟨y.val, y.property.1⟩ :=
    Subtype.ext (segmentPoint_one _ _)
  rw [← hy, extendBoundaryEquiv_onRay]
  exact segmentPoint_one _ _

private theorem extendBoundaryEquiv_open (f : cellBoundary M c ≃ cellBoundary M c)
    (p : closedCell M c) :
    (extendBoundaryEquiv M c f p).val ∈ openCell M c ↔ p.val ∈ openCell M c := by
  classical
  obtain ⟨i, rfl⟩ := (rayPoint_bijective M c).surjective p
  cases i with
  | none => rw [extendBoundaryEquiv_onCenter]
  | some i =>
    rw [extendBoundaryEquiv_onRay]
    have h (y : cellBoundary M c) :
        (rayPoint M c (some (y, i.2))).val ∈ openCell M c ↔ i.2.val ≠ 1 := by
      have hb := ((cell_rays M c).2.1 y.val y.property i.2.val i.2.property.1.le).2
      change ((rayPoint M c (some (y, i.2))).val ∈ cellBoundary M c ↔ i.2.val = 1) at hb
      exact ⟨fun hp he => (hb.mpr he).2 hp, fun hn => by
        by_contra hp
        exact hn (hb.mp ⟨(rayPoint M c (some (y, i.2))).property, hp⟩)⟩
    exact (h (f i.1)).trans (h i.1).symm

end Radial

section ClosedGraphs

universe v w
variable [IsRealClosed F] {E : Expansion.{u,v,w} F}

open private D dCongr dPull dAnd dNot dEx nhds_openBox
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private definable_fixed_box isOpen_fixed_box
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Projections

/-- A closed definable graph with bounded output defines a continuous map.
The complement of an output box can be tested by closed projection. -/
private theorem continuous_of_closed_bounded_graph
    (ho : IsOMinimal E) {m k : ℕ} {A : Set (Fin m → F)} {f : A → Fin k → F}
    (hd : DefinableMap E f)
    (hc : IsClosed {z : Fin m ⊕ Fin k → F | ∃ x : A,
      z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = f x})
    (hb : ∃ B : F, ∀ x : A, ∀ j, |f x j| ≤ B) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨z, hz, hsub⟩ := (nhds_openBox (f x)).mem_iff.mp hU
  let V := openBox (z ∘ Sum.inl) (z ∘ Sum.inr)
  let G : Set (Fin m ⊕ Fin k → F) := {z | ∃ p : A,
    z ∘ Sum.inl = p.val ∧ z ∘ Sum.inr = f p}
  let W := G ∩ {z | z ∘ Sum.inr ∉ V}
  have hWd : Definable E W := dAnd hd (dPull (dNot (definable_fixed_box _ _)) Sum.inr)
  have hWc : IsClosed W := by
    change IsClosed (G ∩ ((fun z : Fin m ⊕ Fin k → F => z ∘ Sum.inr) ⁻¹' V)ᶜ)
    have hV : IsOpen V := isOpen_fixed_box _ _
    exact hc.inter (hV.preimage (continuous_pi fun i =>
      continuous_apply (Sum.inr i))).isClosed_compl
  have hWb : ∃ B : F, ∀ z ∈ W, ∀ j : Fin k, |z (Sum.inr j)| ≤ B := by
    obtain ⟨B, hB⟩ := hb
    refine ⟨B, ?_⟩
    rintro z ⟨⟨p, _, hp⟩, _⟩ j
    change |(z ∘ Sum.inr) j| ≤ B
    rw [hp]
    exact hB p j
  let bad : Set (Fin m → F) := {p | ∃ q : Fin k → F, Sum.elim p q ∈ W}
  have hbc : IsClosed bad := closed_projection E ho hWd hWc hWb
  have hx : x.val ∉ bad := by
    rintro ⟨q, ⟨p, hp, hq⟩, hn⟩
    have he : x = p := Subtype.ext hp
    change q = f p at hq
    change q ∉ V at hn
    exact hn (hq.symm ▸ he ▸ hz)
  have hev : ∀ᶠ p : A in 𝓝 x, p.val ∉ bad :=
    (hbc.isOpen_compl.preimage continuous_subtype_val).mem_nhds hx
  filter_upwards [hev] with p hp
  apply hsub
  show f p ∈ V
  by_contra hn
  exact hp ⟨f p, ⟨⟨p, rfl, rfl⟩, hn⟩⟩

end ClosedGraphs

section RadialGraph

universe v w
variable [IsRealClosed F] {E : Expansion.{u,v,w} F}
variable {n : ℕ} {K : FiniteSimplicialComplex F n} {R : FaceRanks K}
variable (M : SectionModel R) (c : Cell R)

open FirstOrder
open private D dCongr dPull dAnd dEx dFiniteAll from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dPolynomialEq dInterval from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FaceLimits
open private segmentPoint_zero segmentPoint_one from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PolyhedralStacks

private def rayDomain (B : Set (Fin n → F)) : Set (Fin (n + 1) → F) :=
  {p | Fin.init p ∈ B ∧ p (Fin.last n) ∈ Icc (0 : F) 1}

private def rayGraphMap {m : ℕ} {B : Set (Fin m → F)} (a : Fin m → F)
    (f : B → Fin m → F) (p : rayDomain B) : Fin m ⊕ Fin m → F :=
  Sum.elim (segmentPoint a (Fin.init p.val) (p.val (Fin.last m)))
    (segmentPoint a (f ⟨Fin.init p.val, p.property.1⟩) (p.val (Fin.last m)))

private theorem rayGraphMap_continuous {m : ℕ} {B : Set (Fin m → F)} (a : Fin m → F)
    {f : B → Fin m → F} (hf : Continuous f) : Continuous (rayGraphMap a f) := by
  let initB : rayDomain B → B := fun p => ⟨Fin.init p.val, p.property.1⟩
  have hb : Continuous initB := (continuous_pi fun j =>
    (continuous_apply j.castSucc).comp continuous_subtype_val).subtype_mk _
  have ht : Continuous (fun p : rayDomain B => p.val (Fin.last m)) :=
    (continuous_apply _).comp continuous_subtype_val
  apply continuous_pi
  intro i
  cases i with
  | inl j =>
    have hj := (continuous_apply j.castSucc).comp
      (continuous_subtype_val : Continuous (Subtype.val : rayDomain B → Fin (m + 1) → F))
    change Continuous (fun p : rayDomain B =>
      (1 - p.val (Fin.last m)) * a j + p.val (Fin.last m) * p.val j.castSucc)
    exact ((continuous_const.sub ht).mul continuous_const).add (ht.mul hj)
  | inr j =>
    have hj := (continuous_apply j).comp (hf.comp hb)
    change Continuous (fun p : rayDomain B =>
      (1 - p.val (Fin.last m)) * a j + p.val (Fin.last m) * f (initB p) j)
    exact ((continuous_const.sub ht).mul continuous_const).add (ht.mul hj)

private theorem rayDomain_closed {m : ℕ} {B : Set (Fin m → F)} (hB : IsClosed B) :
    IsClosed (rayDomain B) :=
  (hB.preimage (continuous_pi fun j => continuous_apply j.castSucc)).inter
    (isClosed_Icc.preimage (continuous_apply (Fin.last m)))

private theorem rayDomain_bounded {m : ℕ} {B : Set (Fin m → F)}
    (hB : ∃ b : F, ∀ p ∈ B, ∀ j, |p j| ≤ b) :
    ∃ b : F, ∀ p ∈ rayDomain B, ∀ j, |p j| ≤ b := by
  obtain ⟨b, hb⟩ := hB
  refine ⟨max b 1, ?_⟩
  intro p hp j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · exact ((abs_of_nonneg hp.2.1).trans_le hp.2.2).trans (le_max_right _ _)
  · exact (hb _ hp.1 k).trans (le_max_left _ _)

private theorem dRayDomain {m : ℕ} {B : Set (Fin m → F)} (hB : Definable E B) :
    Definable E (rayDomain B) :=
  dAnd (dPull hB Fin.castSucc) (dInterval (Fin.last m) 0 1)

private theorem dRayEquation {ι : Type*} (i j t : ι) (a : F) :
    D E (fun z => z i = (1 - z t) * a + z t * z j) := by
  apply dCongr (dPolynomialEq (E := E)
    (MvPolynomial.X i - ((1 - MvPolynomial.X t) * MvPolynomial.C a +
      MvPolynomial.X t * MvPolynomial.X j)))
  intro z
  change z i = (1 - z t) * a + z t * z j ↔
    MvPolynomial.eval z (MvPolynomial.X i - ((1 - MvPolynomial.X t) * MvPolynomial.C a +
      MvPolynomial.X t * MvPolynomial.X j)) = 0
  simp only [map_sub, MvPolynomial.eval_add,
    MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, map_one,
    sub_eq_zero]

private theorem dRayGraphMap {m : ℕ} {B : Set (Fin m → F)} (a : Fin m → F)
    (f : B → Fin m → F) (hf : DefinableMap E f) :
    Definable E {z : Fin (m + 1) ⊕ (Fin m ⊕ Fin m) → F |
      ∃ p : rayDomain B, z ∘ Sum.inl = p.val ∧ z ∘ Sum.inr = rayGraphMap a f p} := by
  let ι := Fin (m + 1) ⊕ (Fin m ⊕ Fin m)
  let base : Fin m → ι ⊕ Fin m := fun j => Sum.inl (Sum.inl j.castSucc)
  let par : ι ⊕ Fin m := Sum.inl (Sum.inl (Fin.last m))
  let left : Fin m → ι ⊕ Fin m := fun j => Sum.inl (Sum.inr (Sum.inl j))
  let right : Fin m → ι ⊕ Fin m := fun j => Sum.inl (Sum.inr (Sum.inr j))
  have h := dAnd (dPull hf (Sum.elim base Sum.inr))
    (dAnd (dInterval par (0 : F) 1)
      (dFiniteAll fun j => dAnd (dRayEquation (left j) (base j) par (a j))
        (dRayEquation (right j) (Sum.inr j) par (a j))))
  apply dCongr (dEx h)
  intro z
  change (∃ p : rayDomain B, z ∘ Sum.inl = p.val ∧ z ∘ Sum.inr = rayGraphMap a f p) ↔
    ∃ b : Fin m → F, (∃ y : B, Fin.init (z ∘ Sum.inl) = y.val ∧ b = f y) ∧
      z (.inl (Fin.last m)) ∈ Icc (0 : F) 1 ∧
      ∀ j, z (.inr (.inl j)) = (1 - z (.inl (Fin.last m))) * a j +
          z (.inl (Fin.last m)) * z (.inl j.castSucc) ∧
        z (.inr (.inr j)) = (1 - z (.inl (Fin.last m))) * a j +
          z (.inl (Fin.last m)) * b j
  constructor
  · rintro ⟨p, hp, hz⟩
    let y : B := ⟨Fin.init p.val, p.property.1⟩
    refine ⟨f y, ⟨y, congrArg Fin.init hp, rfl⟩, ?_, ?_⟩
    · have hlast : z (.inl (Fin.last m)) = p.val (Fin.last m) := congrFun hp _
      rw [hlast]
      exact p.property.2
    · intro j
      have hl := congrFun hz (Sum.inl j)
      have hr := congrFun hz (Sum.inr j)
      change z (.inr (.inl j)) = (1 - p.val (Fin.last m)) * a j +
        p.val (Fin.last m) * p.val j.castSucc at hl
      change z (.inr (.inr j)) = (1 - p.val (Fin.last m)) * a j +
        p.val (Fin.last m) * f y j at hr
      rw [← congrFun hp (Fin.last m), ← congrFun hp j.castSucc] at hl
      rw [← congrFun hp (Fin.last m)] at hr
      exact ⟨by simpa only [Function.comp_apply, mul_comm] using hl,
        by simpa only [Function.comp_apply, mul_comm] using hr⟩
  · rintro ⟨b, ⟨y, hy, hb⟩, ht, hz⟩
    let p : rayDomain B := ⟨z ∘ Sum.inl, ⟨hy.symm ▸ y.property, ht⟩⟩
    refine ⟨p, rfl, ?_⟩
    funext i
    cases i with
    | inl j => exact (hz j).1
    | inr j =>
      have hey : (⟨Fin.init p.val, p.property.1⟩ : B) = y := Subtype.ext hy
      change z (.inr (.inr j)) = (1 - z (.inl (Fin.last m))) * a j +
        z (.inl (Fin.last m)) * f ⟨Fin.init p.val, p.property.1⟩ j
      rw [hey, ← hb]
      exact (hz j).2

private theorem rayGraph_range {m : ℕ} {B : Set (Fin m → F)} (a : Fin m → F)
    (f : B → Fin m → F) (hf : DefinableMap E f) :
    Definable E (range (rayGraphMap a f)) := by
  apply dCongr (dEx (dPull (dRayGraphMap a f hf) Sum.swap))
  intro z
  change (∃ p, rayGraphMap a f p = z) ↔
    ∃ w : Fin (m + 1) → F, ∃ p : rayDomain B, w = p.val ∧ z = rayGraphMap a f p
  exact ⟨fun ⟨p, hp⟩ => ⟨p.val, p, rfl, hp.symm⟩, fun ⟨_, p, _, hp⟩ => ⟨p, hp.symm⟩⟩

private theorem rayGraph_range_closed (ho : IsOMinimal E) {m : ℕ}
    {B : Set (Fin m → F)} (a : Fin m → F) (f : B → Fin m → F)
    (hB : Definable E B) (hBc : IsClosed B)
    (hBb : ∃ b : F, ∀ p ∈ B, ∀ j, |p j| ≤ b)
    (hf : DefinableMap E f) (hfc : Continuous f) :
    IsClosed (range (rayGraphMap a f)) := by
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let P : rayDomain B → Fin (m + m) → F := fun p => rayGraphMap a f p ∘ e.symm
  have hPd : DefinableMap E P := by
    apply dCongr (dPull (dRayGraphMap a f hf) (Sum.map id e))
    intro z
    change (∃ p : rayDomain B, z ∘ Sum.inl = p.val ∧ z ∘ Sum.inr = P p) ↔
      ∃ p : rayDomain B, z ∘ Sum.inl = p.val ∧ z ∘ Sum.inr ∘ e = rayGraphMap a f p
    refine exists_congr fun p => and_congr_right fun _ => ?_
    exact ⟨fun h => funext fun j => by
      have hj := congrFun h (e j)
      simpa [P, Function.comp_def] using hj,
      fun h => funext fun j => by
        have hj := congrFun h (e.symm j)
        simpa [P, Function.comp_def] using hj⟩
  have hPc : Continuous P := continuous_pi fun j =>
    (continuous_apply (e.symm j)).comp (rayGraphMap_continuous a hfc)
  have hrc := (closed_bounded_image E ho (dRayDomain hB) (rayDomain_closed hBc)
    (rayDomain_bounded hBb) hPd hPc).1
  have hpre : Continuous (fun z : Fin m ⊕ Fin m → F => z ∘ e.symm) :=
    continuous_pi fun j => continuous_apply (e.symm j)
  have he : (fun z : Fin m ⊕ Fin m → F => z ∘ e.symm) ⁻¹' range P =
      range (rayGraphMap a f) := by
    ext z
    change (∃ p, P p = z ∘ e.symm) ↔ ∃ p, rayGraphMap a f p = z
    exact exists_congr fun p => ⟨fun h => funext fun j => by
      have hj := congrFun h (e j)
      simpa [P, Function.comp_def] using hj, fun h => by simp [P, h]⟩
  rw [← he]
  exact hrc.preimage hpre

private theorem radial_graph (f : cellBoundary M c ≃ cellBoundary M c) :
    {z : Fin (n + 1) ⊕ Fin (n + 1) → F |
      ∃ p : closedCell M c, z ∘ Sum.inl = p.val ∧
        z ∘ Sum.inr = (extendBoundaryEquiv M c f p).val} =
    {Sum.elim (cellCenter M c) (cellCenter M c)} ∪
      range (rayGraphMap (cellCenter M c) (fun y => (f y).val)) := by
  ext z
  constructor
  · rintro ⟨p, hp, hq⟩
    obtain ⟨i, rfl⟩ := (rayPoint_bijective M c).surjective p
    cases i with
    | none =>
      left
      rw [extendBoundaryEquiv_onCenter] at hq
      exact funext fun j => by
        cases j with
        | inl j => exact congrFun hp j
        | inr j => exact congrFun hq j
    | some i =>
      right
      rw [extendBoundaryEquiv_onRay] at hq
      refine ⟨⟨Fin.snoc i.1.val i.2.val, ?_⟩, ?_⟩
      · exact ⟨by simpa only [Fin.init_snoc] using i.1.property,
          by simpa only [Fin.snoc_last] using
            (show i.2.val ∈ Icc (0 : F) 1 from ⟨i.2.property.1.le, i.2.property.2⟩)⟩
      · funext j
        cases j with
        | inl j => simpa [rayGraphMap, rayPoint] using (congrFun hp j).symm
        | inr j =>
          have hi : (⟨Fin.init (Fin.snoc (α := fun _ => F) i.1.val i.2.val),
            by simpa only [Fin.init_snoc] using i.1.property⟩ : cellBoundary M c) = i.1 :=
            Subtype.ext (by simp)
          simpa [rayGraphMap, rayPoint, hi] using (congrFun hq j).symm
  · rintro (hz | ⟨p, rfl⟩)
    · rw [mem_singleton_iff] at hz
      refine ⟨rayPoint M c none, ?_, ?_⟩
      · rw [hz]
        rfl
      · rw [extendBoundaryEquiv_onCenter, hz]
        rfl
    · let y : cellBoundary M c := ⟨Fin.init p.val, p.property.1⟩
      let t := p.val (Fin.last (n + 1))
      rcases p.property.2.1.eq_or_lt with he | ht
      · refine ⟨rayPoint M c none, ?_, ?_⟩
        · change segmentPoint (cellCenter M c) y.val t = _
          rw [show t = 0 from he.symm, segmentPoint_zero]
          rfl
        · rw [extendBoundaryEquiv_onCenter]
          change segmentPoint (cellCenter M c) (f y).val t = _
          rw [show t = 0 from he.symm, segmentPoint_zero]
          rfl
      · let j : Ioc (0 : F) 1 := ⟨t, ht, p.property.2.2⟩
        refine ⟨rayPoint M c (some (y, j)), rfl, ?_⟩
        rw [extendBoundaryEquiv_onRay]
        rfl

open private dSingleton from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability

private theorem definable_point {ι : Type*} [Finite ι] (x : ι → F) :
    Definable E ({x} : Set (ι → F)) := by
  apply dCongr (dFiniteAll fun j => dPull (dSingleton E (x j)) (fun _ => j))
  intro z
  change z ∈ ({x} : Set (ι → F)) ↔ ∀ i, z i = x i
  rw [mem_singleton_iff]
  exact ⟨fun h i => congrFun h i, funext⟩

private theorem dRadial (f : cellBoundary M c ≃ cellBoundary M c)
    (hf : DefinableMap E (fun y => (f y).val)) :
    DefinableMap E (fun p => (extendBoundaryEquiv M c f p).val) := by
  change Definable E {z : Fin (n + 1) ⊕ Fin (n + 1) → F |
    ∃ p : closedCell M c, z ∘ Sum.inl = p.val ∧
      z ∘ Sum.inr = (extendBoundaryEquiv M c f p).val}
  rw [radial_graph]
  letI := E.interpretation
  exact (definable_point _).union (rayGraph_range _ _ hf)

private theorem radial_inv (f : cellBoundary M c ≃ cellBoundary M c) :
    (extendBoundaryEquiv M c f).symm = extendBoundaryEquiv M c f.symm := by
  rfl

private theorem dInverseEquiv {m : ℕ} {A B : Set (Fin m → F)} (f : A ≃ B)
    (hf : DefinableMap E (fun x => (f x).val)) :
    DefinableMap E (fun y => (f.symm y).val) := by
  apply dCongr (dPull hf Sum.swap)
  intro z
  change (∃ y : B, z ∘ Sum.inl = y.val ∧ z ∘ Sum.inr = (f.symm y).val) ↔
      ∃ x : A, z ∘ Sum.inr = x.val ∧ z ∘ Sum.inl = (f x).val
  exact ⟨fun ⟨y, hy, hx⟩ => ⟨f.symm y, hx, by simpa using hy⟩,
    fun ⟨x, hx, hy⟩ => ⟨f x, hy, by simpa using hx⟩⟩

private theorem radial_continuous (ho : IsOMinimal E)
    (hB : Definable E (cellBoundary M c)) (hBc : IsClosed (cellBoundary M c))
    (hCb : ∃ b : F, ∀ x ∈ closedCell M c, ∀ j, |x j| ≤ b)
    (f : cellBoundary M c ≃ cellBoundary M c)
    (hf : DefinableMap E (fun y => (f y).val)) (hfc : Continuous f) :
    Continuous (extendBoundaryEquiv M c f) := by
  apply continuous_induced_rng.2
  apply continuous_of_closed_bounded_graph ho (dRadial M c f hf)
  · rw [radial_graph]
    exact isClosed_singleton.union (rayGraph_range_closed ho _ _ hB hBc
      (hCb.imp fun _ h x hx => h x hx.1) hf (continuous_subtype_val.comp hfc))
  · exact hCb.imp fun _ h x => h _ (extendBoundaryEquiv M c f x).property

private def radialHomeomorph (ho : IsOMinimal E)
    (hB : Definable E (cellBoundary M c)) (hBc : IsClosed (cellBoundary M c))
    (hCb : ∃ b : F, ∀ x ∈ closedCell M c, ∀ j, |x j| ≤ b)
    (f : cellBoundary M c ≃ₜ cellBoundary M c)
    (hf : DefinableMap E (fun y => (f y).val)) :
    closedCell M c ≃ₜ closedCell M c where
  toEquiv := extendBoundaryEquiv M c f.toEquiv
  continuous_toFun := radial_continuous M c ho hB hBc hCb _ hf f.continuous
  continuous_invFun := by
    change Continuous (extendBoundaryEquiv M c f.toEquiv).symm
    rw [radial_inv]
    exact radial_continuous M c ho hB hBc hCb _ (dInverseEquiv _ hf) f.symm.continuous

end RadialGraph



section ModelDefinability

open scoped BigOperators
open FirstOrder

universe v w
variable [IsRealClosed F] {E : Expansion.{u,v,w} F}

open private D dCongr dPull dAnd dNot dEx dFiniteAll dScalarSection dLt
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dPolynomialEq dClosure from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FaceLimits
open private finite_cells from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PolyhedralStacks

set_option maxHeartbeats 1000000 in
private theorem dOpenSimplex {m : ℕ} (s : Finset (Fin m → F)) :
    Definable E (openSimplex s) := by
  classical
  let v (j : ↥s) : Fin m → F := j.val
  let p (i : Fin m) : MvPolynomial (Fin m ⊕ ↥s) F :=
    .X (.inl i) - ∑ j : ↥s, .X (.inr j) * .C (v j i)
  have hdpos (j : ↥s) : D E (fun z : Fin m ⊕ ↥s → F => 0 < z (.inr j)) :=
    dScalarSection (dLt (.inr 0 : (Fin m ⊕ ↥s) ⊕ Fin 1) (.inl (.inr j))) 0
  have hsum : D E (fun z : Fin m ⊕ ↥s → F => ∑ j : ↥s, z (.inr j) = 1) := by
    apply dCongr (dPolynomialEq
      ((∑ j : ↥s, MvPolynomial.X (.inr j : Fin m ⊕ ↥s)) - (1 : MvPolynomial _ F)))
    intro z
    change (∑ j : ↥s, z (.inr j)) = 1 ↔ MvPolynomial.eval z
      ((∑ j : ↥s, MvPolynomial.X (.inr j : Fin m ⊕ ↥s)) - 1) = 0
    simp only [map_sub, map_sum, MvPolynomial.eval_X, map_one, sub_eq_zero]
  have hcoord (i : Fin m) : D E (fun z : Fin m ⊕ ↥s → F => z (.inl i) = ∑ j : ↥s, z (.inr j) * v j i) := by
    apply dCongr (dPolynomialEq (p i))
    intro z
    change z (.inl i) = _ ↔ MvPolynomial.eval z (p i) = 0
    simp only [p, map_sub, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      sub_eq_zero]
  apply dCongr (dEx (dAnd (dFiniteAll hdpos) (dAnd hsum (dFiniteAll hcoord))))
  intro x
  change (∃ w : (Fin m → F) → F,
    (∀ y ∈ s, 0 < w y) ∧ (∑ j ∈ s, w j) = 1 ∧ (∑ j ∈ s, w j • j) = x) ↔
      ∃ w : ↥s → F, (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
        ∀ i, x i = ∑ j : ↥s, w j * v j i
  constructor
  · rintro ⟨w, hw, hs, hpoint⟩
    refine ⟨fun j => w j.val, fun j => hw _ j.property, ?_, ?_⟩
    · exact (Finset.sum_coe_sort s w).trans hs
    · intro i
      change x i = ∑ j : ↥s, w j.val * j.val i
      rw [Finset.sum_coe_sort s (fun j => w j * j i)]
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun hpoint i).symm
  · rintro ⟨w, hw, hs, hpoint⟩
    let a (j : Fin m → F) := if h : j ∈ s then w ⟨j, h⟩ else 0
    refine ⟨a, fun j hj => by simpa [a, hj] using hw ⟨j, hj⟩, ?_, ?_⟩
    · rw [← Finset.sum_coe_sort s a]
      simpa [a] using hs
    · funext i
      rw [Finset.sum_apply, ← Finset.sum_coe_sort s (fun j => (a j • j) i)]
      simpa [a, smul_eq_mul] using (hpoint i).symm

private theorem dOpenFaceUnion {m : ℕ} {S : Set (Finset (Fin m → F))} (hS : S.Finite) :
    Definable E (openFaceUnion S) := by
  letI : Finite S := hS.to_subtype
  letI := E.interpretation
  apply dCongr (Set.definable_iUnion_of_finite (fun s : S => dOpenSimplex (E := E) s.val))
  intro p
  change (p ∈ ⋃ s ∈ S, openSimplex s) ↔ p ∈ ⋃ s : S, openSimplex s.val
  simp only [mem_iUnion₂, mem_iUnion]
  exact ⟨fun ⟨s, hs, hp⟩ => ⟨⟨s, hs⟩, hp⟩, fun ⟨s, hp⟩ => ⟨s.val, s.property, hp⟩⟩

variable {n : ℕ} {K : FiniteSimplicialComplex F n} {R : FaceRanks K}

private theorem dModelCells (M : SectionModel R) (hK : K.HasRationalVertices) :
    ∀ c : Cell R, Definable E (openCell M c) ∧ Definable E (closedCell M c) ∧
      Definable E (cellBoundary M c) := by
  obtain ⟨L, _, _, hmark, _⟩ := stack_triangulation M hK
  intro c
  obtain ⟨S, hsub, he⟩ := hmark c
  have hop : Definable E (openCell M c) := he ▸ dOpenFaceUnion (L.finite_faces.subset hsub)
  have hcl : Definable E (closedCell M c) := (closure_openCell M c) ▸ dClosure hop
  exact ⟨hop, hcl, dAnd hcl (dNot hop)⟩

private theorem cellBoundary_closed (M : SectionModel R) (c : Cell R) :
    IsClosed (cellBoundary M c) := by
  haveI := finite_cells R
  let D := {d | closedCell M d ⊆ cellBoundary M c}
  have he : cellBoundary M c = ⋃ d ∈ D, closedCell M d := by
    ext p
    rw [mem_iUnion₂]
    constructor
    · intro hp
      obtain ⟨d, _, hsub, hd⟩ := cell_boundary_decomposition M c hp
      exact ⟨d, hsub, openCell_subset_closedCell M d hd⟩
    · rintro ⟨d, hd, hp⟩
      exact hd hp
  rw [he]
  exact D.toFinite.isClosed_biUnion fun d _ => isClosed_closedCell M d

private theorem modelCells_bounded (M : SectionModel R) (hK : K.HasRationalVertices) :
    ∃ B : F, ∀ c : Cell R, ∀ p ∈ closedCell M c, ∀ j, |p j| ≤ B := by
  classical
  obtain ⟨L, _, hcover, _, _⟩ := stack_triangulation M hK
  haveI : Finite L.faces := L.finite_faces.to_subtype
  haveI := Fintype.ofFinite L.faces
  let B : F := ∑ s : L.faces, ∑ p ∈ s.val, ∑ j : Fin (n + 1), |p j|
  have hvert (s : L.faces) (p : Fin (n + 1) → F) (hp : p ∈ s.val) (j : Fin (n + 1)) : |p j| ≤ B := by
    apply le_trans (Finset.single_le_sum (fun i _ => abs_nonneg (p i)) (Finset.mem_univ j))
    have hps : (∑ j : Fin (n + 1), |p j|) ≤
        ∑ q ∈ s.val, ∑ i : Fin (n + 1), |q i| :=
      Finset.single_le_sum (fun (q : Fin (n + 1) → F) _ => Finset.sum_nonneg
        (fun i _ => abs_nonneg (q i))) hp
    exact hps.trans (Finset.single_le_sum (f := fun (t : L.faces) => ∑ q ∈ t.val, ∑ i : Fin (n + 1), |q i|) (fun (t : L.faces) _ =>
      Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun i _ => abs_nonneg (q i))
      (Finset.mem_univ s))
  refine ⟨B, fun c p hp j => ?_⟩
  have hspace : p ∈ L.toSimplicialComplex.space := by
    change p ∈ L.realization
    rw [hcover]
    exact mem_iUnion.mpr ⟨c, hp⟩
  obtain ⟨s, hs, hps⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hspace
  let box := univ.pi (fun _ : Fin (n + 1) => Icc (-B) B)
  have hconv : Convex F box := convex_pi fun _ _ => convex_Icc _ _
  have hsub : (s : Set (Fin (n + 1) → F)) ⊆ box := by
    intro q hq
    exact mem_pi.mpr fun i _ => abs_le.mp (hvert ⟨s, hs⟩ q hq i)
  exact abs_le.mpr (mem_pi.mp (convexHull_min hsub hconv hps) j (mem_univ _))

end ModelDefinability


section InitialChartDefinability

universe v w
variable [IsRealClosed F] {E : Expansion.{u,v,w} F}
variable {n : ℕ} {K : FiniteSimplicialComplex F n} {R : FaceRanks K}
variable {g : ∀ s : Face K, Fin (R.count s) → (Fin n → F) → F}

open FirstOrder
open private D dCongr dAnd dNot dPull dEx dFiniteAll from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dPolynomialEq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FaceLimits
open private graphCell from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PolyhedralStacks

private theorem dCoordEq {ι : Type*} (i j : ι) : D E (fun z => z i = z j) := by
  apply dCongr (dPolynomialEq (.X i - .X j))
  intro z
  change z i = z j ↔ MvPolynomial.eval z (.X i - .X j) = (0 : F)
  simp only [map_sub, MvPolynomial.eval_X, sub_eq_zero]

private theorem dRescale {ι : Type*} (a b c d t q : ι) :
    D E (fun z => z q = rescale (z a) (z b) (z c) (z d) (z t)) := by
  letI := E.interpretation
  let P : MvPolynomial ι F :=
    (.X q - .X c) * (.X b - .X a) - (.X t - .X a) * (.X d - .X c)
  apply dCongr (Set.Definable.union (dAnd (dCoordEq a b) (dCoordEq q c))
    (dAnd (dNot (dCoordEq a b)) (dPolynomialEq P)))
  intro z
  change (z q = rescale (z a) (z b) (z c) (z d) (z t)) ↔
    (z a = z b ∧ z q = z c) ∨ (z a ≠ z b ∧ MvPolynomial.eval z P = 0)
  simp only [P, map_sub, map_mul, MvPolynomial.eval_X, sub_eq_zero]
  by_cases he : z a = z b
  · simp [rescale, he]
  · simp only [rescale, he, ite_false, false_and, false_or]
    rw [and_iff_right he]
    have hz : z b - z a ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    constructor
    · intro h
      rw [h, add_sub_cancel_left]
      field_simp
    · intro h
      have hh : z q - z c = ((z t - z a) * (z d - z c)) / (z b - z a) :=
        (eq_div_iff hz).mpr h
      rw [div_mul_eq_mul_div]
      exact (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)

private theorem dModelHeight (M : SectionModel R) (hK : K.HasRationalVertices)
    (s : Face K) (i : Fin (R.count s)) :
    DefinableMap E (fun x : closedBase s => fun _ : Fin 1 => M.height s i x) := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  have h := (dModelCells (E := E) M hK (graphCell R s i)).2.1
  apply dCongr (dPull h e.symm)
  intro z
  change (∃ x : closedBase s, z ∘ Sum.inl = x.val ∧
    z ∘ Sum.inr = fun _ : Fin 1 => M.height s i x.val) ↔ _
  have he₁ : Fin.init (z ∘ e.symm) = z ∘ Sum.inl := by
    funext j
    change z (e.symm j.castSucc) = z (.inl j)
    congr 1
    apply e.injective
    simp [e]
  have he₂ : (z ∘ e.symm) (Fin.last n) = z (.inr 0) := by
    change z (e.symm (Fin.last n)) = z (.inr 0)
    congr 1
    apply e.injective
    simp [e]
  change _ ↔ (Fin.init (z ∘ e.symm) ∈ closedBase s ∧
    M.height s i (Fin.init (z ∘ e.symm)) ≤ (z ∘ e.symm) (Fin.last n) ∧
    (z ∘ e.symm) (Fin.last n) ≤ M.height s i (Fin.init (z ∘ e.symm)))
  rw [he₁, he₂]
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨hx.symm ▸ x.property, ?_⟩
    have he := congrFun hy 0
    change z (.inr 0) = M.height s i x.val at he
    rw [hx, he]
    exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨hx, ha, hb⟩
    refine ⟨⟨z ∘ Sum.inl, hx⟩, rfl, funext fun j => ?_⟩
    rw [Subsingleton.elim j 0]
    exact le_antisymm hb ha

private theorem dHeightAt {ι : Type*} {A : Set (Fin n → F)}
    {f : (Fin n → F) → F}
    (h : DefinableMap E (fun x : A => fun _ : Fin 1 => f x.val))
    (p : Fin n → ι) (i : ι) :
    D E (fun z => z ∘ p ∈ A ∧ z i = f (z ∘ p)) := by
  apply dCongr (dPull h (Sum.elim p (fun _ => i)))
  intro z
  change (z ∘ p ∈ A ∧ z i = f (z ∘ p)) ↔
    ∃ x : A, z ∘ p = x.val ∧ (fun _ : Fin 1 => z i) = fun _ => f x.val
  exact ⟨fun ⟨ha, he⟩ => ⟨⟨z ∘ p, ha⟩, rfl, funext fun _ => he⟩,
    fun ⟨x, hx, he⟩ => ⟨hx.symm ▸ x.property, by rw [hx]; exact congrFun he 0⟩⟩

private theorem dFirstCellHomeomorph (M : SectionModel R) (hK : K.HasRationalVertices)
    (hcont : ∀ s i, ContinuousOn (g s i) (closedBase s))
    (hstrict : ∀ s x, x ∈ openBase s → StrictMono (fun i => g s i x))
    (hagrees : ∀ {t s : Face K} (h : FaceLE t s) i,
      EqOn (g s i) (g t (R.restrict h i)) (closedBase t))
    (hd : ∀ s i, DefinableMap E (fun x : closedBase s => fun _ : Fin 1 => g s i x))
    (c : Cell R) : DefinableMap E
      (fun p => (firstCellHomeomorph M hcont hstrict @hagrees c p).val) := by
  let J := Fin (n + 1) ⊕ Fin (n + 1)
  let ix : Fin n → J ⊕ Fin 4 := fun j => .inl (.inl j.castSucc)
  let iy : Fin n → J ⊕ Fin 4 := fun j => .inl (.inr j.castSucc)
  let iz : J ⊕ Fin 4 := .inl (.inl (Fin.last n))
  let iw : J ⊕ Fin 4 := .inl (.inr (Fin.last n))
  have hsrc := (dModelCells (E := E) M hK c).2.1
  have h := dAnd (dPull hsrc (Sum.inl ∘ Sum.inl))
    (dAnd (dFiniteAll fun j => dCoordEq (ix j) (iy j))
      (dAnd (dHeightAt (dModelHeight M hK c.face c.lower) ix (.inr 0))
        (dAnd (dHeightAt (dModelHeight M hK c.face c.upper) ix (.inr 1))
          (dAnd (dHeightAt (hd c.face c.lower) ix (.inr 2))
            (dAnd (dHeightAt (hd c.face c.upper) ix (.inr 3))
              (dRescale (.inr 0) (.inr 1) (.inr 2) (.inr 3) iz iw))))))
  apply dCongr (dEx h)
  intro z
  let x := Fin.init (z ∘ Sum.inl)
  let a := M.height c.face c.lower x
  let b := M.height c.face c.upper x
  let l := g c.face c.lower x
  let u := g c.face c.upper x
  change (∃ p : closedCell M c, z ∘ Sum.inl = p.val ∧
      z ∘ Sum.inr = (firstCellHomeomorph M hcont hstrict @hagrees c p).val) ↔
    ∃ v : Fin 4 → F, z ∘ Sum.inl ∈ closedCell M c ∧
      (∀ j : Fin n, z (.inl j.castSucc) = z (.inr j.castSucc)) ∧
      (x ∈ closedBase c.face ∧ v 0 = a) ∧ (x ∈ closedBase c.face ∧ v 1 = b) ∧
      (x ∈ closedBase c.face ∧ v 2 = l) ∧ (x ∈ closedBase c.face ∧ v 3 = u) ∧
      z (.inr (Fin.last n)) = rescale (v 0) (v 1) (v 2) (v 3) (z (.inl (Fin.last n)))
  constructor
  · rintro ⟨p, hp, hq⟩
    have hx : x ∈ closedBase c.face := by dsimp [x]; rw [hp]; exact p.property.1
    refine ⟨![a,b,l,u], hp.symm ▸ p.property, ?_, ⟨hx, rfl⟩, ⟨hx, rfl⟩,
      ⟨hx, rfl⟩, ⟨hx, rfl⟩, ?_⟩
    · intro j
      have hj := congrFun (firstCellHomeomorph_base M hcont hstrict @hagrees c p) j
      rw [← hp, ← hq] at hj
      exact hj.symm
    · have hv := congrFun hq (Fin.last n)
      dsimp [a, b, l, u, x]
      rw [hp]
      refine hv.trans ?_
      change Fin.snoc (α := fun _ => F) (Fin.init p.val) _ (Fin.last n) = _
      rw [Fin.snoc_last]
      have hlast : z (.inl (Fin.last n)) = p.val (Fin.last n) := congrFun hp _
      rw [hlast]
      rfl
  · rintro ⟨v, hp, hbase, ⟨_, ha⟩, ⟨_, hb⟩, ⟨_, hl⟩, ⟨_, hu⟩, hval⟩
    refine ⟨⟨z ∘ Sum.inl, hp⟩, rfl, funext fun j => ?_⟩
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [ha, hb, hl, hu] at hval
      change z (.inr (Fin.last n)) =
        Fin.snoc (α := fun _ => F) x (rescale a b l u (z (.inl (Fin.last n)))) (Fin.last n)
      simpa only [Fin.snoc_last] using hval
    · change z (.inr i.castSucc) = Fin.snoc (α := fun _ => F) x
        (rescale a b l u (z (.inl (Fin.last n)))) i.castSucc
      rw [Fin.snoc_castSucc]
      exact (hbase i).symm

end InitialChartDefinability

section CorrectCell

universe v w
variable [IsRealClosed F] {E : Expansion.{u,v,w} F}
variable {n : ℕ} {K : FiniteSimplicialComplex F n} {R : FaceRanks K}
variable {M : SectionModel R} {c : Cell R}
variable {g : ∀ s : Face K, Fin (R.count s) → (Fin n → F) → F}

private def targetBoundary : Set (Fin (n + 1) → F) :=
  targetClosedCell g c \ targetOpenCell g c

private def cellBoundaryChart
    (h : closedCell M c ≃ₜ targetClosedCell g c)
    (hh : ∀ p, (h p).val ∈ targetOpenCell g c ↔ p.val ∈ openCell M c) :
    cellBoundary M c ≃ₜ targetBoundary (g := g) (c := c) := by
  let h₁ : cellBoundary M c ≃ₜ {p : closedCell M c // p.val ∉ openCell M c} := {
    toFun := fun p => ⟨⟨p.val, p.property.1⟩, p.property.2⟩
    invFun := fun p => ⟨p.val.val, p.val.property, p.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let h₂ : targetBoundary (g := g) (c := c) ≃ₜ
      {p : targetClosedCell g c // p.val ∉ targetOpenCell g c} := {
    toFun := fun p => ⟨⟨p.val, p.property.1⟩, p.property.2⟩
    invFun := fun p => ⟨p.val.val, p.val.property, p.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact h₁.trans ((h.subtype (fun p => not_congr (hh p).symm)).trans h₂.symm)

open private dCongr dAnd dPull from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability

private theorem dBoundaryChart
    (h : closedCell M c ≃ₜ targetClosedCell g c)
    (hh : ∀ p, (h p).val ∈ targetOpenCell g c ↔ p.val ∈ openCell M c)
    (hd : DefinableMap E (fun p => (h p).val))
    (hB : Definable E (cellBoundary M c)) :
    DefinableMap E (fun p => (cellBoundaryChart h hh p).val) := by
  apply dCongr (dAnd hd (dPull hB Sum.inl))
  intro z
  change (∃ p : cellBoundary M c, z ∘ Sum.inl = p.val ∧
    z ∘ Sum.inr = (h ⟨p.val, p.property.1⟩).val) ↔
    (∃ p : closedCell M c, z ∘ Sum.inl = p.val ∧ z ∘ Sum.inr = (h p).val) ∧
      z ∘ Sum.inl ∈ cellBoundary M c
  exact ⟨fun ⟨p, hp, hq⟩ => ⟨⟨⟨p.val, p.property.1⟩, hp, hq⟩, hp.symm ▸ p.property⟩,
    fun ⟨⟨p, hp, hq⟩, hb⟩ => ⟨⟨p.val, hp ▸ hb⟩, hp, hq⟩⟩

private theorem extend_cell_chart (ho : IsOMinimal E)
    (h : closedCell M c ≃ₜ targetClosedCell g c)
    (hh : ∀ p, (h p).val ∈ targetOpenCell g c ↔ p.val ∈ openCell M c)
    (hbase : ∀ p, Fin.init (h p).val = Fin.init p.val)
    (hd : DefinableMap E (fun p => (h p).val))
    (hB : Definable E (cellBoundary M c)) (hBc : IsClosed (cellBoundary M c))
    (hCb : ∃ b : F, ∀ x ∈ closedCell M c, ∀ j, |x j| ≤ b)
    (k : cellBoundary M c ≃ₜ targetBoundary (g := g) (c := c))
    (hk : ∀ p, Fin.init (k p).val = Fin.init p.val)
    (hkd : DefinableMap E (fun p => (k p).val)) :
    ∃ j : closedCell M c ≃ₜ targetClosedCell g c,
      DefinableMap E (fun p => (j p).val) ∧
      (∀ p, Fin.init (j p).val = Fin.init p.val) ∧
      (∀ p, (j p).val ∈ targetOpenCell g c ↔ p.val ∈ openCell M c) ∧
      ∀ p : cellBoundary M c, (j ⟨p.val, p.property.1⟩).val = (k p).val := by
  let H := cellBoundaryChart h hh
  have hHd := dBoundaryChart h hh hd hB
  have hH (p : cellBoundary M c) : Fin.init (H p).val = Fin.init p.val :=
    hbase ⟨p.val, p.property.1⟩
  let f := k.trans H.symm
  have hfd : DefinableMap E (fun y => (f y).val) :=
    definable_composition E hkd (dInverseEquiv H.toEquiv hHd) (fun p => (k p).property)
  have hfb (p : cellBoundary M c) : Fin.init (f p).val = Fin.init p.val := by
    have he := hH (f p)
    change Fin.init (H (H.symm (k p))).val = _ at he
    rw [H.apply_symm_apply] at he
    exact he.symm.trans (hk p)
  let r := radialHomeomorph M c ho hB hBc hCb f hfd
  refine ⟨r.trans h,
    definable_composition E (dRadial M c f.toEquiv hfd) hd (fun p => (r p).property),
    ?_, ?_, ?_⟩
  · intro p
    exact (hbase (r p)).trans (extendBoundaryEquiv_base M c f.toEquiv hfb p)
  · intro p
    exact (hh (r p)).trans (extendBoundaryEquiv_open M c f.toEquiv p)
  · intro p
    have he : r ⟨p.val, p.property.1⟩ = ⟨(f p).val, (f p).property.1⟩ :=
      Subtype.ext (extendBoundaryEquiv_onBoundary M c f.toEquiv p)
    change (h (r ⟨p.val, p.property.1⟩)).val = (k p).val
    rw [he]
    change (H (H.symm (k p))).val = (k p).val
    rw [H.apply_symm_apply]

end CorrectCell

section Selection

variable [IsRealClosed F]
variable {n : ℕ} {K : FiniteSimplicialComplex F n} {R : FaceRanks K}

private theorem closedCells_eq_openCells (M : SectionModel R) (C : Set (Cell R))
    (hC : ∀ c ∈ C, ∀ d, openCell M d ⊆ cellBoundary M c → d ∈ C) :
    (⋃ c ∈ C, closedCell M c) = ⋃ c ∈ C, openCell M c := by
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨c, hc, hp⟩
    by_cases hop : p ∈ openCell M c
    · exact ⟨c, hc, hop⟩
    · obtain ⟨d, _, hsub, hd⟩ := cell_boundary_decomposition M c ⟨hp, hop⟩
      exact ⟨d, hC c hc d ((openCell_subset_closedCell M d).trans hsub), hd⟩
  · rintro ⟨c, hc, hp⟩
    exact ⟨c, hc, openCell_subset_closedCell M c hp⟩

private theorem triangulate_selected_cells (M : SectionModel R) (hK : K.HasRationalVertices)
    (C : Set (Cell R))
    (hC : ∀ c ∈ C, ∀ d, openCell M d ⊆ cellBoundary M c → d ∈ C) :
    ∃ L : FiniteSimplicialComplex F (n + 1), L.HasRationalVertices ∧
      ∃ S ⊆ L.faces, openFaceUnion S = ⋃ c ∈ C, closedCell M c ∧
        ∀ c ∈ C, ∃ T ⊆ S, openFaceUnion T = openCell M c := by
  classical
  obtain ⟨L, hL, _, hmark, _⟩ := stack_triangulation M hK
  choose T hTsub hT using hmark
  let S := ⋃ c ∈ C, T c
  refine ⟨L, hL, S, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨c, _, hcs⟩ := mem_iUnion₂.mp hs
    exact hTsub c hcs
  · rw [closedCells_eq_openCells M C hC]
    ext p
    change (p ∈ ⋃ s ∈ S, openSimplex s) ↔ p ∈ ⋃ c ∈ C, openCell M c
    rw [mem_iUnion₂, mem_iUnion₂]
    constructor
    · rintro ⟨s, hs, hp⟩
      obtain ⟨c, hc, hcs⟩ := mem_iUnion₂.mp hs
      refine ⟨c, hc, ?_⟩
      rw [← hT c]
      exact mem_iUnion₂.mpr ⟨s, hcs, hp⟩
    · rintro ⟨c, hc, hp⟩
      have hp' : p ∈ Specs.JointGeometry.GEO13_Complexes.openFaceUnion (T c) := by
        rw [hT c]
        exact hp
      obtain ⟨s, hs, hps⟩ := mem_iUnion₂.mp hp'
      exact ⟨s, mem_iUnion₂.mpr ⟨c, hc, hs⟩, hps⟩
  · exact fun c hc => ⟨T c, fun s hs => mem_iUnion₂.mpr ⟨c, hc, hs⟩, hT c⟩

end Selection

section Assemble

universe v w
variable [IsRealClosed F] {E : Expansion.{u,v,w} F}
variable {n : ℕ} {K : FiniteSimplicialComplex F n} {R : FaceRanks K}
variable {M : SectionModel R}
variable {g : ∀ s : Face K, Fin (R.count s) → (Fin n → F) → F}

open FirstOrder
open private dCongr dAnd dPull from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private finite_cells from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PolyhedralStacks

private structure CellChart (E : Expansion.{u,v,w} F) (M : SectionModel R)
    (g : ∀ s : Face K, Fin (R.count s) → (Fin n → F) → F) (c : Cell R) where
  map : closedCell M c ≃ₜ targetClosedCell g c
  definable_map : DefinableMap E (fun p => (map p).val)
  base : ∀ p, Fin.init (map p).val = Fin.init p.val
  open_iff : ∀ p, (map p).val ∈ targetOpenCell g c ↔ p.val ∈ openCell M c

private abbrev ClosedModel (M : SectionModel R) (C : Set (Cell R)) :=
  ⋃ c ∈ C, closedCell M c
private abbrev ClosedTarget
    (g : ∀ s : Face K, Fin (R.count s) → (Fin n → F) → F) (C : Set (Cell R)) :=
  ⋃ c ∈ C, targetClosedCell g c

private theorem mem_selected_closed (C : Set (Cell R)) {c : Cell R} (hc : c ∈ C) :
    closedCell M c ⊆ ClosedModel M C :=
  fun _ hp => mem_iUnion₂.mpr ⟨c, hc, hp⟩

private theorem mem_selected_target (C : Set (Cell R)) {c : Cell R} (hc : c ∈ C) :
    targetClosedCell g c ⊆ ClosedTarget g C :=
  fun _ hp => mem_iUnion₂.mpr ⟨c, hc, hp⟩

private def respectsBoundary {C : Set (Cell R)}
    (charts : ∀ c : C, CellChart E M g c.val) : Prop :=
  ∀ (c d : C) (p : Fin (n + 1) → F) (hp : p ∈ closedCell M c.val)
    (hd : p ∈ openCell M d.val),
    ((charts c).map ⟨p, hp⟩).val =
      ((charts d).map ⟨p, openCell_subset_closedCell M d.val hd⟩).val

private theorem assemble_charts (ho : IsOMinimal E)
    (hK : K.HasRationalVertices)
    (hstrict : ∀ s x, x ∈ openBase s → StrictMono (fun i => g s i x))
    (hagrees : ∀ {t s : Face K} (h : FaceLE t s) i,
      EqOn (g s i) (g t (R.restrict h i)) (closedBase t))
    (C : Set (Cell R))
    (hC : ∀ c ∈ C, ∀ d, openCell M d ⊆ cellBoundary M c → d ∈ C)
    (charts : ∀ c : C, CellChart E M g c.val)
    (hcharts : respectsBoundary charts) :
    ∃ h : CoordinateHomeomorph (ClosedModel M C) (ClosedTarget g C),
      DefinableMap E (fun p => (h p).val) ∧
      (∀ p, Fin.init (h p).val = Fin.init p.val) ∧
      ∀ (c : C) (p : closedCell M c.val),
        (h ⟨p.val, mem_selected_closed C c.property p.property⟩).val = ((charts c).map p).val := by
  classical
  haveI : Finite (Cell R) := finite_cells R
  haveI : Finite C := Finite.of_injective Subtype.val Subtype.val_injective
  have hcover (p : ClosedModel M C) : ∃ c : C, p.val ∈ openCell M c.val := by
    have hm := p.property
    change p.val ∈ ⋃ c ∈ C, closedCell M c at hm
    rw [closedCells_eq_openCells M C hC] at hm
    obtain ⟨c, hc, hp⟩ := mem_iUnion₂.mp hm
    exact ⟨⟨c, hc⟩, hp⟩
  let index (p : ClosedModel M C) := (hcover p).choose
  have hopen (p : ClosedModel M C) : p.val ∈ openCell M (index p).val :=
    (hcover p).choose_spec
  let f (p : ClosedModel M C) : ClosedTarget g C :=
    let q := (charts (index p)).map ⟨p.val, openCell_subset_closedCell M _ (hopen p)⟩
    ⟨q.val, mem_selected_target C (index p).property q.property⟩
  have hres (c : C) (p : ClosedModel M C) (hp : p.val ∈ closedCell M c.val) :
      (f p).val = ((charts c).map ⟨p.val, hp⟩).val :=
    (hcharts c (index p) p.val hp (hopen p)).symm
  have hfo (p : ClosedModel M C) : (f p).val ∈ targetOpenCell g (index p).val :=
    ((charts (index p)).open_iff _).mpr (hopen p)
  have hfi : Function.Injective f := by
    intro p q he
    have hq := hfo q
    rw [← he] at hq
    have hi : index p = index q := Subtype.ext
      (targetOpenCell_unique M hstrict @hagrees (hfo p) hq)
    have hfchar := hres (index q) p
      (hi ▸ openCell_subset_closedCell M _ (hopen p))
    have hqchar := hres (index q) q (openCell_subset_closedCell M _ (hopen q))
    apply Subtype.ext
    exact congrArg (Subtype.val : closedCell M (index q).val → _) ((charts (index q)).map.injective
      (Subtype.ext (hfchar.symm.trans ((congrArg Subtype.val he).trans hqchar))))
  have hfs : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨c, hc, hqc⟩ := mem_iUnion₂.mp hq
    let p := (charts ⟨c, hc⟩).map.symm ⟨q, hqc⟩
    refine ⟨⟨p.val, mem_selected_closed C hc p.property⟩, Subtype.ext ?_⟩
    exact (hres ⟨c, hc⟩ _ p.property).trans
      (congrArg Subtype.val ((charts ⟨c, hc⟩).map.apply_symm_apply ⟨q, hqc⟩))
  let fval (p : ClosedModel M C) := (f p).val
  have hfd : DefinableMap E fval := by
    letI := E.interpretation
    apply dCongr (Set.definable_iUnion_of_finite (fun c : C => (charts c).definable_map))
    intro z
    change (∃ p : ClosedModel M C, z ∘ Sum.inl = p.val ∧ z ∘ Sum.inr = fval p) ↔
      z ∈ ⋃ c : C, {z | ∃ p : closedCell M c.val, z ∘ Sum.inl = p.val ∧
        z ∘ Sum.inr = ((charts c).map p).val}
    rw [mem_iUnion]
    constructor
    · rintro ⟨p, hp, hq⟩
      let c := index p
      let r : closedCell M c.val := ⟨p.val, openCell_subset_closedCell M _ (hopen p)⟩
      exact ⟨c, r, hp, hq.trans (hres c p r.property)⟩
    · rintro ⟨c, p, hp, hq⟩
      let q : ClosedModel M C := ⟨p.val, mem_selected_closed C c.property p.property⟩
      exact ⟨q, hp, hq.trans (hres c q p.property).symm⟩
  have hfc : Continuous fval := by
    let S (c : C) := (Subtype.val : ClosedModel M C → _) ⁻¹' closedCell M c.val
    apply (locallyFinite_of_finite S).continuous
    · ext p
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨c, hc, hp⟩ := mem_iUnion₂.mp p.property
      exact ⟨⟨c, hc⟩, hp⟩
    · exact fun c => (isClosed_closedCell M c.val).preimage continuous_subtype_val
    · intro c
      apply continuousOn_iff_continuous_domRestrict.mpr
      let emb : S c → closedCell M c.val := fun p => ⟨p.val.val, p.property⟩
      have he : Continuous emb :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      have hh : Continuous (fun p => ((charts c).map (emb p)).val) :=
        continuous_subtype_val.comp ((charts c).map.continuous.comp he)
      convert hh using 1
      exact funext fun p => hres c p.val p.property
  have hdc : Definable E (ClosedModel M C) := by
    letI := E.interpretation
    have he : ClosedModel M C = ⋃ c : C, closedCell M c.val := by
      ext p
      change (p ∈ ⋃ c ∈ C, closedCell M c) ↔ p ∈ ⋃ c : C, closedCell M c.val
      simp only [mem_iUnion]
      exact ⟨fun ⟨c, hc, hp⟩ => ⟨⟨c, hc⟩, hp⟩, fun ⟨c, hp⟩ => ⟨c.val, c.property, hp⟩⟩
    rw [he]
    exact Set.definable_iUnion_of_finite (fun c : C => (dModelCells M hK c.val).2.1)
  have hcc : IsClosed (ClosedModel M C) :=
    C.toFinite.isClosed_biUnion (fun c _ => isClosed_closedCell M c)
  have hbc : ∃ B : F, ∀ p ∈ ClosedModel M C, ∀ j, |p j| ≤ B := by
    obtain ⟨B, hB⟩ := modelCells_bounded M hK
    exact ⟨B, fun p hp => by
      obtain ⟨c, _, hc⟩ := mem_iUnion₂.mp hp
      exact hB c p hc⟩
  let e : ClosedModel M C ≃ ClosedTarget g C := Equiv.ofBijective f ⟨hfi, hfs⟩
  let er : ClosedTarget g C ≃ range fval := Set.equivOfEq (by
    ext q
    exact ⟨fun hq => ⟨e.symm ⟨q, hq⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩,
      fun ⟨p, hp⟩ => hp ▸ (f p).property⟩)
  have hr : Continuous er := continuous_subtype_val.subtype_mk _
  let H : CoordinateHomeomorph (ClosedModel M C) (ClosedTarget g C) :=
    { toEquiv := e
      continuous_toFun := hfc.subtype_mk _
      continuous_invFun := by
        have hi : Function.Injective fval := fun _ _ he => hfi (Subtype.ext he)
        have hs := (continuous_inverse_of_closed_bounded E ho hdc hcc hbc hfd hfc hi).comp hr
        convert hs using 1
        funext y
        apply hi
        exact (congrArg Subtype.val (e.apply_symm_apply y)).trans
          (Equiv.apply_ofInjective_symm hi (er y)).symm }
  exact ⟨H, hfd, fun p => (charts (index p)).base _, fun c p => hres c _ p.property⟩

end Assemble

section Induction

universe v w
variable [IsRealClosed F] {E : Expansion.{u,v,w} F}
variable {n : ℕ} {K : FiniteSimplicialComplex F n} {R : FaceRanks K}
variable {M : SectionModel R}
variable {g : ∀ s : Face K, Fin (R.count s) → (Fin n → F) → F}

open private dCongr dAnd dPull from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private finite_cells from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PolyhedralStacks

private theorem level_lt_of_openCell_subset_boundary {c d : Cell R}
    (hd : openCell M d ⊆ cellBoundary M c) : cellLevel d < cellLevel c := by
  have hp := (cell_rays M d).1
  have hq := hd hp
  rcases (openCell_mem_closedCell_iff M hp).mp hq.1 with h | h
  · exact (hq.2 (h ▸ hp)).elim
  · exact h.1

private def pullChart {A B S T : Set (Fin (n + 1) → F)}
    (h : CoordinateHomeomorph A B) (hSA : S ⊆ A) (hTB : T ⊆ B)
    (hm : ∀ p : A, p.val ∈ S ↔ (h p).val ∈ T) :
    CoordinateHomeomorph S T where
  toFun p := ⟨(h ⟨p.val, hSA p.property⟩).val, (hm _).mp p.property⟩
  invFun q := ⟨(h.symm ⟨q.val, hTB q.property⟩).val, (hm _).mpr (by
    rw [h.apply_symm_apply]; exact q.property)⟩
  left_inv p := Subtype.ext (congrArg (Subtype.val : A → _) (h.symm_apply_apply ⟨p.val, hSA p.property⟩))
  right_inv q := Subtype.ext (congrArg (Subtype.val : B → _) (h.apply_symm_apply ⟨q.val, hTB q.property⟩))
  continuous_toFun := (continuous_subtype_val.comp
    (h.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp
    (h.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

private theorem dPullChart {A B S T : Set (Fin (n + 1) → F)}
    (h : CoordinateHomeomorph A B) (hSA : S ⊆ A) (hTB : T ⊆ B)
    (hm : ∀ p : A, p.val ∈ S ↔ (h p).val ∈ T)
    (hd : DefinableMap E (fun p => (h p).val)) (hs : Definable E S) :
    DefinableMap E (fun p => (pullChart h hSA hTB hm p).val) := by
  apply dCongr (dAnd hd (dPull hs Sum.inl))
  intro z
  change (∃ p : S, z ∘ Sum.inl = p.val ∧ z ∘ Sum.inr = (h ⟨p.val, hSA p.property⟩).val) ↔
    (∃ p : A, z ∘ Sum.inl = p.val ∧ z ∘ Sum.inr = (h p).val) ∧ z ∘ Sum.inl ∈ S
  exact ⟨fun ⟨p, hp, hq⟩ => ⟨⟨⟨p.val, hSA p.property⟩, hp, hq⟩, hp.symm ▸ p.property⟩,
    fun ⟨⟨p, hp, hq⟩, hb⟩ => ⟨⟨p.val, hp ▸ hb⟩, hp, hq⟩⟩

private theorem assembledBoundary
    (hstrict : ∀ s x, x ∈ openBase s → StrictMono (fun i => g s i x))
    (hagrees : ∀ {t s : Face K} (h : FaceLE t s) i,
      EqOn (g s i) (g t (R.restrict h i)) (closedBase t))
    {C : Set (Cell R)}
    (hC : ∀ c ∈ C, ∀ d, openCell M d ⊆ cellBoundary M c → d ∈ C)
    (charts : ∀ c : C, CellChart E M g c.val)
    (h : CoordinateHomeomorph (ClosedModel M C) (ClosedTarget g C))
    (hres : ∀ (c : C) (p : closedCell M c.val),
      (h ⟨p.val, mem_selected_closed C c.property p.property⟩).val = ((charts c).map p).val)
    (c : Cell R) (hc : c ∉ C)
    (hbd : ∀ d, openCell M d ⊆ cellBoundary M c → d ∈ C) :
    ∃ (hSA : cellBoundary M c ⊆ ClosedModel M C)
      (hTB : targetBoundary (g := g) (c := c) ⊆ ClosedTarget g C),
      ∀ p : ClosedModel M C, p.val ∈ cellBoundary M c ↔
        (h p).val ∈ targetBoundary (g := g) (c := c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨d, _, hsub, hpd⟩ := cell_boundary_decomposition M c hp
    exact mem_selected_closed C (hbd d ((openCell_subset_closedCell M d).trans hsub))
      (openCell_subset_closedCell M d hpd)
  · intro q hq
    obtain ⟨d, hd⟩ := targetClosedCell_cover hstrict @hagrees hq.1
    rcases (targetOpenCell_mem_closedCell_iff M hstrict @hagrees hd).mp hq.1 with he | ⟨_, hs⟩
    · exact (hq.2 (he ▸ hd)).elim
    · exact mem_selected_target C (hbd d ((openCell_subset_closedCell M d).trans hs))
        ((targetOpenCell_mem_closedCell_iff M hstrict @hagrees hd).mpr (Or.inl rfl))
  · intro p
    have hm := p.property
    change p.val ∈ ⋃ c ∈ C, closedCell M c at hm
    rw [closedCells_eq_openCells M C hC] at hm
    obtain ⟨d, hdC, hd⟩ := mem_iUnion₂.mp hm
    let q : closedCell M d := ⟨p.val, openCell_subset_closedCell M d hd⟩
    have hq := hres ⟨d, hdC⟩ q
    change (h p).val = _ at hq
    have hopen : (h p).val ∈ targetOpenCell g d := hq.symm ▸
      ((charts ⟨d, hdC⟩).open_iff q).mpr hd
    have hdne : d ≠ c := fun he => hc (he ▸ hdC)
    have hn : p.val ∉ openCell M c := fun he => hdne (openCell_unique M hd he)
    have hn' : (h p).val ∉ targetOpenCell g c :=
      fun he => hdne (targetOpenCell_unique M hstrict @hagrees hopen he)
    exact and_congr (corresponding_closedCell_mem M hstrict @hagrees hd hopen
      (congrArg Fin.init hq |>.trans ((charts ⟨d, hdC⟩).base q))) (iff_of_true hn hn')

private theorem build_charts (ho : IsOMinimal E)
    (hK : K.HasRationalVertices)
    (hcont : ∀ s i, ContinuousOn (g s i) (closedBase s))
    (hstrict : ∀ s x, x ∈ openBase s → StrictMono (fun i => g s i x))
    (hagrees : ∀ {t s : Face K} (h : FaceLE t s) i,
      EqOn (g s i) (g t (R.restrict h i)) (closedBase t))
    (hd : ∀ s i, DefinableMap E (fun x : closedBase s => fun _ : Fin 1 => g s i x))
    (C : Set (Cell R))
    (hC : ∀ c ∈ C, ∀ d, openCell M d ⊆ cellBoundary M c → d ∈ C) :
    ∃ charts : ∀ c : C, CellChart E M g c.val, respectsBoundary charts := by
  classical
  let cut (k : ℕ) : Set (Cell R) := {c | c ∈ C ∧ cellLevel c < k}
  have hcut k : ∀ c ∈ cut k, ∀ d, openCell M d ⊆ cellBoundary M c → d ∈ cut k :=
    fun c hc d h => ⟨hC c hc.1 d h, (level_lt_of_openCell_subset_boundary h).trans hc.2⟩
  have aux (k : ℕ) : ∃ charts : ∀ c : cut k, CellChart E M g c.val,
      respectsBoundary charts := by
    induction k with
    | zero =>
      exact ⟨fun c => (Nat.not_lt_zero _ c.property.2).elim,
        fun c => (Nat.not_lt_zero _ c.property.2).elim⟩
    | succ k ih =>
      obtain ⟨old, hold⟩ := ih
      obtain ⟨h, hdef, hbase, hres⟩ :=
        assemble_charts ho hK hstrict @hagrees (cut k) (hcut k) old hold
      have build (c : cut (k+1)) (hc : c.val ∉ cut k) :
          ∃ j : CellChart E M g c.val, ∀ p : cellBoundary M c.val,
            ∃ hp : p.val ∈ ClosedModel M (cut k),
              (j.map ⟨p.val, p.property.1⟩).val = (h ⟨p.val, hp⟩).val := by
        have hk : cellLevel c.val = k := by
          have h₁ : cellLevel c.val < k + 1 := c.property.2
          have h₂ : ¬cellLevel c.val < k := fun hh => hc ⟨c.property.1, hh⟩
          omega
        have hbd : ∀ d, openCell M d ⊆ cellBoundary M c.val → d ∈ cut k := by
          intro d hh
          exact ⟨hC c.val c.property.1 d hh,
            hk ▸ level_lt_of_openCell_subset_boundary hh⟩
        obtain ⟨hs, ht, hm⟩ := assembledBoundary hstrict @hagrees (hcut k) old h hres c.val hc hbd
        let cb := pullChart h hs ht hm
        have hBd := (dModelCells (E := E) M hK c.val).2.2
        have hcb := dPullChart h hs ht hm hdef hBd
        let f := firstCellHomeomorph M hcont hstrict @hagrees c.val
        obtain ⟨j, hjd, hjb, hjo, hjagree⟩ := extend_cell_chart ho f
          (firstCellHomeomorph_open M hcont hstrict @hagrees c.val)
          (firstCellHomeomorph_base M hcont hstrict @hagrees c.val)
          (dFirstCellHomeomorph M hK hcont hstrict @hagrees hd c.val)
          hBd (cellBoundary_closed M c.val)
          ((modelCells_bounded M hK).imp fun _ hg => hg c.val)
          cb (fun p => hbase ⟨p.val, hs p.property⟩) hcb
        exact ⟨⟨j, hjd, hjb, hjo⟩, fun p => ⟨hs p.property, hjagree p⟩⟩
      choose new hnew using build
      let next (c : cut (k+1)) : CellChart E M g c.val :=
        if hc : c.val ∈ cut k then old ⟨c.val, hc⟩ else new c hc
      refine ⟨next, ?_⟩
      intro c d p hp hpd
      rcases (openCell_mem_closedCell_iff M hpd).mp hp with he | ⟨hlt, hsub⟩
      · have he' : d = c := Subtype.ext he
        subst d
        rfl
      · have hd : d.val ∈ cut k := by
          have hc : cellLevel c.val < k + 1 := c.property.2
          exact ⟨d.property.1, by omega⟩
        by_cases hc : c.val ∈ cut k
        · simpa only [next, dif_pos hc, dif_pos hd] using
            hold ⟨c.val, hc⟩ ⟨d.val, hd⟩ p hp hpd
        · obtain ⟨hq, he⟩ := hnew c hc
            ⟨p, hsub (openCell_subset_closedCell M d.val hpd)⟩
          simpa only [next, dif_neg hc, dif_pos hd] using he.trans
            (hres ⟨d.val, hd⟩ ⟨p, openCell_subset_closedCell M d.val hpd⟩)
  haveI : Finite (Cell R) := finite_cells R
  obtain ⟨k, hk⟩ := (Set.finite_range (cellLevel (R := R))).bddAbove
  have he : cut (k + 1) = C := by
    ext c
    exact ⟨fun hc => hc.1, fun hc => ⟨hc, Nat.lt_succ_of_le (hk (mem_range_self c))⟩⟩
  obtain ⟨charts, hcharts⟩ := aux (k + 1)
  let j (c : C) := charts ⟨c.val, he.symm ▸ c.property⟩
  exact ⟨j, fun c d p hp hd =>
    hcharts ⟨c.val, he.symm ▸ c.property⟩ ⟨d.val, he.symm ▸ d.property⟩ p hp hd⟩

end Induction

end
end JointGeometry.GEO13.StackGluing

namespace JointGeometry.GEO13

open Set Specs.JointGeometry.GEO13_PolyhedralStacks
open Specs.JointGeometry.GEO13_StackGluing StackGluing

universe u v w

open private dCongr from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability

theorem stack_gluing : stackGluingStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n K hK R M g hcont hdef hstrict hagrees C hC
  letI : TopologicalSpace F := Preorder.topology F
  obtain ⟨charts, hc⟩ := build_charts (M := M) ho hK hcont hstrict @hagrees hdef C hC
  obtain ⟨h, hd, hb, hres⟩ := assemble_charts ho hK hstrict @hagrees C hC charts hc
  obtain ⟨L, hL, S, hSL, hS, hmark⟩ := triangulate_selected_cells M hK C hC
  change Specs.JointGeometry.GEO13_Complexes.openFaceUnion S = ClosedModel M C at hS
  let j := (Homeomorph.setCongr hS).trans h
  have hj : ∀ p : Specs.JointGeometry.GEO13_Complexes.openFaceUnion S,
      (j p).val = (h ⟨p.val, hS ▸ p.property⟩).val := fun _ => rfl
  refine ⟨L, hL, S, hSL, j, hS, ?_, fun p => hb ⟨p.val, hS ▸ p.property⟩, ?_⟩
  · apply dCongr hd
    intro z
    change (∃ p : Specs.JointGeometry.GEO13_Complexes.openFaceUnion S, z ∘ Sum.inl = p.val ∧
      z ∘ Sum.inr = (j p).val) ↔
        ∃ p : ClosedModel M C, z ∘ Sum.inl = p.val ∧ z ∘ Sum.inr = (h p).val
    exact ⟨fun ⟨p, hp, hq⟩ => ⟨⟨p.val, hS ▸ p.property⟩, hp, hq.trans (hj p)⟩,
      fun ⟨p, hp, hq⟩ => ⟨⟨p.val, hS.symm ▸ p.property⟩, hp, hq⟩⟩
  · intro c hc
    obtain ⟨T, hTS, hT⟩ := hmark c hc
    change Specs.JointGeometry.GEO13_Complexes.openFaceUnion T = openCell M c at hT
    refine ⟨T, hTS, hT, ?_⟩
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hop : p.val ∈ openCell M c := hT ▸ hp
      let p' : closedCell M c := ⟨p.val, PolyhedralStacks.openCell_subset_closedCell M c hop⟩
      have he := hres ⟨c, hc⟩ p'
      change (j p).val = _ at he
      change (j p).val ∈ targetOpenCell g c
      rw [he]
      exact ((charts ⟨c, hc⟩).open_iff p').mpr hop
    · intro hq
      have hqc := (targetOpenCell_mem_closedCell_iff M hstrict @hagrees hq).mpr (Or.inl rfl)
      let p' := (charts ⟨c, hc⟩).map.symm ⟨q, hqc⟩
      have hp' : p'.val ∈ openCell M c :=
        ((charts ⟨c, hc⟩).open_iff p').mp (by
          change ((charts ⟨c, hc⟩).map ((charts ⟨c, hc⟩).map.symm ⟨q, hqc⟩)).val ∈ _
          rw [Homeomorph.apply_symm_apply]
          exact hq)
      let p : Specs.JointGeometry.GEO13_Complexes.openFaceUnion S :=
        ⟨p'.val, hS.symm ▸ mem_selected_closed C hc p'.property⟩
      refine ⟨p, hT.symm ▸ hp', ?_⟩
      exact (hres ⟨c, hc⟩ p').trans
        (congrArg Subtype.val ((charts ⟨c, hc⟩).map.apply_symm_apply ⟨q, hqc⟩))

end JointGeometry.GEO13
