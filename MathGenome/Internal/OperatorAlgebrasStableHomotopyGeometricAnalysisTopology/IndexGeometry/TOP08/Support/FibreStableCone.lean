import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreStableCone
noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP08.FibreStableCone
open ThomFamily FibreEvaluationSpec FibreEvaluationSpec.FibreCone
universe u
variable {X : TopCat.{u}} {D E F G U : Sectioned X} {A : Set X}
set_option maxHeartbeats 1200000
open unitInterval
theorem lift_stage (f : MapRel D E A) : ∃ g, Raises f g := by
  let v : C(I × D.total,E.suspend.total) :=
    ⟨fun p => E.latitude (p.1,f.map p.2),
      E.latitude.continuous.comp (continuous_fst.prodMk (f.map.continuous.comp continuous_snd))⟩
  let w : C(D.suspend.total,E.suspend.total) :=
    ⟨Quot.lift (Sum.elim E.suspend.sec v) (by
      intro _ _ h
      cases h with
      | left z =>
        exact (show E.latitude (0,f.map z) = E.suspend.sec (E.proj (f.map z)) from
          Quot.sound (.left _)).trans (congrArg E.suspend.sec (f.over z))
      | right z =>
        exact (show E.latitude (1,f.map z) = E.suspend.sec (E.proj (f.map z)) from
          Quot.sound (.right _)).trans (congrArg E.suspend.sec (f.over z))
      | axis t x =>
        exact (congrArg (fun a => E.latitude (t,a)) (f.based x)).trans
          (Quot.sound (.axis t x))),
      continuous_quot_lift _ (continuous_sumElim.mpr ⟨E.suspend.sec.continuous,v.continuous⟩)⟩
  refine ⟨⟨w,?_,fun _ => rfl,?_⟩,fun _ _ => rfl⟩
  · intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with x|⟨t,z⟩
      · rfl
      · exact f.over z
  · intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with x|⟨t,z⟩
      · exact fun _ => rfl
      · intro h
        exact (congrArg (fun a => E.latitude (t,a)) (f.vanishes z h)).trans
          (Quot.sound (.axis t _))

theorem track_up {f g : MapRel D E A} {a b : MapRel D.suspend E.suspend A}
    (h : Track f g) (ha : Raises f a) (hb : Raises g b) : Track a b := by
  obtain ⟨H,h₀,h₁,ho,hs,hv⟩ := h
  let v : C(I × I × D.total,E.suspend.total) :=
    ⟨fun p => E.latitude (p.2.1,H (p.1,p.2.2)),
      E.latitude.continuous.comp (continuous_snd.fst.prodMk
        (H.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  let w : C(I × (X ⊕ (I × D.total)),E.suspend.total) :=
    ⟨fun p => p.2.elim E.suspend.sec (fun z => v (p.1,z)),
      ((continuous_sumElim.2 ⟨E.suspend.sec.continuous.comp continuous_snd,v.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,x|z⟩ <;> rfl)⟩
  let K : C(I × D.suspend.total,E.suspend.total) := liftInterval (r := D.SuspRel) w (by
    intro i _ _ r
    cases r with
    | left z =>
      exact (show E.latitude (0,H (i,z)) = E.suspend.sec (E.proj (H (i,z))) from
        Quot.sound (.left _)).trans (congrArg E.suspend.sec (ho i z))
    | right z =>
      exact (show E.latitude (1,H (i,z)) = E.suspend.sec (E.proj (H (i,z))) from
        Quot.sound (.right _)).trans (congrArg E.suspend.sec (ho i z))
    | axis t x =>
      exact (congrArg (fun a => E.latitude (t,a)) (hs i x)).trans (Quot.sound (.axis t x)))
  have endpt (i : I) (u : MapRel D E A) (c : MapRel D.suspend E.suspend A)
      (hu : ∀ z, H (i,z) = u.map z) (hc : Raises u c) (z) : K (i,z) = c.map z := by
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨t,z⟩
      · exact (c.based x).symm
      · exact (congrArg (fun a => E.latitude (t,a)) (hu z)).trans (hc t z).symm
  refine ⟨K,endpt 0 f a h₀ ha,endpt 1 g b h₁ hb,?_,fun _ _ => rfl,?_⟩
  · intro i z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨t,z⟩
      · rfl
      · exact ho i z
  · intro i z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨t,z⟩
      · exact fun _ => rfl
      · intro h
        exact (congrArg (fun a => E.latitude (t,a)) (hv i z h)).trans (Quot.sound (.axis t _))

lemma lat0 (z : D.total) : D.latitude (0,z) = D.suspend.sec (D.proj z) :=
  Quot.sound (.left z)
lemma lat1 (z : D.total) : D.latitude (1,z) = D.suspend.sec (D.proj z) :=
  Quot.sound (.right z)
lemma axis (D : Sectioned X) (t : I) (x : X) :
    D.latitude (t,D.sec x) = D.suspend.sec x := Quot.sound (.axis t x)

lemma extMap {f g : MapRel D E A} (h : ∀ z, f.map z = g.map z) : f = g := by
  cases f
  cases g
  congr
  exact ContinuousMap.ext h

lemma extLat {f g : MapRel D.suspend E A}
    (h : ∀ t z, f.map (D.latitude (t,z)) = g.map (D.latitude (t,z))) : f = g := by
  apply extMap
  intro z
  induction z using Quot.ind with
  | _ z =>
    rcases z with x|⟨t,z⟩
    · exact (f.based x).trans (g.based x).symm
    · exact h t z

def nil (D E : Sectioned X) (A : Set X) : MapRel D E A :=
  ⟨E.sec.comp D.proj,fun _ => E.law _,fun x => congrArg E.sec (D.law x),fun _ _ => rfl⟩

def curve (f : MapRel D.suspend E A) (z : D.total) :
    Path (E.sec (D.proj z)) (E.sec (D.proj z)) where
  toFun t := f.map (D.latitude (t,z))
  continuous_toFun := f.map.continuous.comp
    (D.latitude.continuous.comp (continuous_id.prodMk continuous_const))
  source' := (congrArg f.map (lat0 z)).trans (f.based _)
  target' := (congrArg f.map (lat1 z)).trans (f.based _)

def build (D E : Sectioned X) (A : Set X)
    (p : ∀ z : D.total, Path (E.sec (D.proj z)) (E.sec (D.proj z)))
    (hc : Continuous ↿p) (ho : ∀ z t, E.proj (p z t) = D.proj z)
    (hs : ∀ x t, p (D.sec x) t = E.sec x)
    (hv : ∀ z, D.proj z ∈ A → ∀ t, p z t = E.sec (D.proj z)) :
    MapRel D.suspend E A := by
  let w : C(D.suspend.total,E.total) :=
    ⟨Quot.lift (Sum.elim E.sec (fun z : I × D.total => p z.2 z.1)) (by
      intro _ _ h
      cases h with
      | left z => exact (p z).source
      | right z => exact (p z).target
      | axis t x => exact hs x t),
      continuous_quot_lift _ (continuous_sumElim.mpr ⟨E.sec.continuous,hc.comp continuous_swap⟩)⟩
  refine ⟨w,?_,fun _ => rfl,?_⟩
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨t,z⟩
      · exact E.law x
      · exact ho z t
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨t,z⟩
      · exact fun _ => rfl
      · exact fun h => hv z h t

lemma curve_cont (f : MapRel D.suspend E A) : Continuous ↿(curve f) :=
  f.map.continuous.comp (D.latitude.continuous.comp continuous_swap)

lemma curve_axis (f : MapRel D.suspend E A) (x : X) (t : I) :
    curve f (D.sec x) t = E.sec x := (congrArg f.map (axis D t x)).trans (f.based x)

def reverse (f : MapRel D.suspend E A) : MapRel D.suspend E A :=
  build D E A (fun z => (curve f z).symm)
    ((curve_cont f).comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))
    (fun z t => f.over (D.latitude (σ t,z)))
    (fun x t => curve_axis f x (σ t))
    (fun z hz t => f.vanishes (D.latitude (σ t,z)) hz)

def up (f : MapRel D E A) := (lift_stage f).choose
lemma up_lat (f : MapRel D E A) (t : I) (z : D.total) :
    (up f).map (D.latitude (t,z)) = E.latitude (t,f.map z) :=
  (lift_stage f).choose_spec t z

lemma cyl0 (v : MapRel U D ∅) (z : U.total) :
    cyl v (0,z) = (incl v).map (v.map z) := Quot.sound (.bottom z)
lemma cyl1 (v : MapRel U D ∅) (z : U.total) :
    cyl v (1,z) = (cone v).sec (U.proj z) := Quot.sound (.top z)
lemma cyl_axis (v : MapRel U D ∅) (t : I) (x : X) :
    cyl v (t,U.sec x) = (cone v).sec x := Quot.sound (.axis t x)

variable (v : MapRel U D ∅)

abbrev twice := cone (incl v)
def clip (t : ℝ) : I := Set.projIcc 0 1 zero_le_one t
lemma clip_zero : clip 0 = 0 := Set.projIcc_left _
lemma clip_one : clip 1 = 1 := Set.projIcc_right _
lemma clip_val (t : I) : clip t = t := Set.projIcc_val _ t

def collar (t s : I) (z : U.total) : (twice v).total :=
  if (s : ℝ) ≤ t / 2 then cyl (incl v) (clip (t - 2*s),v.map z)
  else (incl (incl v)).map (cyl v (clip ((s - t/2) * (1+t)),z))

lemma collar_seam (t s : I) (z : U.total) (h : (s : ℝ) = t/2) :
    cyl (incl v) (clip (t - 2*s),v.map z) =
      (incl (incl v)).map (cyl v (clip ((s - t/2) * (1+t)),z)) := by
  rw [h,show (t : ℝ) - 2*(t/2) = 0 by ring,sub_self,zero_mul,clip_zero,cyl0,cyl0]

lemma collar_cont : Continuous (fun p : I × I × U.total => collar v p.1 p.2.1 p.2.2) := by
  have hc : Continuous clip := continuous_projIcc (h := zero_le_one)
  unfold collar
  refine continuous_if_le (by fun_prop) (by fun_prop) ?_ ?_ ?_
  · exact ((cyl (incl v)).continuous.comp
      ((hc.comp (by fun_prop)).prodMk (v.map.continuous.comp continuous_snd.snd))).continuousOn
  · exact ((incl (incl v)).map.continuous.comp ((cyl v).continuous.comp
      ((hc.comp (by fun_prop)).prodMk continuous_snd.snd))).continuousOn
  · exact fun _ h => collar_seam v _ _ _ h

lemma collar_bottom (t : I) (z : U.total) :
    collar v t 0 z = cyl (incl v) (t,v.map z) := by
  unfold collar
  rw [ite_eq_left (show ((0 : I) : ℝ) ≤ t/2 from div_nonneg t.property.1 (by norm_num))]
  simp only [show ((0 : I) : ℝ) = 0 from rfl,mul_zero,sub_zero,clip_val]

lemma collar_top (t : I) (z : U.total) :
    collar v t 1 z = (twice v).sec (U.proj z) := by
  have h : ¬ ((1 : I) : ℝ) ≤ t/2 := by
    simp only [show ((1 : I) : ℝ) = 1 from rfl]
    linarith [t.property.2]
  have e : clip ((((1 : I) : ℝ) - t/2) * (1+t)) = 1 := by
    apply Set.projIcc_of_right_le
    simp only [show ((1 : I) : ℝ) = 1 from rfl]
    nlinarith [t.property.1,t.property.2]
  unfold collar
  rw [ite_eq_right h,e,cyl1]
  rfl

lemma collar_axis (t s : I) (x : X) :
    collar v t s (U.sec x) = (twice v).sec x := by
  unfold collar
  split
  · rw [v.based,cyl_axis]
  · rw [cyl_axis]; rfl

lemma collar_start (s : I) (z : U.total) :
    collar v 0 s z = (incl (incl v)).map (cyl v (s,z)) := by
  unfold collar
  split
  · rename_i h
    rw [collar_seam v _ _ _ (le_antisymm h (by simp [s.property.1]))]
    simp only [show ((0 : I) : ℝ) = 0 from rfl,zero_div,sub_zero,add_zero,mul_one,clip_val]
  · simp only [show ((0 : I) : ℝ) = 0 from rfl,zero_div,sub_zero,add_zero,mul_one,clip_val]

lemma collar_over (t s : I) (z : U.total) :
    (twice v).proj (collar v t s z) = U.proj z := by
  unfold collar
  split
  · exact v.over z
  · rfl

lemma factor : ∃ w : MapRel U.suspend (twice v) ∅,
    Track (incl (incl v)) (comp w (boundary v)) := by
  let c : C(I × I × U.total,(twice v).total) :=
    ⟨fun p => collar v p.1 p.2.1 p.2.2,collar_cont v⟩
  let b := cyl (incl v)
  let raw : C(I × (D.total ⊕ (I × U.total)),(twice v).total) :=
    ⟨fun z => z.2.elim (fun a => b (z.1,a)) (fun a => c (z.1,a)),
      ((continuous_sumElim.2 ⟨b.continuous,c.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,_|_⟩ <;> rfl)⟩
  let H : C(I × (cone v).total,(twice v).total) := liftInterval (r := Rel v) raw (by
    intro t _ _ h
    cases h with
    | bottom z => exact collar_bottom v t z
    | top z => exact (collar_top v t z).trans (cyl_axis (incl v) t _).symm
    | axis i x => exact (collar_axis v t i x).trans (cyl_axis (incl v) t x).symm)
  let P (z : U.total) : Path ((twice v).sec (U.proj z)) ((twice v).sec (U.proj z)) :=
    ⟨⟨fun s => collar v 1 s z,(collar_cont v).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))⟩,
      ((collar_bottom v 1 z).trans (cyl1 (incl v) (v.map z))).trans
        (congrArg (twice v).sec (v.over z)),collar_top v 1 z⟩
  let w := build U (twice v) ∅ P ((collar_cont v).comp
    (continuous_const.prodMk continuous_swap)) (fun z s => collar_over v 1 s z)
    (fun x s => collar_axis v 1 s x) (fun _ h => h.elim)
  refine ⟨w,H,?_,?_,?_,cyl_axis (incl v),fun _ _ h => h.elim⟩
  · intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with z|⟨s,z⟩
      · exact cyl0 (incl v) z
      · exact collar_start v s z
  · intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with z|⟨s,z⟩
      · exact (cyl1 (incl v) z).trans (w.based _).symm
      · rfl
  · intro t z
    induction z using Quot.ind with
    | _ a =>
      rcases a with z|⟨s,z⟩
      · rfl
      · exact collar_over v t s z

lemma null_boundary : Track (comp (up v) (boundary v)) (nil _ _ _) := by
  let b := D.latitude
  let c : C(I × I × U.total,D.suspend.total) :=
    ⟨fun z => D.latitude (max z.1 z.2.1,v.map z.2.2),D.latitude.continuous.comp
      ((continuous_fst.max continuous_snd.fst).prodMk (v.map.continuous.comp continuous_snd.snd))⟩
  let raw : C(I × (D.total ⊕ (I × U.total)),D.suspend.total) :=
    ⟨fun z => z.2.elim (fun a => b (z.1,a)) (fun a => c (z.1,a)),
      ((continuous_sumElim.2 ⟨b.continuous,c.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,_|_⟩ <;> rfl)⟩
  let H : C(I × (cone v).total,D.suspend.total) := liftInterval (r := Rel v) raw (by
    intro t _ _ r
    cases r with
    | bottom z =>
      exact congrArg (fun s => D.latitude (s,v.map z))
        (max_eq_left (show (0 : I) ≤ t from t.property.1))
    | top z =>
      change D.latitude (max t 1,v.map z) = D.latitude (t,D.sec (U.proj z))
      rw [max_eq_right (show t ≤ (1 : I) from t.property.2),lat1,v.over,axis]
    | axis i x =>
      change D.latitude (max t i,v.map (U.sec x)) = D.latitude (t,D.sec x)
      rw [v.based,axis,axis])
  refine ⟨H,?_,?_,?_,axis D,fun _ _ h => h.elim⟩
  · intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with z|⟨s,z⟩
      · exact (lat0 z).trans ((up v).based _).symm
      · exact (congrArg (fun t => D.latitude (t,v.map z))
          (max_eq_right (show (0 : I) ≤ s from s.property.1))).trans (up_lat v s z).symm
  · intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with z|⟨s,z⟩
      · exact lat1 z
      · change D.latitude (max 1 s,v.map z) = D.suspend.sec (U.proj z)
        rw [max_eq_left (show s ≤ (1 : I) from s.property.2),lat1,v.over]
  · intro t z
    induction z using Quot.ind with
    | _ a =>
      rcases a with z|⟨s,z⟩
      · rfl
      · exact v.over z

section
def edge (x : I) := x = 0 ∨ x = 1
def normSq (t : I) : ℝ := (1-(t:ℝ))^2 + (t:ℝ)^2
lemma norm_pos (t : I) : 0 < normSq t := by
  unfold normSq
  nlinarith [sq_nonneg ((t:ℝ)-1/2)]
def rx (t x y : I) : ℝ :=
  ((1-(t:ℝ))*(2*x-1) - (t:ℝ)*(2*y-1)) / normSq t
def ry (t x y : I) : ℝ :=
  ((t:ℝ)*(2*x-1) + (1-(t:ℝ))*(2*y-1)) / normSq t
def fromCenter (u : ℝ) := clip ((u+1)/2)
lemma interior {u : ℝ} (h : ¬edge (fromCenter u)) : -1 < u ∧ u < 1 := by
  constructor
  · by_contra! e
    exact h (.inl (Set.projIcc_of_le_left zero_le_one (by linarith : (u+1)/2 ≤ 0)))
  · by_contra! e
    exact h (.inr (Set.projIcc_of_right_le zero_le_one (by linarith : 1 ≤ (u+1)/2)))

lemma convex (t : I) {x y : ℝ} (hx : -1 < x ∧ x < 1) (hy : -1 < y ∧ y < 1) :
    -1 < (1-(t:ℝ))*x + (t:ℝ)*y ∧ (1-(t:ℝ))*x + (t:ℝ)*y < 1 := by
  have h := sub_nonneg.mpr t.property.2
  rcases eq_or_lt_of_le t.property.1 with e|e
  · rw [← e]; simpa using hx
  constructor
  · nlinarith [mul_lt_mul_of_pos_left hy.1 e,mul_le_mul_of_nonneg_left hx.1.le h]
  · nlinarith [mul_lt_mul_of_pos_left hy.2 e,mul_le_mul_of_nonneg_left hx.2.le h]

lemma edge_rot (t x y : I) (h : edge x ∨ edge y) :
    edge (fromCenter (rx t x y)) ∨ edge (fromCenter (ry t x y)) := by
  by_contra! k
  have hx := interior k.1
  have hy := interior k.2
  have hn := (norm_pos t).ne'
  have u := convex t hx hy
  have w := convex t hy (x := ry t x y) (y := -rx t x y) (by constructor <;> linarith)
  rw [show (1-(t:ℝ))*rx t x y + (t:ℝ)*ry t x y = 2*x-1 by
    unfold rx ry; field_simp; unfold normSq; ring] at u
  rw [show (1-(t:ℝ))*ry t x y + (t:ℝ)*(-rx t x y) = 2*y-1 by
    unfold rx ry; field_simp; unfold normSq; ring] at w
  rcases h with (rfl|rfl)|(rfl|rfl) <;> norm_num at *

lemma rot0 (x y : I) :
    fromCenter (rx 0 x y) = x ∧ fromCenter (ry 0 x y) = y := by
  simp [rx,ry,normSq,fromCenter,clip_val]

lemma rot1 (x y : I) :
    fromCenter (rx 1 x y) = unitInterval.symm y ∧ fromCenter (ry 1 x y) = x := by
  constructor
  · unfold fromCenter
    rw [show (rx 1 x y+1)/2 = (unitInterval.symm y : ℝ) by
      change (rx 1 x y+1)/2 = 1-(y:ℝ)
      norm_num [rx,normSq]; ring,clip_val]
  · unfold fromCenter
    rw [show (ry 1 x y+1)/2 = (x:ℝ) by norm_num [ry,normSq],clip_val]


def liftLat {P : Type} [TopologicalSpace P] [LocallyCompactSpace P]
    (D E : Sectioned X) (f : C(P × I × D.total,E.total))
    (he : ∀ p s z, edge s → f (p,s,z) = E.sec (D.proj z))
    (ha : ∀ p s x, f (p,s,D.sec x) = E.sec x) : C(P × D.suspend.total,E.total) := by
  let raw : C(P × (X ⊕ (I × D.total)),E.total) :=
    ⟨fun z => z.2.elim E.sec (fun a => f (z.1,a)),
      ((continuous_sumElim.2 ⟨E.sec.continuous.comp continuous_snd,f.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,_|_⟩ <;> rfl)⟩
  have h (p : P) : ∀ a b, D.SuspRel a b → raw (p,a) = raw (p,b) := by
    intro a b r
    cases r with
    | left z => exact he p 0 z (.inl rfl)
    | right z => exact he p 1 z (.inr rfl)
    | axis s x => exact ha p s x
  exact ⟨fun z => Quot.lift (fun a => raw (z.1,a)) (h z.1) z.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right raw.continuous⟩

def square (D : Sectioned X) (s t : I) (z : D.total) :=
  D.suspend.latitude (s,D.latitude (t,z))

lemma square_edge (s t : I) (z : D.total) (h : edge s ∨ edge t) :
    square D s t z = D.suspend.suspend.sec (D.proj z) := by
  unfold square
  rcases h with (rfl|rfl)|(rfl|rfl)
  · exact lat0 _
  · exact lat1 _
  · rw [lat0,axis]
  · rw [lat1,axis]

def spin (D : Sectioned X) : C((I × I) × D.suspend.total,D.suspend.suspend.total) := by
  let f : C((I × I) × I × D.total,D.suspend.suspend.total) :=
    ⟨fun z => square D (fromCenter (rx z.1.1 z.1.2 z.2.1))
         (fromCenter (ry z.1.1 z.1.2 z.2.1)) z.2.2,by
      have hc : Continuous fromCenter :=
        (continuous_projIcc (h := zero_le_one)).comp (by fun_prop)
      have hn : Continuous normSq := by unfold normSq; fun_prop
      have hr : ∀ t, normSq t ≠ 0 := fun t => (norm_pos t).ne'
      have cx : Continuous (fun z : (I × I) × I × D.total => rx z.1.1 z.1.2 z.2.1) := by
        unfold rx
        exact Continuous.div (by fun_prop) (hn.comp continuous_fst.fst) (fun z => hr z.1.1)
      have cy : Continuous (fun z : (I × I) × I × D.total => ry z.1.1 z.1.2 z.2.1) := by
        unfold ry
        exact Continuous.div (by fun_prop) (hn.comp continuous_fst.fst) (fun z => hr z.1.1)
      exact D.suspend.latitude.continuous.comp ((hc.comp cx).prodMk
        (D.latitude.continuous.comp ((hc.comp cy).prodMk continuous_snd.snd)))⟩
  refine liftLat D D.suspend.suspend f (fun p s z e => square_edge _ _ z
    (edge_rot p.1 p.2 s (.inr e))) ?_
  intro p s x
  change D.suspend.latitude (_,D.latitude (_,D.sec x)) = _
  rw [axis,axis]

lemma spin_edge (t x : I) (z : D.suspend.total) (e : edge x) :
    spin D ((t,x),z) = D.suspend.suspend.sec (D.suspend.proj z) := by
  induction z using Quot.ind with
  | _ a =>
    rcases a with a|⟨y,z⟩
    · rfl
    · exact square_edge _ _ z (edge_rot t x y (.inl e))

def signed (v : MapRel D E ∅) : C(I × D.suspend.total,(cone v).suspend.total) := by
  let f : C(I × I × D.total,(cone v).suspend.total) :=
    ⟨fun z => (cone v).latitude (unitInterval.symm z.2.1,cyl v (z.1,z.2.2)),
      (cone v).latitude.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_snd.fst).prodMk
        ((cyl v).continuous.comp (continuous_fst.prodMk continuous_snd.snd)))⟩
  refine liftLat D (cone v).suspend f ?_ ?_
  · intro t s z e
    change (cone v).latitude (unitInterval.symm s,cyl v (t,z)) = _
    rcases e with rfl|rfl
    · rw [unitInterval.symm_zero,lat1]; rfl
    · rw [unitInterval.symm_one,lat0]; rfl
  · intro t s x
    change (cone v).latitude (_,cyl v (t,D.sec x)) = _
    rw [cyl_axis,axis]


variable (v : MapRel D E ∅)

def base := reverse (up (incl v))

lemma base_lat (s : I) (z : E.total) :
    (base v).map (E.latitude (s,z)) =
      (cone v).latitude (unitInterval.symm s,(incl v).map z) :=
  up_lat (incl v) _ _

lemma signed0 (z : D.suspend.total) :
    signed v (0,z) = (base v).map ((up v).map z) := by
  induction z using Quot.ind with
  | _ a =>
    rcases a with x|⟨s,z⟩
    · change _ = (base v).map ((up v).map (D.suspend.sec x))
      rw [(up v).based,(base v).based]; rfl
    · change (cone v).latitude (unitInterval.symm s,cyl v (0,z)) =
        (base v).map ((up v).map (D.latitude (s,z)))
      rw [up_lat,base_lat,cyl0]

lemma signed1 (z : D.suspend.total) :
    signed v (1,z) = (cone v).suspend.sec (D.suspend.proj z) := by
  induction z using Quot.ind with
  | _ a =>
    rcases a with x|⟨s,z⟩
    · rfl
    · change (cone v).latitude (unitInterval.symm s,cyl v (1,z)) = _
      rw [cyl1,axis]; rfl

def back : MapRel (cone (up v)) (cone v).suspend ∅ := by
  let g : C((cone (up v)).total,(cone v).suspend.total) :=
    ⟨Quot.lift (Sum.elim (base v).map (signed v)) (by
      intro _ _ r
      cases r with
      | bottom z => exact signed0 v z
      | top z => exact (signed1 v z).trans ((base v).based _).symm
      | axis t x => exact ((base v).based x).symm),
      continuous_quot_lift _ (continuous_sumElim.mpr
        ⟨(base v).map.continuous,(signed v).continuous⟩)⟩
  refine ⟨g,?_,(base v).based,fun _ h => h.elim⟩
  intro z
  induction z using Quot.ind with
  | _ a =>
    rcases a with z|⟨s,z⟩
    · exact (base v).over _
    · induction z using Quot.ind with
      | _ a => cases a <;> rfl


def rotation (D : Sectioned X) : C(I × D.suspend.suspend.total,D.suspend.suspend.total) :=
  liftLat D.suspend D.suspend.suspend
    ⟨fun z => spin D ((z.1,z.2.1),z.2.2), (spin D).continuous.comp
      ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)⟩
    (fun t s z e => spin_edge t s z e) (fun _ _ _ => rfl)

lemma rotates : Track (boundary (up v)) (comp (up (boundary v)) (back v)) := by
  let H := (rotation D).comp
    (ContinuousMap.fst.prodMk ((boundary (up v)).map.comp ContinuousMap.snd))
  refine ⟨H,?_,?_,?_,?_,fun _ _ h => h.elim⟩
  · intro z
    change rotation D (0,(boundary (up v)).map z) = _
    generalize (boundary (up v)).map z = w
    induction w using Quot.ind with
    | _ p =>
      rcases p with x|⟨s,y⟩
      · rfl
      · induction y using Quot.ind with
        | _ p =>
          rcases p with x|⟨t,z⟩
          · exact (axis D.suspend s x).symm
          · change square D (fromCenter (rx 0 s t)) (fromCenter (ry 0 s t)) z = _
            rw [(rot0 s t).1,(rot0 s t).2]; rfl
  · intro z
    induction z using Quot.ind with
    | _ p =>
      rcases p with y|⟨s,y⟩
      · induction y using Quot.ind with
        | _ p =>
          rcases p with x|⟨t,z⟩
          · exact ((comp (up (boundary v)) (back v)).based x).symm
          · change _ = (up (boundary v)).map ((base v).map (E.latitude (t,z)))
            rw [base_lat,up_lat]
            exact (axis D.suspend _ _).symm
      · induction y using Quot.ind with
        | _ p =>
          rcases p with x|⟨t,z⟩
          · exact ((up (boundary v)).based x).symm
          · change square D (fromCenter (rx 1 s t)) (fromCenter (ry 1 s t)) z =
              (up (boundary v)).map ((cone v).latitude (unitInterval.symm t,cyl v (s,z)))
            rw [(rot1 s t).1,(rot1 s t).2,up_lat]; rfl
  · intro t z
    change D.suspend.suspend.proj (rotation D (t,(boundary (up v)).map z)) = _
    rw [← (boundary (up v)).over z]
    generalize (boundary (up v)).map z = w
    induction w using Quot.ind with
    | _ p =>
      rcases p with x|⟨s,y⟩
      · rfl
      · induction y using Quot.ind with
        | _ p => cases p <;> rfl
  · intro t x
    change D.suspend.suspend.sec (E.suspend.proj (E.suspend.sec x)) = _
    rw [E.suspend.law]
end

def collapseTwice (f : MapRel D E ∅) : MapRel (twice f) D.suspend ∅ := by
  let m : C((twice f).total,D.suspend.total) :=
    ⟨Quot.lift (Sum.elim (boundary f).map (fun z => D.suspend.sec (E.proj z.2))) (by
      intro _ _ h
      cases h with
      | bottom z => rfl
      | top z => exact congrArg D.suspend.sec (E.law _).symm
      | axis t x => rfl),
      continuous_quot_lift _ (continuous_sumElim.mpr ⟨(boundary f).map.continuous,
        D.suspend.sec.continuous.comp (E.proj.continuous.comp continuous_snd)⟩)⟩
  refine ⟨m,?_,(boundary f).based,fun _ h => h.elim⟩
  intro z
  induction z using Quot.ind with
  | _ z => rcases z with z|z; exact (boundary f).over z; rfl

/-- Deform the second connecting map across the two cones. -/
lemma double_boundary (f : MapRel D E ∅) :
    Track (boundary (incl f)) (comp (up f) (comp (reverse (ident D.suspend))
      (collapseTwice f))) := by
  let b := E.latitude
  let c : C(I × I × D.total,E.suspend.total) :=
    ⟨fun z => E.latitude (min z.1 (σ z.2.1),f.map z.2.2),E.latitude.continuous.comp
      ((continuous_fst.min (continuous_symm.comp continuous_snd.fst)).prodMk
        (f.map.continuous.comp continuous_snd.snd))⟩
  let raw : C(I × (E.total ⊕ (I × D.total)),E.suspend.total) :=
    ⟨fun z => z.2.elim (fun a => b (z.1,a)) (fun a => c (z.1,a)),
      ((continuous_sumElim.2 ⟨b.continuous,c.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,_|_⟩ <;> rfl)⟩
  let K : C(I × (cone f).total,E.suspend.total) := liftInterval (r := Rel f) raw (by
    intro t _ _ r
    cases r with
    | bottom z =>
      change E.latitude (min t (σ 0),f.map z) = E.latitude (t,f.map z)
      rw [symm_zero,min_eq_left (show t ≤ (1 : I) from t.property.2)]
    | top z =>
      change E.latitude (min t (σ 1),f.map z) = E.latitude (t,E.sec (D.proj z))
      rw [symm_one,min_eq_right (show (0 : I) ≤ t from t.property.1),lat0,f.over,axis]
    | axis s x =>
      change E.latitude (_,f.map (D.sec x)) = E.latitude (t,E.sec x)
      rw [f.based,axis,axis])
  let a : C(I × I × E.total,E.suspend.total) :=
    ⟨fun z => E.latitude (max z.1 z.2.1,z.2.2), E.latitude.continuous.comp
      ((continuous_fst.max continuous_snd.fst).prodMk continuous_snd.snd)⟩
  let raw' : C(I × ((cone f).total ⊕ (I × E.total)),E.suspend.total) :=
    ⟨fun z => z.2.elim (fun y => K (z.1,y)) (fun y => a (z.1,y)),
      ((continuous_sumElim.2 ⟨K.continuous,a.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨t,_|_⟩ <;> rfl)⟩
  let H : C(I × (twice f).total,E.suspend.total) := liftInterval (r := Rel (incl f)) raw' (by
    intro t _ _ r
    cases r with
    | bottom z =>
      exact congrArg (fun s => E.latitude (s,z))
        (max_eq_left (show (0 : I) ≤ t from t.property.1))
    | top z =>
      change E.latitude (max t 1,z) = E.latitude (t,E.sec (E.proj z))
      rw [max_eq_right (show t ≤ (1 : I) from t.property.2),lat1,axis]
    | axis s x => exact (axis E _ x).trans (axis E _ x).symm)
  refine ⟨H,?_,?_,?_,axis E,fun _ _ h => h.elim⟩
  · intro z
    induction z using Quot.ind with
    | _ p =>
      rcases p with y|⟨s,y⟩
      · induction y using Quot.ind with
        | _ p =>
          rcases p with y|⟨s,z⟩
          · exact lat0 y
          · change E.latitude (min 0 (σ s),f.map z) = E.suspend.sec (D.proj z)
            rw [min_eq_left (show (0 : I) ≤ σ s from (σ s).property.1),lat0,f.over]
      · exact congrArg (fun t => E.latitude (t,y)) (max_eq_right (show (0 : I) ≤ s from s.property.1))
  · intro z
    induction z using Quot.ind with
    | _ p =>
      rcases p with y|⟨s,y⟩
      · induction y using Quot.ind with
        | _ p =>
          rcases p with y|⟨s,z⟩
          · exact (lat1 y).trans ((up f).based _).symm
          · change E.latitude (min 1 (σ s),f.map z) = (up f).map (D.latitude (σ s,z))
            rw [min_eq_right (show σ s ≤ (1 : I) from (σ s).property.2),up_lat]
      · change E.latitude (max 1 s,y) = (up f).map (D.suspend.sec (E.proj y))
        rw [max_eq_left (show s ≤ (1 : I) from s.property.2),lat1,(up f).based]
  · intro t z
    induction z using Quot.ind with
    | _ p =>
      rcases p with y|⟨s,y⟩
      · induction y using Quot.ind with
        | _ p =>
          rcases p with y|⟨s,z⟩
          · rfl
          · exact f.over z
      · rfl

section StableMaps
variable (O : Operations.{u}) (L : Cancellation O)

lemma step_eq (f : MapRel D E ∅) (n : ℕ) :
    O.liftMap f (n+1) = up (O.liftMap f n) :=
  extLat fun s z => (O.step f n s z).trans (up_lat _ s z).symm

lemma one_eq (f : MapRel D E ∅) : O.liftMap f 1 = up f := by
  rw [step_eq O f 0,O.start]; rfl

lemma post_cls (f : MapRel D E ∅) (n : ℕ) (g : MapRel (stage F n) (stage D n) ∅) :
    post O F f (cls (D := F) (E := D) n g) =
    cls (D := F) (E := E) n (comp (O.liftMap f n) g) := by
  obtain ⟨a,h,e⟩ := O.formula F (Set.Subset.refl ∅) f n g
  exact h.trans (congrArg (cls (D := F) (E := E) n) (extMap e))

lemma post_comp (F : Sectioned X) (w : MapRel E G ∅) (f : MapRel D E ∅)
    (x : Stable F D ∅) :
    post O F w (post O F f x) = post O F (comp w f) x := by
  have e (n : ℕ) : O.liftMap (comp w f) n = comp (O.liftMap w n) (O.liftMap f n) := by
    induction n with
    | zero => rw [O.start,O.start,O.start]; rfl
    | succ n ih =>
      rw [step_eq,step_eq,step_eq,ih]
      apply extLat
      intro s z
      change _ = (up (O.liftMap w n)).map ((up (O.liftMap f n)).map ((stage D n).latitude (s,z)))
      rw [up_lat,up_lat,up_lat]; rfl
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨n,g⟩
    change post O F w (post O F f (cls (D := F) (E := D) n g)) =
      post O F (comp w f) (cls (D := F) (E := D) n g)
    rw [post_cls,post_cls,post_cls,e]; rfl

lemma post_ident (F : Sectioned X) (x : Stable F D ∅) : post O F (ident D) x = x := by
  have e (n : ℕ) : O.liftMap (ident D) n = ident (stage D n) := by
    induction n with
    | zero => rw [O.start]; rfl
    | succ n ih =>
      rw [step_eq,ih]
      exact extLat (fun s z => up_lat _ s z)
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨n,g⟩
    exact (post_cls O (ident D) n g).trans (by rw [e]; rfl)

lemma post_track (F : Sectioned X) {f g : MapRel D E ∅} (h : Track f g)
    (x : Stable F D ∅) : post O F f x = post O F g x := by
  have ht (n : ℕ) : Track (O.liftMap f n) (O.liftMap g n) := by
    induction n with
    | zero => rw [O.start,O.start]; exact h
    | succ n ih => exact track_up ih (O.step f n) (O.step g n)
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨n,a⟩
    refine (post_cls O f n a).trans (Eq.trans ?_ (post_cls O g n a).symm)
    obtain ⟨H,h₀,h₁,ho,hs,_⟩ := ht n
    apply Quot.sound
    apply Move.track
    refine ⟨H.comp (ContinuousMap.fst.prodMk (a.map.comp ContinuousMap.snd)),
      fun z => h₀ _,fun z => h₁ _,fun t z => (ho t _).trans (a.over z),?_,fun _ _ h => h.elim⟩
    intro t x
    exact (congrArg (fun z => H (t,z)) (a.based x)).trans (hs t x)

lemma post_nil (F : Sectioned X) (x : Stable F D ∅) :
    post O F (nil D E ∅) x = (O.group F E ∅).zero := by
  have e (n : ℕ) : O.liftMap (nil D E ∅) n = nil (stage D n) (stage E n) ∅ := by
    induction n with
    | zero => rw [O.start]; rfl
    | succ n ih =>
      rw [step_eq,ih]
      exact extLat (fun s z => (up_lat _ s z).trans (axis _ _ _))
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨n,g⟩
    refine (post_cls O (nil D E ∅) n g).trans ?_
    rw [e]
    exact (O.law F E ∅).1 n _ (fun z => congrArg (stage E n).sec (g.over z))

lemma rename_up (a : D = F) (b : E = G) (f : MapRel D E ∅) :
    renameMap (congrArg Sectioned.suspend a) (congrArg Sectioned.suspend b) (up f) =
      up (renameMap a b f) := by cases a; cases b; rfl

lemma tail_lift (f : MapRel D E ∅) (n : ℕ) :
    renameMap (tail_eq D n) (tail_eq E n) (O.liftMap (up f) n) = O.liftMap f (n+1) := by
  induction n with
  | zero => rw [O.start,one_eq]; rfl
  | succ n ih =>
    rw [step_eq O (up f),step_eq O f (n+1)]
    exact (rename_up (tail_eq D n) (tail_eq E n) _).trans (congrArg up ih)

lemma rename_comp {V : Sectioned X} (a : D = F) (b : E = G) (c : U = V)
    (f : MapRel E U ∅) (g : MapRel D E ∅) :
    renameMap a c (comp f g) = comp (renameMap b c f) (renameMap a b g) := by
  cases a; cases b; cases c; rfl

lemma natural (F : Sectioned X) (f : MapRel D E ∅) (x : Stable F.suspend D.suspend ∅) :
    L.drop F E ∅ (post O F.suspend (up f) x) = post O F f (L.drop F D ∅ x) := by
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨n,g⟩
    change L.drop F E ∅ (post O F.suspend (up f)
      (cls (D := F.suspend) (E := D.suspend) n g)) =
      post O F f (L.drop F D ∅ (cls (D := F.suspend) (E := D.suspend) n g))
    rw [post_cls,L.formula,L.formula,post_cls,rename_comp (tail_eq F n) (tail_eq D n)
      (tail_eq E n),tail_lift]

def FiniteLift (f : MapRel D E ∅) (a : MapRel F D ∅) : Prop :=
  ∃ g : MapRel F.suspend (cone f) ∅, Track (comp (boundary f) g) (up a)

lemma reindex {V : Sectioned X} (p : F = U) (q : D = G) (r : E = V)
    (f : MapRel D E ∅) (a : MapRel U G ∅) :
    FiniteLift (renameMap q r f) a → FiniteLift f (renameMap p.symm q.symm a) := by
  cases p; cases q; cases r; exact id

lemma drop_up (a : MapRel F D ∅) :
    L.drop F D ∅ (cls (D := F.suspend) (E := D.suspend) 0 (up a)) =
    cls (D := F) (E := D) 0 a := by
  erw [L.formula]
  exact (Quot.sound (Move.raise (D := F) (E := D) (n := 0) (f := a)
    (g := up a) (up_lat a))).symm

lemma descend (F : Sectioned X) (f : MapRel D E ∅) (n : ℕ)
    (a : MapRel (stage F n) (stage D n) ∅)
    (h : FiniteLift (O.liftMap f n) a) :
    ∃ y : Stable F.suspend (cone f) ∅,
      L.drop F D ∅ (post O F.suspend (boundary f) y) = cls (D := F) (E := D) n a := by
  induction n generalizing F D E with
  | zero =>
    rw [O.start] at h
    obtain ⟨g,hg⟩ := h
    refine ⟨cls (D := F.suspend) (E := cone f) 0 g,?_⟩
    erw [post_cls,O.start]
    refine Eq.trans ?_ (drop_up O L a)
    exact congrArg (L.drop F D ∅) (Quot.sound (Move.track hg))
  | succ n ih =>
    rw [← tail_lift] at h
    have h' := reindex (tail_eq F n) (tail_eq D n) (tail_eq E n) _ _ h
    obtain ⟨y,hy⟩ := ih F.suspend (up f) _ h'
    refine ⟨L.drop F.suspend (cone f) ∅ (post O F.suspend.suspend (back f) y),?_⟩
    rw [← natural,post_comp,← post_track O _ (rotates f),hy,L.formula]
    apply congrArg (cls (D := F) (E := D) (n+1))
    exact (show ∀ {P Q R S : Sectioned X} (p : P = Q) (q : R = S) (b : MapRel Q S ∅),
      renameMap p q (renameMap p.symm q.symm b) = b from by
        intro P Q R S p q b; cases p; cases q; rfl) _ _ _

lemma kernel (K : KernelWitness O) (F : Sectioned X) (f : MapRel D E ∅)
    (x : Stable F D ∅) (hx : post O F f x = (O.group F E ∅).zero) :
    ∃ y : Stable F.suspend (cone f) ∅, L.drop F D ∅ (post O F.suspend (boundary f) y) = x := by
  obtain ⟨n,a,g,b,c,rfl,hc,hbc,hb⟩ := (K F D E f x).mp hx
  apply descend O L F f n a
  refine ⟨g,?_⟩
  have h₁ : b = comp (boundary (O.liftMap f n)) g := extMap hb
  have h₂ : c = up a := extLat fun s z => (hc s z).trans (up_lat _ s z).symm
  rwa [← h₁,← h₂]

include L
lemma exact_target (K : KernelWitness O) (F : Sectioned X) (f : MapRel D E ∅)
    (x : Stable F E ∅) :
    post O F (incl f) x = (O.group F (cone f) ∅).zero ↔ ∃ y, post O F f y = x := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := kernel O L K F (incl f) x h
    rw [post_track O _ (double_boundary f),← post_comp,natural] at hy
    exact ⟨_,hy⟩
  · rintro ⟨y,rfl⟩
    have h : Track (comp (incl f) f) (nil D (cone f) ∅) :=
      ⟨cyl f,cyl0 f,cyl1 f,fun _ _ => rfl,cyl_axis f,fun _ _ h => h.elim⟩
    rw [post_comp,post_track O _ h,post_nil]

lemma exact_middle (K : KernelWitness O) (F : Sectioned X) (f : MapRel D E ∅)
    (x : Stable F (cone f) ∅) :
    post O F (boundary f) x = (O.group F D.suspend ∅).zero ↔
      ∃ y, post O F (incl f) y = x := by
  constructor
  · intro h
    apply (exact_target O L K F (incl f) x).mp
    obtain ⟨w,hw⟩ := factor f
    rw [post_track O _ hw,← post_comp,h]
    let := O.group F D.suspend ∅
    let := O.group F (twice f) ∅
    exact (post O F w).map_zero
  · rintro ⟨y,rfl⟩
    rw [post_comp]
    exact post_nil O F y

lemma exact_last (K : KernelWitness O) (F : Sectioned X) (f : MapRel D E ∅)
    (x : Stable F D.suspend ∅) :
    post O F (up f) x = (O.group F E.suspend ∅).zero ↔
      ∃ y, post O F (boundary f) y = x := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := kernel O L K F (up f) x h
    rw [post_track O _ (rotates f),← post_comp,natural] at hy
    exact ⟨_,hy⟩
  · rintro ⟨y,rfl⟩
    rw [post_comp,post_track O _ (null_boundary f),post_nil]
end StableMaps

theorem laws : result.{u} := by
  intro O L K
  constructor
  · intro X D E F f
    rw [one_eq]
    exact ⟨exact_target O L K F f,exact_middle O L K F f,exact_last O L K F f⟩
  · intro X D E F f x
    rw [one_eq]
    exact natural O L F f x
  · exact fun F w f x => post_comp O F w f x
  · exact fun F x => post_ident O F x
  · intro X D E f
    rw [one_eq,one_eq]
    exact ⟨back f,base_lat f,fun _ _ _ => rfl,rotates f⟩

end IndexGeometry.TOP08.FibreStableCone
