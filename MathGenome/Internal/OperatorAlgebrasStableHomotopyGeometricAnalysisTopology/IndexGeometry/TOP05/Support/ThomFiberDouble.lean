import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomFiberDouble
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomFiberControl

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Double
open BottSpaceSpec ThomFunctorSpec Filtration Block UnitDescent Topology
open JointGeometry.Spectra.Specs
open scoped unitInterval Classical
open private mappingCone_isCG from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {B : BU} (M : Realization B) (E : Exhaustion B) (P : Base B) (i : Index)

def space : Base B :=
  ⟨{p : I × P.X // p.1 = 0 ∨ p.1 = 1 ∨ P.f p.2 ∈ E.sets i},
    ⟨fun p => P.f p.val.2,P.f.continuous.comp continuous_subtype_val.snd⟩⟩

def side (t : I) (h : t = 0 ∨ t = 1) : Over P (space E P i) :=
  ⟨⟨fun x => ⟨(t,x),h.imp_right Or.inl⟩,(continuous_const.prodMk continuous_id).subtype_mk _⟩,
    fun _ => rfl⟩

abbrev left := side E P i 0 (.inl rfl)
abbrev right := side E P i 1 (.inr rfl)

def track (t : I) : Over (part E P i) (space E P i) :=
  ⟨⟨fun x => ⟨(t,x.val),.inr (.inr x.property)⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩,fun _ => rfl⟩

def strip : Base B := ⟨I × (part E P i).X,(part E P i).f.comp .snd⟩
def middle : Over (strip E P i) (space E P i) :=
  ⟨⟨fun z => (track E P i z.1).g z.2,
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩,fun _ => rfl⟩
def drop : Over (strip E P i) (part E P i) := ⟨.snd,fun _ => rfl⟩

lemma side_closed (t : I) (h : t = 0 ∨ t = 1) : IsClosedEmbedding (side E P i t h).g := by
  let p : (space E P i).X → P.X := fun z => z.val.2
  have cp : Continuous p := continuous_subtype_val.snd
  refine ⟨IsEmbedding.of_comp (side E P i t h).g.continuous cp IsEmbedding.id,?_⟩
  have e : Set.range (side E P i t h).g = {z | z.val.1 = t} := by
    ext z
    exact ⟨by rintro ⟨_,rfl⟩; rfl,fun hz => ⟨z.val.2,Subtype.ext (Prod.ext hz.symm rfl)⟩⟩
  rw [e]
  exact isClosed_eq continuous_subtype_val.fst continuous_const

lemma middle_closed : IsClosedEmbedding (middle E P i).g := by
  have h := IsEmbedding.id.prodMap (closed E P i).isEmbedding (X := I)
  refine ⟨IsEmbedding.of_comp (middle E P i).g.continuous continuous_subtype_val h,?_⟩
  have e : Set.range (middle E P i).g = {z | P.f z.val.2 ∈ E.sets i} := by
    ext z
    constructor
    · rintro ⟨⟨t,x⟩,rfl⟩
      exact x.property
    · intro hz
      exact ⟨(z.val.1,⟨z.val.2,hz⟩),rfl⟩
  rw [e]
  let := B.tower.cw.hausdorff
  exact (E.compact i).isClosed.preimage (space E P i).f.continuous

lemma agree : M.arrow (Filtration.push E (left E P i) i) = M.arrow (Filtration.push E (right E P i) i) := by
  apply overHomotopy M (u := Filtration.push E (left E P i) i) (v := Filtration.push E (right E P i) i) (H := ⟨⟨fun z => ⟨(track E P i z.1).g z.2,z.2.property⟩,
    ((middle E P i).g.continuous.subtype_mk _)⟩,fun _ => rfl,fun _ => rfl⟩)
  exact fun _ _ => rfl

structure Tube {A X Y : BasedSpace.{0}} (u : BasedMap A X) (l r : BasedMap X Y)
    (c : I → BasedMap A Y) : Prop where
  cover : ∀ y : Y, (∃ x, y = l x) ∨ (∃ x, y = r x) ∨ ∃ t x, y = c t x
  extend : ∀ (Z : BasedSpace.{0}) (f : BasedMap X Z) (k : C(I × A,Z)),
    (∀ x, k (0,x) = f (u x)) → (∀ x, k (1,x) = Z.point) →
    (∀ t, k (t,A.point) = Z.point) →
    ∃ g : BasedMap Y Z, (∀ x, g (l x) = f x) ∧ (∀ x, g (r x) = Z.point) ∧
      ∀ t x, g (c t x) = k (t,x)

variable (n : ℕ) {Z : BasedSpace.{0}} (f : BasedMap (level P M.A n) Z)
  (k : C(I × level (part E P i) M.A n,Z))

def raw : Raw (space E P i) M.A n → Z
  | .inr _ => Z.point
  | .inl z =>
    if h : P.f z.val.1.val.2 ∈ E.sets i then
      k (z.val.1.val.1,ThomFunctorSpec.mk _ _ _ ⟨z.val.1.val.2,h⟩ z.val.2 z.property)
    else if z.val.1.val.1 = 0 then
      f (ThomFunctorSpec.mk _ _ _ z.val.1.val.2 z.val.2 z.property)
    else Z.point

lemma raw_left (h : ∀ x, k (0,x) = f (component M (inc E P i) n x))
    (z : Raw P M.A n) : raw M E P i n f k (rawMap (left E P i) M.A n z) = f (q P M.A n z) := by
  rcases z with ⟨⟨x,y⟩,b⟩|⟨⟩
  · change (if hx : P.f x ∈ E.sets i then
      k (0,ThomFunctorSpec.mk _ _ _ ⟨x,hx⟩ y b) else if (0:I) = 0 then
      f (ThomFunctorSpec.mk _ _ _ x y b) else Z.point) = _
    split
    · next hx =>
        rw [h,(componentActs M (inc E P i) n ⟨x,hx⟩ y b).choose_spec]
        rfl
    rw [ite_eq_left rfl]
    rfl
  · exact f.point_eq.symm

lemma raw_right (h : ∀ x, k (1,x) = Z.point) (z : Raw P M.A n) :
    raw M E P i n f k (rawMap (right E P i) M.A n z) = Z.point := by
  rcases z with ⟨⟨x,y⟩,b⟩|⟨⟩
  · change (if hx : P.f x ∈ E.sets i then
      k (1,ThomFunctorSpec.mk _ _ _ ⟨x,hx⟩ y b) else if (1:I) = 0 then
      f (ThomFunctorSpec.mk _ _ _ x y b) else Z.point) = _
    split
    · exact h _
    exact ite_eq_right one_ne_zero
  · rfl

def time : Raw (strip E P i) M.A n → I := Sum.elim (fun z => z.val.1.1) (fun _ => 0)

lemma raw_middle (h : ∀ t, k (t,(level (part E P i) M.A n).point) = Z.point)
    (z : Raw (strip E P i) M.A n) :
    raw M E P i n f k (rawMap (middle E P i) M.A n z) =
    k (time M E P i n z,q _ _ _ (rawMap (drop E P i) M.A n z)) := by
  rcases z with ⟨⟨⟨t,x⟩,y⟩,b⟩|⟨⟩
  · change (if hx : P.f x.val ∈ E.sets i then
      k (t,ThomFunctorSpec.mk _ _ _ ⟨x.val,hx⟩ y b) else if t = 0 then
      f (ThomFunctorSpec.mk _ _ _ x.val y b) else Z.point) = _
    rw [dite_eq_left (show P.f x.val ∈ E.sets i from x.property)]
    rfl
  · exact (h 0).symm

lemma raw_cover (z : Raw (space E P i) M.A n) :
    (∃ x, z = rawMap (left E P i) M.A n x) ∨
    (∃ x, z = rawMap (right E P i) M.A n x) ∨
    ∃ x, z = rawMap (middle E P i) M.A n x := by
  rcases z with ⟨⟨⟨⟨t,x⟩,h⟩,y⟩,b⟩|⟨⟩
  · change t = 0 ∨ t = 1 ∨ P.f x ∈ E.sets i at h
    rcases h with rfl|rfl|hx
    · exact .inl ⟨.inl ⟨(x,y),b⟩,rfl⟩
    · exact .inr (.inl ⟨.inl ⟨(x,y),b⟩,rfl⟩)
    · exact .inr (.inr ⟨.inl ⟨((t,⟨x,hx⟩),y),b⟩,rfl⟩)
  · exact .inl ⟨.inr (),rfl⟩
lemma continuous_cover {A C D Y T : Type} [TopologicalSpace A] [TopologicalSpace C]
    [TopologicalSpace D] [TopologicalSpace Y] [TopologicalSpace T]
    {a : A → Y} {c : C → Y} {d : D → Y} (ha : IsClosedEmbedding a)
    (hc : IsClosedEmbedding c) (hd : IsClosedEmbedding d)
    (cov : ∀ y, (∃ x, y = a x) ∨ (∃ x, y = c x) ∨ ∃ x, y = d x)
    {g : Y → T} (p : Continuous (g ∘ a)) (q : Continuous (g ∘ c)) (r : Continuous (g ∘ d)) :
    Continuous g := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  have e : g ⁻¹' s = a '' ((g ∘ a) ⁻¹' s) ∪ c '' ((g ∘ c) ⁻¹' s) ∪ d '' ((g ∘ d) ⁻¹' s) := by
    ext y
    constructor
    · intro hy
      rcases cov y with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
      · exact .inl (.inl ⟨x,hy,rfl⟩)
      · exact .inl (.inr ⟨x,hy,rfl⟩)
      · exact .inr ⟨x,hy,rfl⟩
    · rintro ((⟨x,h,rfl⟩|⟨x,h,rfl⟩)|⟨x,h,rfl⟩) <;> exact h
  rw [e]
  exact ((ha.isClosedMap _ (hs.preimage p)).union (hc.isClosedMap _ (hs.preimage q))).union
    (hd.isClosedMap _ (hs.preimage r))

variable (h₀ : ∀ x, k (0,x) = f (component M (inc E P i) n x))
    (h₁ : ∀ x, k (1,x) = Z.point) (hp : ∀ t, k (t,(level (part E P i) M.A n).point) = Z.point)

include h₀ h₁ hp in
lemma raw_cont : Continuous (show KSpace (Raw (space E P i) M.A n) → Z from raw M E P i n f k) := by
  refine continuous_cover (closedK (closedRaw _ M.A n (side_closed E P i 0 (.inl rfl))))
    (closedK (closedRaw _ M.A n (side_closed E P i 1 (.inr rfl))))
    (closedK (closedRaw _ M.A n (middle_closed E P i))) (raw_cover M E P i n) ?_ ?_ ?_
  · exact (f.hom.continuous.comp (show Continuous (q P M.A n) from continuous_quot_mk)).congr
      fun x => (raw_left M E P i n f k h₀ x).symm
  · exact (continuous_const (y := Z.point)).congr fun x => (raw_right M E P i n f k h₁ x).symm
  · have ct : Continuous (time M E P i n) :=
      continuous_sum_dom.mpr ⟨continuous_subtype_val.fst.fst,continuous_const⟩
    have cq : Continuous (q (strip E P i) M.A n) := continuous_quot_mk
    refine (k.continuous.comp ((ct.comp ThomFunctor.forget).prodMk
      ((component M (drop E P i) n).hom.continuous.comp cq))).congr ?_
    intro x
    exact (congrArg (fun a => k (time M E P i n x,a))
      (acts_raw (componentActs M (drop E P i) n) x)).trans (raw_middle M E P i n f k hp x).symm

include hp in
lemma raw_pt (z : Raw (space E P i) M.A n) (hz : infinity _ _ _ z) :
    raw M E P i n f k z = Z.point := by
  rcases z with ⟨⟨x,y⟩,b⟩|⟨⟩
  · simp only [raw]
    split
    · next h =>
        have e := q_pt (P := part E P i) (A := M.A) (r := n)
          (z := .inl ⟨(⟨x.val.2,h⟩,y),b⟩) hz
        exact (congrArg (fun a => k (x.val.1,a)) e).trans (hp _)
    split
    · exact (congrArg f (q_pt (P := P) (A := M.A) (r := n)
        (z := .inl ⟨(x.val.2,y),b⟩) hz)).trans f.point_eq
    · rfl
  · rfl

theorem levelTube : Tube (component M (inc E P i) n)
    (component M (left E P i) n) (component M (right E P i) n)
    (fun t => component M (track E P i t) n) := by
  constructor
  · intro y
    rcases levelCases y with rfl|⟨⟨⟨t,x⟩,h⟩,z,b,rfl⟩
    · exact .inl ⟨_,(BasedMap.point_eq _).symm⟩
    change t = 0 ∨ t = 1 ∨ P.f x ∈ E.sets i at h
    rcases h with rfl|rfl|hx
    · exact .inl ⟨ThomFunctorSpec.mk P M.A n x z b,
        (componentActs M (left E P i) n x z b).choose_spec.symm⟩
    · exact .inr (.inl ⟨ThomFunctorSpec.mk P M.A n x z b,
        (componentActs M (right E P i) n x z b).choose_spec.symm⟩)
    · exact .inr (.inr ⟨t,ThomFunctorSpec.mk _ _ _ ⟨x,hx⟩ z b,
        (componentActs M (track E P i t) n ⟨x,hx⟩ z b).choose_spec.symm⟩)
  · intro Z f k h₀ h₁ hp
    let g : BasedMap (level (space E P i) M.A n) Z :=
      ⟨⟨Quot.lift (raw M E P i n f k) (fun a b h =>
        (raw_pt M E P i n f k hp a h.1).trans (raw_pt M E P i n f k hp b h.2).symm),
        (show IsQuotientMap (q (space E P i) M.A n) from isQuotientMap_quot_mk).continuous_iff.mpr
          (raw_cont M E P i n f k h₀ h₁ hp)⟩,rfl⟩
    refine ⟨g,?_,?_,?_⟩
    · intro x
      refine Quot.inductionOn x fun z => ?_
      exact (congrArg g (acts_raw (componentActs M (left E P i) n) z)).trans
        (raw_left M E P i n f k h₀ z)
    · intro x
      refine Quot.inductionOn x fun z => ?_
      exact (congrArg g (acts_raw (componentActs M (right E P i) n) z)).trans
        (raw_right M E P i n f k h₁ z)
    · intro t x
      rcases levelCases x with rfl|⟨x,y,b,rfl⟩
      · rw [BasedMap.point_eq,BasedMap.point_eq,hp]
      rw [(componentActs M (track E P i t) n x y b).choose_spec]
      exact raw_middle M E P i n f k hp (.inl ⟨((t,x),y),b⟩)

section
variable {A X Y : BasedSpace.{0}} {u : BasedMap A X} {l r : BasedMap X Y}
    {c : I → BasedMap A Y}

theorem Tube.transfer {A' X' Y' : BasedSpace.{0}} {u' : BasedMap A' X'}
    {l' r' : BasedMap X' Y'} {c' : I → BasedMap A' Y'}
    (h : Tube u l r c) (ea : A' = A) (ex : X' = X) (ey : Y' = Y)
    (hu : HEq u' u) (hl : HEq l' l) (hr : HEq r' r) (hc : ∀ t, HEq (c' t) (c t)) :
    Tube u' l' r' c' := by
  subst A' X' Y'
  rwa [eq_of_heq hu,eq_of_heq hl,eq_of_heq hr,show c' = c from funext fun t => eq_of_heq (hc t)]

theorem Tube.suspend (h : Tube u l r c) :
    Tube (suspMap u) (suspMap l) (suspMap r) (fun t => suspMap (c t)) := by
  constructor
  · intro z
    refine Quot.inductionOn z ?_
    rintro ⟨s,y⟩
    rcases h.cover y with ⟨x,rfl⟩|⟨x,rfl⟩|⟨t,x,rfl⟩
    · exact .inl ⟨suspMk _ s x,rfl⟩
    · exact .inr (.inl ⟨suspMk _ s x,rfl⟩)
    · exact .inr (.inr ⟨t,suspMk _ s x,rfl⟩)
  · intro Z f k h₀ h₁ hp
    let T := based C(I,Z) (ContinuousMap.const _ Z.point)
    let b : BasedMap X T :=
      ⟨(⟨fun p => f (suspMk _ p.2 p.1),f.hom.continuous.comp
        ((continuous_suspMk _).comp continuous_swap)⟩ : C(X × I,Z)).curry,by
          apply ContinuousMap.ext
          intro s
          change f (suspMk _ s X.point) = Z.point
          rw [suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq]⟩
    let d : C(I × A,T) :=
      (⟨fun p => k (p.1.1,suspMk _ p.2 p.1.2),k.continuous.comp
        (continuous_fst.fst.prodMk ((continuous_suspMk _).comp
          (continuous_snd.prodMk continuous_fst.snd)))⟩ : C((I × A) × I,Z)).curry
    obtain ⟨g,gl,gr,gc⟩ := h.extend T b d
      (fun x => ContinuousMap.ext fun s => h₀ (suspMk _ s x))
      (fun x => ContinuousMap.ext fun s => h₁ (suspMk _ s x))
      (fun t => ContinuousMap.ext fun s => by
        change k (t,suspMk A s A.point) = Z.point
        rw [suspMk_eq_point (.inr (.inr rfl)),hp])
    let a : C(I × Y,Z) := (ContinuousMap.uncurry (show C(Y,C(I,Z)) from g.hom)).comp
      ⟨Prod.swap,continuous_swap⟩
    let ev (s : I) (p : T) := (show C(I,Z) from p) s
    have el (s x) : a (s,l x) = f (suspMk _ s x) := congrArg (ev s) (gl x)
    have er (s x) : a (s,r x) = Z.point := congrArg (ev s) (gr x)
    have ec (s t x) : a (s,c t x) = k (t,suspMk _ s x) := congrArg (ev s) (gc t x)
    have ha (p : I × Y) (e : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = Y.point) : a p = Z.point := by
      obtain ⟨s,y⟩ := p
      change s = 0 ∨ s = 1 ∨ y = Y.point at e
      by_cases b : y = Y.point
      · subst y
        exact congrArg (ev s) g.point_eq
      have hs : s = 0 ∨ s = 1 := e.imp_right fun v => v.resolve_right b
      rcases h.cover y with ⟨x,rfl⟩|⟨x,rfl⟩|⟨t,x,rfl⟩
      · rw [el,suspMk_eq_point (hs.imp_right Or.inl),BasedMap.point_eq]
      · exact er _ _
      · rw [ec,suspMk_eq_point (hs.imp_right Or.inl),hp]
    exact ⟨suspDesc a ha,fun x => Quot.inductionOn x fun p => el p.1 p.2,
      fun x => Quot.inductionOn x fun p => er p.1 p.2,
      fun t x => Quot.inductionOn x fun p => ec p.1 t p.2⟩
end

theorem tubes : Tube ((M.map (inc E P i)).hom.level n)
    ((M.map (left E P i)).hom.level n) ((M.map (right E P i)).hom.level n)
    (fun t => (M.map (track E P i t)).hom.level n) := by
  obtain ⟨m,hm⟩ : ∃ m, n = 2*m ∨ n = 2*m+1 := ⟨n/2,by omega⟩
  rcases hm with rfl|rfl
  · exact (levelTube M E P i m).transfer ((M.obj _).stages m).1 ((M.obj _).stages m).1
      ((M.obj _).stages m).1 (M.formula _ m).choose_spec.1 (M.formula _ m).choose_spec.1
      (M.formula _ m).choose_spec.1 (fun t => (M.formula (track E P i t) m).choose_spec.1)
  · exact (levelTube M E P i m).suspend.transfer ((M.obj _).stages m).2.1 ((M.obj _).stages m).2.1
      ((M.obj _).stages m).2.1 (M.formula _ m).choose_spec.2.1 (M.formula _ m).choose_spec.2.1
      (M.formula _ m).choose_spec.2.1 (fun t => (M.formula (track E P i t) m).choose_spec.2.1)

section
variable {A X Y : ConvenientSpectrum.{0}} (u : A ⟶ X) (l r : X ⟶ Y) (c : I → (A ⟶ Y))
    (h : ∀ n, Tube (u.hom.level n) (l.hom.level n) (r.hom.level n)
      (fun t => (c t).hom.level n))

include h in
theorem coneMap :
    ∃ (g : Y ⟶ convenientMappingCofiber u) (d : X ⟶ A),
      l ≫ g = convenientCofiberInclusion u ∧ r ≫ g = d ≫ u ≫ convenientCofiberInclusion u := by
  have ex (n : ℕ) := (h n).extend _ (coneInclusion _) (coneCylinder (u.hom.level n))
    (coneCylinder_zero _) (coneCylinder_one _) (coneCylinder_point _)
  choose a ha hb hc using ex
  let b : Y.obj ⟶ mappingCofiber u.hom := ⟨a,by
    intro n s y
    rcases (h n).cover y with ⟨x,rfl⟩|⟨x,rfl⟩|⟨t,x,rfl⟩
    · erw [← l.hom.commute,ha,ha]
      rfl
    · erw [← r.hom.commute,hb,hb]
      exact ((congrArg ((mappingCofiber u.hom).structureMap n)
        (suspMk_eq_point (X := (mappingCofiber u.hom).stage n) (t := s)
          (.inr (.inr rfl)))).trans (BasedMap.point_eq _)).symm
    · erw [← (c t).hom.commute,hc,hc]
      rfl⟩
  let d : X ⟶ A := ⟨⟨fun _ => BasedMap.const _ _,by
    intro n s x
    change _ = A.obj.structureMap n (suspMk _ s (A.obj.stage n).point)
    rw [suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq]
    rfl⟩⟩
  have el : l.hom ≫ b = cofiberInclusion u.hom := SpectrumMap.ext fun n x => ha n x
  have er : r.hom ≫ b = d.hom ≫ u.hom ≫ cofiberInclusion u.hom := by
    apply SpectrumMap.ext
    intro n x
    exact (hb n x).trans ((congrArg (coneInclusion (u.hom.level n))
      (u.hom.level n).point_eq).trans (BasedMap.point_eq _)).symm
  let ρ := spectrumReflectionMap (mappingCofiber u.hom)
    (fun n => mappingCone_isCG (u.hom.level n) ((A.property n).1) ((X.property n).1))
  refine ⟨⟨b ≫ ρ⟩,d,?_,?_⟩
  · apply ObjectProperty.hom_ext
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ρ) el)
  · apply ObjectProperty.hom_ext
    change r.hom ≫ b ≫ ρ = d.hom ≫ u.hom ≫ cofiberInclusion u.hom ≫ ρ
    rw [← Category.assoc,er,Category.assoc,Category.assoc]

include h in
theorem extendMap [p : Preadditive H] (Z : H) (w : L.obj X ⟶ Z) (hw : L.map u ≫ w = 0) :
    ∃ t : L.obj Y ⟶ Z, L.map l ≫ t = w ∧ L.map r ≫ t = 0 := by
  obtain ⟨g,d,hl,hr⟩ := coneMap u l r c h
  obtain ⟨v,hv⟩ := ((Triangles.exactness p u).1 Z).1 w |>.mp hw
  change L.map (convenientCofiberInclusion u) ≫ v = w at hv
  refine ⟨L.map g ≫ v,?_,?_⟩
  · rw [← Category.assoc,← L.map_comp,hl,hv]
  · rw [← Category.assoc,← L.map_comp,hr,L.map_comp,L.map_comp,Category.assoc,
      Category.assoc,hv,hw,Limits.comp_zero]
end

variable (j : Index)

def reorder : Over (part E (space E P i) j) (space E (part E P j) i) :=
  ⟨⟨fun x => ⟨(x.val.val.1,⟨x.val.val.2,x.property⟩),x.val.property⟩,by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_subtype_val).fst.prodMk
      ((continuous_subtype_val.comp continuous_subtype_val).snd.subtype_mk _)⟩,fun _ => rfl⟩

def flatten : Over (part E (part E P j) i) (part E P i) :=
  ⟨⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩,fun _ => rfl⟩

def project (h : i ≤ j) : Over (part E (space E P i) i) (part E P j) :=
  ⟨⟨fun x => ⟨x.val.val.2,E.mono h x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).snd.subtype_mk _⟩,fun _ => rfl⟩

theorem slide (h : i ≤ j) :
    M.arrow ((grow E (space E P i) h).thenMap (reorder E P i j)) =
    M.arrow ((project E P i j h).thenMap (right E (part E P j) i)) := by
  refine overHomotopy M ⟨⟨fun z =>
    ⟨(max z.1 z.2.val.val.1,(project E P i j h).g z.2),.inr (.inr z.2.property)⟩,?_⟩,?_,?_⟩
    (fun _ _ => rfl)
  · apply Continuous.subtype_mk
    exact (continuous_fst.max
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).fst).prodMk
        ((project E P i j h).g.continuous.comp continuous_snd)
  · intro x
    exact Subtype.ext (Prod.ext (max_eq_right x.val.val.1.property.1) rfl)
  · intro x
    exact Subtype.ext (Prod.ext (max_eq_left x.val.val.1.property.2) rfl)

theorem separate {B : BU} (M : Realization B) (_ : M.Invariance) (E : Exhaustion B)
    [Preadditive H] (P : Base B) (i : Index) :
    ∃ (Q : Base B) (u v : Over P Q),
      M.arrow (Filtration.push E u i) = M.arrow (Filtration.push E v i) ∧
      ∀ (j : Index) (h : i ≤ j) (Z : H) (w : M.T (part E P j) ⟶ Z),
        M.arrow (grow E P h) ≫ w = 0 →
        ∃ t : M.T (part E Q j) ⟶ Z,
          M.arrow (Filtration.push E u j) ≫ t = w ∧
          M.arrow (Filtration.push E v j) ≫ t = 0 ∧
          M.arrow (grow E Q h) ≫ t = 0 := by
  refine ⟨space E P i,left E P i,right E P i,agree M E P i,?_⟩
  intro j h Z w hw
  have hz : M.arrow (inc E (part E P j) i) ≫ w = 0 := by
    rw [show inc E (part E P j) i = (flatten E P i j).thenMap (grow E P h)
      from overExt (fun _ => rfl),arrowThen,Category.assoc,hw,Limits.comp_zero]
  obtain ⟨s,hs,ht⟩ := extendMap (M.map (inc E (part E P j) i))
    (M.map (left E (part E P j) i)) (M.map (right E (part E P j) i))
    (fun t => M.map (track E (part E P j) i t)) (tubes M E (part E P j) i) Z w hz
  change M.arrow (right E (part E P j) i) ≫ s = 0 at ht
  refine ⟨M.arrow (reorder E P i j) ≫ s,?_,?_,?_⟩
  · rw [← Category.assoc,← arrowThen,
      show (Filtration.push E (left E P i) j).thenMap (reorder E P i j) =
        left E (part E P j) i from overExt (fun _ => rfl)]
    exact hs
  · rw [← Category.assoc,← arrowThen,
      show (Filtration.push E (right E P i) j).thenMap (reorder E P i j) =
        right E (part E P j) i from overExt (fun _ => rfl)]
    exact ht
  · rw [← Category.assoc,← arrowThen,slide,arrowThen,Category.assoc,ht,Limits.comp_zero]

end IndexGeometry.TOP05.ThomFunctor.Exterior.RightSpan.Sequence.Realized.Double
