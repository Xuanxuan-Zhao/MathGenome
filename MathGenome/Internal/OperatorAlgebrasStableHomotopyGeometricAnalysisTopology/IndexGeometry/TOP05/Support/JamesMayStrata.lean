import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesMayStrata
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesMayGeometry

noncomputable section
open Set Topology KTheoryFoundations.QuasifibrationExcisionSpec
open scoped unitInterval
namespace IndexGeometry.TOP05.JamesApproximation.May
open Layout Whisker StrataSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
namespace Strata

def start (s : Span) : ℝ := (horizontal.lo s).val
def stop (s : Span) : ℝ := (horizontal.hi s).val

lemma ends_eq {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    start (ends a b ha hab hb) = a ∧ stop (ends a b ha hab hb) = b := by
  let x : Ioo (0:I) 1 := ⟨⟨a,ha.le,(hab.trans hb).le⟩,ha,hab.trans hb⟩
  let y : Ioo (0:I) 1 := ⟨⟨b,(ha.trans hab).le,hb.le⟩,ha.trans hab,hb⟩
  have hl : low (ends a b ha hab hb) = interiorLine.symm x := by
    change (interiorLine.symm x + interiorLine.symm y)/2 -
      (interiorLine.symm y - interiorLine.symm x)/2 = _
    ring
  have hh : high (ends a b ha hab hb) = interiorLine.symm y := by
    change (interiorLine.symm x + interiorLine.symm y)/2 +
      (interiorLine.symm y - interiorLine.symm x)/2 = _
    ring
  change (interiorLine (low _)).val.val = _ ∧ (interiorLine (high _)).val.val = _
  rw [hl,hh,OrderIso.apply_symm_apply,OrderIso.apply_symm_apply]
  exact ⟨rfl,rfl⟩

lemma span_ext {s d : Span} (h : start s = start d) (k : stop s = stop d) : s = d := by
  have a : low s = low d := line_mono.injective (Subtype.ext h)
  have b : high s = high d := line_mono.injective (Subtype.ext k)
  unfold low at a
  unfold high at b
  exact Prod.ext (by linarith) (Subtype.ext (by linarith))

def mix (t : I) (a b : ℝ) := (1-t.val)*a + t.val*b
lemma mix_lt (t : I) {a b c d : ℝ} (h : a < c) (k : b < d) :
    mix t a b < mix t c d := by
  unfold mix
  rcases t.property.1.eq_or_lt with e|e
  · rw [← e]; simpa using h
  nlinarith [mul_lt_mul_of_pos_left k e,mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr t.property.2)]

def bend (t : I) (s d : Span) : Span :=
  ends (mix t (start s) (start d)) (mix t (stop s) (stop d))
    (by simpa [mix] using mix_lt t (a := 0) (b := 0) (c := start s) (d := start d) (interiorLine (low s)).property.1 (interiorLine (low d)).property.1)
    (mix_lt t (show start s < stop s from horizontal.width s) (show start d < stop d from horizontal.width d))
    (by simpa [mix] using mix_lt t (a := stop s) (b := stop d) (c := 1) (d := 1) (interiorLine (high s)).property.2 (interiorLine (high d)).property.2)

lemma bend_eq (t : I) (s d : Span) :
    start (bend t s d) = mix t (start s) (start d) ∧
    stop (bend t s d) = mix t (stop s) (stop d) := ends_eq _ _ _

lemma bend_sep (t : I) {s d u v : Span} (h : horizontal.hi s ≤ horizontal.lo u)
    (k : horizontal.hi d ≤ horizontal.lo v) :
    horizontal.hi (bend t s d) ≤ horizontal.lo (bend t u v) := by
  change stop _ ≤ start _
  rw [(bend_eq ..).2,(bend_eq ..).1]
  exact add_le_add (mul_le_mul_of_nonneg_left (show stop s ≤ start u from h)
    (sub_nonneg.mpr t.property.2)) (mul_le_mul_of_nonneg_left (show stop d ≤ start v from k) t.property.1)

lemma ends_cont {A : Type} [TopologicalSpace A] {a b : A → ℝ}
    (ha : Continuous a) (hb : Continuous b) (p : ∀ x, 0 < a x)
    (q : ∀ x, a x < b x) (s : ∀ x, b x < 1) :
    Continuous fun x => ends _ _ (p x) (q x) (s x) := by
  unfold ends
  have hc := interiorLine.symm.toHomeomorph.continuous
  apply Continuous.prodMk
  · exact ((hc.comp ((ha.subtype_mk _).subtype_mk _)).add
      (hc.comp ((hb.subtype_mk _).subtype_mk _))).div_const _
  · exact (((hc.comp ((hb.subtype_mk _).subtype_mk _)).sub
      (hc.comp ((ha.subtype_mk _).subtype_mk _))).div_const _).subtype_mk _

lemma left_cont : Continuous leftSpan := by
  unfold leftSpan
  apply ends_cont <;> fun_prop

lemma bend_cont : Continuous fun z : I × Span × Span => bend z.1 z.2.1 z.2.2 := by
  unfold bend
  apply ends_cont <;> simp only [mix,start,stop] <;> fun_prop


variable {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B] {L : Layout Z}
  {r n : ℕ}

structure Axis (L : Layout Z) where
  axis : C(Z,Span)
  put : C(Z × Span,Z)
  self : ∀ z, put (z,axis z) = z
  lo : ∀ z, L.lo z = horizontal.lo (axis z)
  hi : ∀ z, L.hi z = horizontal.hi (axis z)
  get : ∀ z s, axis (put (z,s)) = s
  apart : ∀ z w s d, L.apart z w → L.apart (put (z,s)) (put (w,d))

def ax1 : Axis horizontal :=
  ⟨.id _,.snd,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ _ _ h => h⟩
def ax2 : Axis plane :=
  ⟨.fst,⟨fun z => (z.2,z.1.2),continuous_snd.prodMk continuous_fst.snd⟩,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ _ _ h => h⟩

namespace Axis
variable (A : Axis L)

def dest (b : Bool) (s : Span) := if b then rightSpan else leftSpan s
def shift (t : I) (b : Bool) (z : Z) := A.put (z,bend t (dest b (A.axis z)) (A.axis z))
def finalPos (b : Bool) (z : Z) := A.put (z,dest b (A.axis z))

lemma shift_cont (b : Bool) : Continuous fun z : I × Z => A.shift z.1 b z.2 := by
  have h : Continuous (dest b) := by cases b; exact left_cont; exact continuous_const
  have g := A.axis.continuous.comp (continuous_snd (X := I) (Y := Z))
  have k : Continuous (fun z : I × Z => bend z.1 (dest b (A.axis z.2)) (A.axis z.2)) :=
    bend_cont.comp (f := fun z : I × Z => (z.1,dest b (A.axis z.2),A.axis z.2))
      (continuous_fst.prodMk ((h.comp g).prodMk g))
  exact A.put.continuous.comp (f := fun z : I × Z => (z.2,bend z.1 (dest b (A.axis z.2)) (A.axis z.2))) (continuous_snd.prodMk k)

@[simp] lemma shift_zero (b : Bool) (z : Z) : A.shift 0 b z = A.finalPos b z := by
  unfold shift finalPos
  congr 2
  apply span_ext <;> simp [mix,(bend_eq ..).1,(bend_eq ..).2]

@[simp] lemma shift_one (b : Bool) (z : Z) : A.shift 1 b z = z := by
  unfold shift
  rw [show bend 1 (dest b (A.axis z)) (A.axis z) = A.axis z from
    span_ext (by simp [(bend_eq ..).1,mix]) (by simp [(bend_eq ..).2,mix]), A.self]

lemma left_eq (s : Span) :
    start (leftSpan s) = start s / 2 ∧ stop (leftSpan s) = stop s / 2 := ends_eq _ _ _

lemma right_eq : start rightSpan = 5/8 ∧ stop rightSpan = 7/8 := ends_eq _ _ _

lemma dest_sep (b : Bool) (x y : Span) (h : stop x ≤ start y) :
    stop (leftSpan x) ≤ start (dest b y) := by
  rw [(left_eq _).2]
  cases b
  · change _ ≤ start (leftSpan y)
    rw [(left_eq _).1]
    exact div_le_div_of_nonneg_right (show stop x ≤ start y from h) (by norm_num)
  · change _ ≤ start rightSpan
    rw [right_eq.1]
    have this : stop x ≤ 1 := (horizontal.hi x).property.2
    exact (div_le_div_of_nonneg_right this (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

lemma shift_le (t : I) (b : Bool) {x y : Z} (h : L.hi x ≤ L.lo y) :
    L.hi (A.shift t false x) ≤ L.lo (A.shift t b y) := by
  rw [A.hi,A.lo] at h ⊢
  unfold shift
  rw [A.get,A.get]
  exact bend_sep t (d := A.axis x) (v := A.axis y)
    (s := dest false (A.axis x)) (u := dest b (A.axis y))
    (dest_sep b (A.axis x) (A.axis y) h) h

def move (t : I) (b : Bool) : Particle Z (Sph r) → Particle Z (Sph r) :=
  Prod.map (A.shift t b) id

lemma compatible (t : I) {x y : Particle Z (Sph r)} {b c : Bool}
    (hx : x.2.2 = 1 → b = false) (hy : y.2.2 = 1 → c = false)
    (h : L.allowed x y) : L.allowed (A.move t b x) (A.move t c y) := by
  rcases h with h|h|h
  · exact Or.inl (A.apart _ _ _ _ h)
  · rw [hx h.2]
    exact Or.inr (Or.inl ⟨A.shift_le _ _ h.1,h.2⟩)
  · rw [hy h.2]
    exact Or.inr (Or.inr ⟨A.shift_le _ _ h.1,h.2⟩)

end Axis

set_option maxHeartbeats 120000

lemma restricted_quot {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hq : IsQuotientMap q) {s : Set Y} (hs : IsLocallyClosed s) :
    IsQuotientMap (s.restrictPreimage q) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hs
  refine ⟨.of_isOpen_preimage_iff_isOpen fun t => ⟨?_,fun h =>
    h.preimage hq.continuous.restrictPreimage⟩, ?_⟩
  · intro h
    rw [isOpen_induced_iff] at h
    obtain ⟨a,ha,e⟩ := h
    have he : q ⁻¹' (Subtype.val '' t ∪ vᶜ) = (a ∩ q ⁻¹' u) ∪ q ⁻¹' vᶜ := by
      ext x
      by_cases hx : q x ∈ v
      · by_cases hy : q x ∈ u
        · have hmem := Set.ext_iff.mp e (⟨x,hy,hx⟩ : q ⁻¹' (u ∩ v))
          simp only [mem_preimage,Set.restrictPreimage] at hmem
          simp [hx,hy,hmem,Subtype.exists]
          rfl
        · simp [hy,hx,Subtype.exists]
      · simp [hx]
    have ho := hq.isCoinducing.isOpen_preimage.mp
      (show IsOpen (q ⁻¹' (Subtype.val '' t ∪ vᶜ)) by
        rw [he]; exact (ha.inter (hu.preimage hq.continuous)).union
          (hv.isOpen_compl.preimage hq.continuous))
    have hpre : Subtype.val ⁻¹' (Subtype.val '' t ∪ vᶜ) = t := by
      rw [preimage_union,preimage_image_eq _ Subtype.val_injective]
      exact union_eq_self_of_subset_right fun x hx => (hx x.property.2).elim
    rw [← hpre]
    exact ho.preimage continuous_subtype_val
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hq.surjective y
    exact ⟨⟨x,hy⟩,rfl⟩

abbrev Rep (S : Set (L.Total (pole r))) (n : ℕ) :=
  {u : L.Ordered (pole r) n // L.pack (pole r) ⟨n,u⟩ ∈ S}

def reprMap (S : Set (L.Total (pole r))) (v : Σ n, Rep S n) : S :=
  ⟨L.pack _ ⟨v.1,v.2.val⟩,v.2.property⟩

lemma repr_quot {S : Set (L.Total (pole r))} (hs : IsLocallyClosed S) :
    IsQuotientMap (reprMap S) := by
  let f : (Σ n, Rep S n) → (L.pack (pole r) ⁻¹' S) :=
    fun v => ⟨⟨v.1,v.2.val⟩,v.2.property⟩
  suffices IsQuotientMap f from (restricted_quot (L.pack_quot _) hs).comp this
  have hc : Continuous f := continuous_sigma_iff.mpr fun n =>
    (continuous_sigmaMk.comp continuous_subtype_val).subtype_mk _
  refine ⟨.of_isOpen_preimage_iff_isOpen fun t => ⟨?_,fun h => h.preimage hc⟩, ?_⟩
  · intro h
    have hi := isOpen_sigma_iff.mp h
    simp only [isOpen_induced_iff] at hi
    choose a ha he using hi
    refine isOpen_induced_iff.mpr ⟨{x | x.2 ∈ a x.1},isOpen_sigma_iff.mpr ha,?_⟩
    ext ⟨⟨n,u⟩,hu⟩
    exact Set.ext_iff.mp (he n) ⟨u,hu⟩
  · rintro ⟨⟨n,u⟩,hu⟩
    exact ⟨⟨n,u,hu⟩,rfl⟩

lemma via_reps {S : Set (L.Total (pole r))} (hs : IsLocallyClosed S)
    {P Y : Type} [TopologicalSpace P] [LocallyCompactSpace P] [TopologicalSpace Y]
    {f : P × S → Y}
    (h : ∀ n, Continuous fun z : P × Rep S n => f (z.1, reprMap S ⟨n,z.2⟩)) :
    Continuous f := by
  apply (repr_quot hs).continuous_lift_prod_right
  let g := fun z : Σ n, Rep S n × P => f (z.2.2,reprMap S ⟨z.1,z.2.1⟩)
  have hg : Continuous g := continuous_sigma_iff.mpr fun n => (h n).comp continuous_swap
  exact hg.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)

def flying (u : Particle Z (Sph r)) := live (pole r) u ∧ u.2.2 ≠ 1
def slots (u : L.Ordered (pole r) n) := {i | flying (u.val i)}

lemma slots_open {X : Type} [TopologicalSpace X] {f : X → L.Ordered (pole r) n}
    (hf : Continuous f) (k : ℕ) (hk : ∀ x, (slots (f x)).ncard = k)
    (s : Set (Fin n)) : IsOpen {x | slots (f x) = s} := by
  by_cases h : s.ncard = k
  · have he : {x | slots (f x) = s} = ⋂ i : s, {x | flying ((f x).val i.val)} := by
      ext x
      exact ⟨fun hx => mem_iInter.mpr fun i => (show s ⊆ slots (f x) from
        (show slots (f x) = s from hx).symm.subset) i.property,
        fun hx => (eq_of_subset_of_ncard_le (s := s) (t := slots (f x))
          (fun i hi => mem_iInter.mp hx ⟨i,hi⟩) (by rw [hk,h])).symm⟩
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    have hi := (continuous_apply i.val).comp (continuous_subtype_val.comp hf)
    exact ((isOpen_ne_fun hi.snd.fst continuous_const).inter
      (isOpen_ne_fun hi.snd.snd continuous_const)).inter (isOpen_ne_fun hi.snd.snd continuous_const)
  · have he : {x | slots (f x) = s} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => h ((congrArg Set.ncard
        (show slots (f x) = s from hx)).symm.trans (hk x))
    rw [he]; exact isOpen_empty

lemma particles_inj : Function.Injective (particles L r) := by
  intro x y
  obtain ⟨u,rfl⟩ := (L.pack_quot (pole r)).surjective x
  obtain ⟨v,rfl⟩ := (L.pack_quot (pole r)).surjective y
  exact fun h => Quotient.sound h

lemma particles_live {x : L.Total (pole r)} {u} (h : u ∈ particles L r x) :
    live (pole r) u := by
  obtain ⟨v,rfl⟩ := (L.pack_quot (pole r)).surjective x
  exact h.1

def flag (u : Particle Z (Sph r)) : Bool := by classical exact decide (flying u)

omit [TopologicalSpace Z] in
lemma flag_true (u : Particle Z (Sph r)) : flag u = true ↔ flying u := by
  classical
  simp [flag]

namespace Axis
variable (A : Axis L)

def act (keep : Bool) (t : I) (x : Particle Z (Sph r)) : Particle Z (Sph r) :=
  if flag x && !keep then (x.1,pole r,0) else A.move t (flag x) x

lemma act_live (keep : Bool) (t : I) (x : Particle Z (Sph r))
    (h : live (pole r) (A.act keep t x)) :
    live (pole r) x ∧ A.act keep t x = A.move t (flag x) x := by
  unfold act at *
  split at h
  · exact (h.1 rfl).elim
  · exact ⟨h,ite_eq_right (by assumption)⟩

def actOrd (keep : Bool) (t : I) (u : L.Ordered (pole r) n) : L.Ordered (pole r) n :=
  ⟨A.act keep t ∘ u.val,by
    intro i j hij hi hj
    obtain ⟨a,e⟩ := A.act_live keep t _ hi
    obtain ⟨b,d⟩ := A.act_live keep t _ hj
    simp only [Function.comp_apply,e,d]
    apply A.compatible _ _ _ (u.property i j hij a b) <;>
      intro h <;> apply Bool.eq_false_iff.mpr <;> exact fun k => ((flag_true _).mp k).2 h⟩

def output (keep : Bool) (t : I) (x : L.Total (pole r)) :=
  A.move t false '' tops x ∪ A.move t true '' {u ∈ moving x | keep = true}

lemma act_graph (keep : Bool) (t : I) (u : L.Ordered (pole r) n) :
    L.graph (pole r) ⟨n,A.actOrd keep t u⟩ =
      A.output keep t (L.pack (pole r) ⟨n,u⟩) := by
  ext z
  constructor
  · rintro ⟨hz,i,rfl⟩
    obtain ⟨h,e⟩ := A.act_live keep t (u.val i) hz
    change A.act keep t (u.val i) ∈ _
    rw [e]
    cases k : flag (u.val i)
    · exact Or.inl ⟨_,⟨⟨h,i,rfl⟩,by
        by_contra hn
        exact Bool.false_ne_true (k.symm.trans ((flag_true _).mpr ⟨h,hn⟩))⟩,rfl⟩
    · refine Or.inr ⟨_,⟨⟨⟨h,i,rfl⟩,((flag_true _).mp k).2⟩,?_⟩,rfl⟩
      cases keep
      · simp [act,k] at e
        exact (h.1 (congrArg (fun x => x.2.1) e).symm).elim
      · rfl
  · rintro (⟨_,⟨⟨h,i,rfl⟩,ht⟩,rfl⟩|⟨_,⟨⟨⟨h,i,rfl⟩,ht⟩,rfl⟩,rfl⟩)
    · have k : flag (u.val i) = false := Bool.eq_false_iff.mpr fun e => ((flag_true _).mp e).2 ht
      refine ⟨h,i,?_⟩
      change A.act keep t (u.val i) = _
      simp [act,k]
    · have k : flag (u.val i) = true := (flag_true _).mpr ⟨h,ht⟩
      refine ⟨h,i,?_⟩
      change A.act true t (u.val i) = _
      simp [act,k]

def deform (keep : Bool) (t : I) : L.Total (pole r) → L.Total (pole r) :=
  Quotient.lift (fun u => L.pack _ ⟨u.1,A.actOrd keep t u.2⟩) (by
    intro u v h
    apply Quotient.sound
    exact (A.act_graph keep t u.2).trans ((congrArg (A.output keep t)
      (show L.pack _ u = L.pack _ v from Quotient.sound h)).trans (A.act_graph keep t v.2).symm))

lemma deform_graph (keep : Bool) (t : I) (x : L.Total (pole r)) :
    particles L r (A.deform keep t x) = A.output keep t x := by
  obtain ⟨u,rfl⟩ := (L.pack_quot (pole r)).surjective x
  exact A.act_graph keep t u.2

lemma deform_cont {S : Set (L.Total (pole r))} (hs : IsLocallyClosed S)
    (k : ℕ) (hk : ∀ n (u : Rep S n), (slots u.val).ncard = k) (keep : Bool) :
    Continuous fun z : I × S => A.deform keep z.1 z.2.val := by
  apply via_reps hs
  intro m
  apply (L.pack_quot (pole r)).continuous.comp (f := fun z : I × Rep S m =>
    (⟨m,A.actOrd keep z.1 z.2.val⟩ : L.Raw (pole r)))
  apply continuous_sigmaMk.comp (f := fun z : I × Rep S m => A.actOrd keep z.1 z.2.val)
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hi : Continuous fun z : I × Rep S m => z.2.val.val i :=
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  apply continuous_iff_continuousAt.mpr
  intro z
  let b := flag (z.2.val.val i)
  let g : I × Rep S m → Particle Z (Sph r) := fun w =>
    if b && !keep then ((w.2.val.val i).1,pole r,0) else A.move w.1 b (w.2.val.val i)
  have hg : Continuous g := by
    unfold g
    split
    · exact hi.fst.prodMk continuous_const
    · exact ((A.shift_cont b).comp (continuous_fst.prodMk hi.fst)).prodMk hi.snd
  apply hg.continuousAt.congr
  have ho := slots_open (continuous_subtype_val.comp (continuous_snd (X := I) (Y := Rep S m)))
    k (fun x => hk m x.2) (slots z.2.val)
  filter_upwards [ho.mem_nhds (show z ∈ {w : I × Rep S m | slots w.2.val = slots z.2.val} from rfl)] with w hw
  have he : flag (w.2.val.val i) = b := by
    apply Bool.eq_iff_iff.mpr
    unfold b
    rw [flag_true,flag_true]
    exact Set.ext_iff.mp hw i
  change g w = A.act keep w.1 (w.2.val.val i)
  rw [act,he]

@[simp] lemma move_one (b : Bool) : (A.move (r := r) 1 b) = id := by
  funext x
  simp [move,Prod.map]

lemma coord_graph (x : L.Total (pole r)) :
    particles L r (A.deform false 1 x) = tops x := by
  simp [deform_graph,output]

lemma deform_one (x : L.Total (pole r)) : A.deform true 1 x = x := by
  apply particles_inj
  rw [deform_graph]
  simp [output,tops,moving]
  ext u
  simp only [mem_union,mem_ofPred_eq]
  tauto

lemma deform_tops (t : I) (x : L.Total (pole r)) :
    tops (A.deform true t x) = A.move t false '' tops x := by
  unfold tops
  rw [deform_graph]
  ext u
  constructor
  · rintro ⟨h|⟨y,⟨⟨_,hy⟩,_⟩,rfl⟩,ht⟩
    · exact h
    · exact (hy ht).elim
  · rintro ⟨y,h,rfl⟩
    exact ⟨Or.inl ⟨y,h,rfl⟩,h.2⟩

lemma deform_moving (t : I) (x : L.Total (pole r)) :
    moving (A.deform true t x) = A.move t true '' moving x := by
  unfold moving
  rw [deform_graph]
  ext u
  constructor
  · rintro ⟨⟨y,h,rfl⟩|⟨y,⟨hy,_⟩,rfl⟩,ht⟩
    · exact (ht h.2).elim
    · exact ⟨y,hy,rfl⟩
  · rintro ⟨y,h,rfl⟩
    exact ⟨Or.inr ⟨y,⟨h,rfl⟩,rfl⟩,h.2⟩
end Axis

def unite {m : ℕ} (u : L.Ordered (pole r) n) (v : L.Ordered (pole r) m)
    (h : ∀ i j, live (pole r) (u.val i) → live (pole r) (v.val j) →
      L.hi (u.val i).1 ≤ L.lo (v.val j).1 ∧ (u.val i).2.2 = 1) :
    L.Ordered (pole r) (n+m) :=
  ⟨Sum.elim u.val v.val ∘ finSumFinEquiv.symm, by
    intro i j hij
    have he := finSumFinEquiv.symm.injective.ne hij
    simp only [Function.comp_apply]
    generalize finSumFinEquiv.symm i = a, finSumFinEquiv.symm j = b at *
    cases a <;> cases b
    · exact u.property _ _ (fun e => he (congrArg Sum.inl e))
    · exact fun p q => Or.inr (Or.inl (h _ _ p q))
    · exact fun p q => Or.inr (Or.inr (h _ _ q p))
    · exact v.property _ _ (fun e => he (congrArg Sum.inr e))⟩

lemma unite_graph {m : ℕ} (u : L.Ordered (pole r) n) (v : L.Ordered (pole r) m) (h) :
    L.graph (pole r) ⟨n+m,unite u v h⟩ =
      L.graph (pole r) ⟨n,u⟩ ∪ L.graph (pole r) ⟨m,v⟩ := by
  ext x
  constructor
  · rintro ⟨hl,i,hi⟩
    change Sum.elim u.val v.val (finSumFinEquiv.symm i) = x at hi
    cases e : finSumFinEquiv.symm i with
    | inl j => exact Or.inl ⟨hl,j,by rw [e] at hi; exact hi⟩
    | inr j => exact Or.inr ⟨hl,j,by rw [e] at hi; exact hi⟩
  · rintro (⟨hl,i,rfl⟩|⟨hl,i,rfl⟩)
    · exact ⟨hl,finSumFinEquiv (.inl i),by simp [unite]⟩
    · exact ⟨hl,finSumFinEquiv (.inr i),by simp [unite]⟩

lemma unite_cont {P : Type} [TopologicalSpace P] {m : ℕ}
    {u : P → L.Ordered (pole r) n} {v : P → L.Ordered (pole r) m}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ p i j, live (pole r) ((u p).val i) → live (pole r) ((v p).val j) →
      L.hi ((u p).val i).1 ≤ L.lo ((v p).val j).1 ∧ ((u p).val i).2.2 = 1) :
    Continuous fun p => unite (u p) (v p) (h p) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  simp only [Function.comp_apply]
  cases finSumFinEquiv.symm i with
  | inl j => exact (continuous_apply j).comp (continuous_subtype_val.comp hu)
  | inr j => exact (continuous_apply j).comp (continuous_subtype_val.comp hv)

namespace Axis
variable (A : Axis L)

lemma space_between (x y : Z) : L.hi (A.shift 0 false x) ≤ L.lo (A.shift 0 true y) := by
  rw [shift_zero,shift_zero,A.hi,A.lo]
  unfold finalPos
  rw [A.get,A.get]
  change stop (leftSpan (A.axis x)) ≤ start rightSpan
  rw [(left_eq _).2,right_eq.1]
  have h : stop (A.axis x) ≤ 1 := (horizontal.hi (A.axis x)).property.2
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)

def pureOrd (b : Bool) (u : L.Ordered (pole r) n)
    (h : ∀ i, live (pole r) (u.val i) → (u.val i).2.2 = 1 → b = false) :
    L.Ordered (pole r) n :=
  ⟨A.move 0 b ∘ u.val,fun i j e hi hj =>
    A.compatible _ (h i hi) (h j hj) (u.property i j e hi hj)⟩

lemma pure_graph (b : Bool) (u : L.Ordered (pole r) n) (h) :
    L.graph (pole r) ⟨n,A.pureOrd b u h⟩ = A.move 0 b '' L.graph (pole r) ⟨n,u⟩ := by
  ext x
  exact ⟨fun ⟨hl,i,e⟩ => ⟨u.val i,⟨by subst x; exact hl,i,rfl⟩,e⟩,
    fun ⟨_,⟨hl,i,e⟩,d⟩ => by subst x; subst_vars; exact ⟨hl,i,rfl⟩⟩

lemma pure_cont {P : Type} [TopologicalSpace P] (b : Bool)
    {u : P → L.Ordered (pole r) n} (hu : Continuous u)
    (h : ∀ p i, live (pole r) ((u p).val i) → ((u p).val i).2.2 = 1 → b = false) :
    Continuous fun p => A.pureOrd b (u p) (h p) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hi := (continuous_apply i).comp (continuous_subtype_val.comp hu)
  exact ((A.shift_cont b).comp (continuous_const.prodMk hi.fst)).prodMk hi.snd
end Axis

structure Model (L : Layout Z) (r : ℕ) (p : C(L.Total (pole r),B)) (b : B) where
  A : Axis L
  D : Type
  code : Particle Z (Sph r) → D
  base : B → Set D
  injective : Function.Injective base
  project : ∀ x, base (p x) = code '' moving x
  invariant : ∀ t x, code (A.move t true x) = code x
  unique : ∀ x y, flying x → flying y → code x = code y → A.move 0 true x = A.move 0 true y
  empty : base b = ∅
  closed : IsClosed ({b} : Set B)
  rank : ∀ n (u : L.Ordered (pole r) n), (slots u).ncard = (base (p (L.pack _ ⟨n,u⟩))).ncard

namespace Model
variable {p : C(L.Total (pole r),B)} {b : B} (M : Model L r p b)
include M

lemma zero_iff (x : L.Total (pole r)) : p x = b ↔ moving x = ∅ := by
  rw [← M.injective.eq_iff,M.project,M.empty,image_eq_empty]

lemma zero_full (a : StrictFiber p b) : tops a.val = particles L r a.val := by
  ext x
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  by_contra hn
  have ht : x ∈ moving a.val := ⟨h,hn⟩
  rw [(M.zero_iff _).mp a.property] at ht
  exact ht.elim

lemma vertical (t : I) (x : L.Total (pole r)) : p (M.A.deform true t x) = p x := by
  apply M.injective
  rw [M.project,M.project,M.A.deform_moving,image_image]
  simp only [M.invariant]

def coord (x : L.Total (pole r)) : StrictFiber p b :=
  ⟨M.A.deform false 1 x,(M.zero_iff _).mpr (by
    unfold moving
    rw [M.A.coord_graph]
    exact eq_empty_of_forall_notMem fun _ h => h.2 h.1.2)⟩

lemma reset_eq {s t : Set (Particle Z (Sph r))}
    (hs : ∀ x ∈ s, flying x) (ht : ∀ x ∈ t, flying x) (h : M.code '' s = M.code '' t) :
    M.A.move 0 true '' s = M.A.move 0 true '' t := by
  have sub {u v : Set (Particle Z (Sph r))} (hu : ∀ x ∈ u, flying x)
      (hv : ∀ x ∈ v, flying x) (he : M.code '' u = M.code '' v) :
      M.A.move 0 true '' u ⊆ M.A.move 0 true '' v := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,e⟩ := (show M.code x ∈ M.code '' v by rw [← he]; exact mem_image_of_mem M.code hx)
    exact ⟨y,hy,M.unique _ _ (hv _ hy) (hu _ hx) e⟩
  exact Subset.antisymm (sub hs ht h) (sub ht hs h.symm)

structure Frame (M : Model L r p b) (y : B) (n : ℕ) where
  u : L.Ordered (pole r) n
  fly : ∀ i, flying (u.val i)
  covers : M.code '' L.graph (pole r) ⟨n,u⟩ = M.base y

variable {y : B}

def join {m : ℕ} (u : Rep (p ⁻¹' {b}) m) (v : M.Frame y n) :
    L.Ordered (pole r) (m+n) :=
  unite (M.A.pureOrd false u.val (fun _ _ _ => rfl))
    (M.A.pureOrd true v.u (fun i _ h => ((v.fly i).2 h).elim))
    (fun i j hi _ => ⟨M.A.space_between _ _, by
      have he := M.zero_full ⟨L.pack _ ⟨m,u.val⟩,u.property⟩
      exact (show u.val.val i ∈ tops (L.pack _ ⟨m,u.val⟩) from
        he.symm ▸ (show u.val.val i ∈ L.graph (pole r) ⟨m,u.val⟩ from ⟨hi,i,rfl⟩)).2⟩)

def Formula (y : B) (a : StrictFiber p b) (x : L.Total (pole r)) :=
  p x = y ∧ tops x = M.A.move 0 false '' particles L r a.val

lemma formula_unique {a : StrictFiber p b} {x z : L.Total (pole r)}
    (h : M.Formula y a x) (k : M.Formula y a z)
    (hx : M.A.move 0 true '' moving x = moving x)
    (hz : M.A.move 0 true '' moving z = moving z) : x = z := by
  have e : moving x = moving z := by
    rw [← hx,← hz]
    exact M.reset_eq (fun _ ht => ⟨particles_live ht.1,ht.2⟩)
      (fun _ ht => ⟨particles_live ht.1,ht.2⟩) (by rw [← M.project,← M.project,h.1,k.1])
  have split (w : L.Total (pole r)) : particles L r w = tops w ∪ moving w := by
    ext u
    simp only [tops,moving,mem_union,mem_ofPred_eq]
    tauto
  apply particles_inj
  rw [split x,split z,h.2,k.2,e]

def Good (y : B) (a : StrictFiber p b) (x : L.Total (pole r)) :=
  M.Formula y a x ∧ M.A.move 0 true '' moving x = moving x

lemma fixed {s : Set (Particle Z (Sph r))} (h : ∀ x ∈ s, flying x) :
    M.A.move 0 true '' (M.A.move 0 true '' s) = M.A.move 0 true '' s := by
  rw [image_image]
  apply image_congr
  intro x hx
  exact M.unique _ _ (h x hx) (h x hx) (M.invariant 0 x)

lemma join_good {m : ℕ} (u : Rep (p ⁻¹' {b}) m) (v : M.Frame y n) :
    M.Good y ⟨L.pack _ ⟨m,u.val⟩,u.property⟩ (L.pack _ ⟨m+n,M.join u v⟩) := by
  let x := L.pack _ ⟨m+n,M.join u v⟩
  let a : StrictFiber p b := ⟨L.pack _ ⟨m,u.val⟩,u.property⟩
  let s := L.graph (pole r) ⟨n,v.u⟩
  have hs : ∀ z ∈ s, flying z := by rintro _ ⟨_,i,rfl⟩; exact v.fly i
  have hg : particles L r x =
      M.A.move 0 false '' particles L r a.val ∪ M.A.move 0 true '' s := by
    change L.graph _ ⟨_,M.join u v⟩ = _
    unfold join
    rw [unite_graph,M.A.pure_graph,M.A.pure_graph]
    rfl
  have ht (z) (hz : z ∈ M.A.move 0 false '' particles L r a.val) : z.2.2 = 1 := by
    obtain ⟨w,hw,rfl⟩ := hz
    rw [← M.zero_full a] at hw
    exact hw.2
  have hm (z) (hz : z ∈ M.A.move 0 true '' s) : z.2.2 ≠ 1 := by
    obtain ⟨w,hw,rfl⟩ := hz
    exact (hs _ hw).2
  have mov : moving x = M.A.move 0 true '' s := by
    unfold moving
    rw [hg]
    exact Set.ext fun z => ⟨fun h => h.1.resolve_left (fun hz => h.2 (ht z hz)),
      fun h => ⟨Or.inr h,hm z h⟩⟩
  refine ⟨⟨?_,?_⟩,by change _ '' moving x = moving x; rw [mov]; exact M.fixed hs⟩
  · apply M.injective
    change M.base (p x) = _
    rw [M.project,mov,image_image]
    simp only [M.invariant]
    exact v.covers
  · change tops x = _
    unfold tops
    rw [hg]
    exact Set.ext fun z => ⟨fun h => h.1.resolve_right (fun hz => hm z hz h.2),
      fun h => ⟨Or.inl h,ht z h⟩⟩

lemma deform_good (x : L.Total (pole r)) :
    M.Good (p x) (M.coord x) (M.A.deform true 0 x) := by
  refine ⟨⟨M.vertical _ _,?_⟩,?_⟩
  · rw [M.A.deform_tops]
    unfold coord
    simp only [M.A.coord_graph]
  · rw [M.A.deform_moving]
    exact M.fixed fun _ h => ⟨particles_live h.1,h.2⟩

structure Chart (M : Model L r p b) {Y : Type} [TopologicalSpace Y] (j : Y → B) where
  P : Type
  [top : TopologicalSpace P]
  [lc : LocallyCompactSpace P]
  q : P → Y
  cont : Continuous q
  op : IsOpenMap q
  surj : Function.Surjective q
  size : ℕ
  frame : ∀ z, M.Frame (j (q z)) size
  regular : Continuous fun z => (frame z).u

attribute [instance] Chart.top Chart.lc
variable {Y : Type} [TopologicalSpace Y] {j : Y → B}

lemma build (C : M.Chart j) :
    ∃ f : C(Y × StrictFiber p b,L.Total (pole r)), ∀ z, M.Good (j z.1) z.2 (f z) := by
  have ex (z : Y × StrictFiber p b) : ∃ x, M.Good (j z.1) z.2 x := by
    obtain ⟨w,e⟩ := C.surj z.1
    rw [← e]
    rcases z with ⟨y,⟨a,h⟩⟩
    obtain ⟨⟨m,u⟩,rfl⟩ := (L.pack_quot (pole r)).surjective a
    exact ⟨_,M.join_good (m := m) ⟨u,h⟩ (C.frame w)⟩
  choose f hf using ex
  refine ⟨⟨f,?_⟩,hf⟩
  have hq := (C.op.prodMap (IsOpenMap.id (X := StrictFiber p b))).isQuotientMap
    (C.cont.prodMap continuous_id) (C.surj.prodMap Function.surjective_id)
  apply hq.continuous_iff.mpr
  have hs : IsLocallyClosed (p ⁻¹' {b}) := (M.closed.preimage p.continuous).isLocallyClosed
  apply via_reps (P := C.P) hs
  intro m
  let g := fun z : C.P × Rep (p ⁻¹' {b}) m => M.join z.2 (C.frame z.1)
  have hg : Continuous g := by
    unfold g join
    apply unite_cont
    · exact M.A.pure_cont false (continuous_subtype_val.comp continuous_snd) _
    · exact M.A.pure_cont true (C.regular.comp continuous_fst) _
  apply ((L.pack_quot (pole r)).continuous.comp (continuous_sigmaMk.comp hg)).congr
  intro z
  have h := M.join_good z.2 (C.frame z.1)
  have k := hf (C.q z.1,⟨L.pack _ ⟨m,z.2.val⟩,z.2.property⟩)
  exact M.formula_unique h.1 k.1 h.2 k.2

lemma family {X : Type} [TopologicalSpace X] {s : Set B}
    (hs : IsLocallyClosed s) (k : ℕ) (hk : ∀ y ∈ s, (M.base y).ncard = k)
    {g : X → L.Total (pole r)} (hg : Continuous g) (hm : ∀ x, p (g x) ∈ s)
    (keep : Bool) :
    Continuous fun z : I × X => M.A.deform keep z.1 (g z.2) := by
  have hc := M.A.deform_cont (hs.preimage p.continuous) k
    (fun n u => (M.rank n u.val).trans (hk _ u.property)) keep
  exact hc.comp (f := fun z : I × X => (z.1,(⟨g z.2,hm z.2⟩ : p ⁻¹' s)))
    (continuous_fst.prodMk ((hg.comp continuous_snd).subtype_mk _))

lemma zero_cont :
    Continuous fun z : I × StrictFiber p b => M.A.deform true z.1 z.2.val :=
  M.family M.closed.isLocallyClosed 0 (by rintro _ rfl; rw [M.empty,ncard_empty])
    continuous_subtype_val (fun x => x.property) true

lemma zero_move (a : StrictFiber p b) :
    particles L r (M.A.deform true 0 a.val) = M.A.move 0 false '' particles L r a.val := by
  rw [M.A.deform_graph]
  simp [Axis.output,M.zero_full a,(M.zero_iff _).mp a.property]

lemma back_eq {a : StrictFiber p b} {x : L.Total (pole r)} (h : M.Good y a x) :
    M.coord x = ⟨M.A.deform true 0 a.val,(M.vertical _ _).trans a.property⟩ := by
  apply Subtype.ext
  apply particles_inj
  exact (M.A.coord_graph x).trans (h.1.2.trans (M.zero_move a).symm)

lemma back_graph {a : StrictFiber p b} {x : L.Total (pole r)} (h : M.Good y a x)
    (v : StrictFiber p y) :
    particles L r x = M.A.move 0 false '' particles L r a.val ∪ M.A.move 0 true '' moving v.val := by
  have e : M.A.move 0 true '' moving x = M.A.move 0 true '' moving v.val :=
    M.reset_eq (fun _ ht => ⟨particles_live ht.1,ht.2⟩)
      (fun _ ht => ⟨particles_live ht.1,ht.2⟩) (by rw [← M.project,← M.project,h.1.1,v.property])
  rw [← h.1.2,← e,h.2]
  ext u
  simp only [tops,moving,mem_union,mem_ofPred_eq]
  tauto


lemma coord_cont {X : Type} [TopologicalSpace X] {s : Set B}
    (hs : IsLocallyClosed s) (k : ℕ) (hk : ∀ y ∈ s, (M.base y).ncard = k)
    {g : X → L.Total (pole r)} (hg : Continuous g) (hm : ∀ x, p (g x) ∈ s) :
    Continuous fun x => M.coord (g x) :=
  ((M.family hs k hk hg hm false).comp (f := fun x => (1,x))
    (continuous_const.prodMk continuous_id)).subtype_mk _

lemma fiber (hy : IsClosed ({y} : Set B)) (v : M.Frame y n) :
    ∃ e : ContinuousMap.HomotopyEquiv (StrictFiber p y) (StrictFiber p b),
      (∀ x, particles L r (e x).val = tops x.val) ∧
      ∀ (x : StrictFiber p y) (a : StrictFiber p b),
        particles L r (e.invFun a).val =
          Prod.map (M.A.finalPos false) id '' particles L r a.val ∪
          Prod.map (M.A.finalPos true) id '' moving x.val := by
  let C : M.Chart (fun _ : Unit => y) :=
    { P := Unit, q := id, cont := continuous_id, op := .id, surj := Function.surjective_id
      size := n, frame := fun _ => v, regular := continuous_const }
  obtain ⟨f,hf⟩ := M.build C
  let g : C(StrictFiber p y,StrictFiber p b) :=
    ⟨fun x => M.coord x.val,M.coord_cont hy.isLocallyClosed (M.base y).ncard (by
      rintro _ rfl; exact rfl) continuous_subtype_val (fun x => x.property)⟩
  let d : C(StrictFiber p b,StrictFiber p y) := ⟨fun a => ⟨f ((),a),(hf ((),a)).1.1⟩,
    (f.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have left : (d.comp g).Homotopic (.id _) := by
    have hc := M.family hy.isLocallyClosed (M.base y).ncard (by rintro _ rfl; rfl)
      (g := fun x : StrictFiber p y => x.val) continuous_subtype_val (fun x => x.property) true
    refine ⟨⟨⟨fun z => ⟨M.A.deform true z.1 z.2.val,(M.vertical _ _).trans z.2.property⟩,
      hc.subtype_mk _⟩,?_,fun x => Subtype.ext (M.A.deform_one _)⟩⟩
    intro x
    have h : M.Good y (g x) (M.A.deform true 0 x.val) := by
      have e := M.deform_good x.val
      rw [x.property] at e
      exact e
    have k := hf ((),g x)
    exact Subtype.ext (M.formula_unique h.1 k.1 h.2 k.2)
  have right : (g.comp d).Homotopic (.id _) := by
    exact ⟨⟨⟨fun z => ⟨M.A.deform true z.1 z.2.val,(M.vertical _ _).trans z.2.property⟩,
      M.zero_cont.subtype_mk _⟩,fun a => (M.back_eq (hf ((),a))).symm,
      fun a => Subtype.ext (M.A.deform_one _)⟩⟩
  refine ⟨⟨g,d,left,right⟩,fun x => M.A.coord_graph x.val,fun x a => ?_⟩
  have he (c : Bool) : M.A.move (r := r) 0 c = Prod.map (M.A.finalPos c) id := by
    funext w
    simp [Axis.move,Prod.map]
  rw [← he,← he]
  exact M.back_graph (hf ((),a)) x

set_option maxHeartbeats 500000 in
lemma trivialize {U : Set B} (W : Set U)
    (C : M.Chart (fun w : W => w.val.val))
    {s : Set B} (hs : IsLocallyClosed s) (k : ℕ) (hk : ∀ y ∈ s, (M.base y).ncard = k)
    (hw : ∀ w : W, w.val.val ∈ s) :
    ∃ T : Trivialization (restrictProjection (restrictProjection p U) W)
        (StrictFiber p b), ∀ x, particles L r (T.coord x).val = tops x.val.val := by
  obtain ⟨f,hf⟩ := M.build C
  let X := (restrictProjection p U) ⁻¹' W
  let q := restrictProjection (restrictProjection p U) W
  let inc : X → L.Total (pole r) := fun x => x.val.val
  have hi : Continuous inc := continuous_subtype_val.comp continuous_subtype_val
  have hm (x : X) : p (inc x) ∈ s := hw (q x)
  let lift (w : W) (z : L.Total (pole r)) (e : p z = w.val.val) : X :=
    ⟨⟨z,show p z ∈ U from e.symm ▸ w.val.property⟩,by
      have h : (⟨p z,e.symm ▸ w.val.property⟩ : U) = w.val := Subtype.ext e
      exact (show (⟨p z,e.symm ▸ w.val.property⟩ : U) ∈ W from h.symm ▸ w.property)⟩
  have lift_q (w : W) (z : L.Total (pole r)) (e : p z = w.val.val) :
      q (lift w z e) = w := Subtype.ext (Subtype.ext e)
  let g : C(X,StrictFiber p b) := ⟨fun x => M.coord (inc x),M.coord_cont hs k hk hi hm⟩
  let d : C(W × StrictFiber p b,X) := ⟨fun z => lift z.1 (f z) (hf z).1.1,
    (f.continuous.subtype_mk _).subtype_mk _⟩
  have left : Nonempty (OverHomotopy q (d.comp (q.prodMk g))) := by
    let H : C(I × X,X) := ⟨fun z => lift (q z.2) (M.A.deform true z.1 (inc z.2))
      (M.vertical _ _),((M.family hs k hk hi hm true).subtype_mk _).subtype_mk _⟩
    refine ⟨⟨⟨H,?_,fun x => Subtype.ext (Subtype.ext (M.A.deform_one (inc x)))⟩,
      fun t x => lift_q (q x) _ (M.vertical t (inc x))⟩⟩
    intro x
    have h := M.deform_good (inc x)
    have l := hf (q x,g x)
    exact Subtype.ext (Subtype.ext (M.formula_unique h.1 l.1 h.2 l.2))
  have right : Nonempty (OverHomotopy ContinuousMap.fst ((q.prodMk g).comp d)) := by
    let H : C(I × W × StrictFiber p b,W × StrictFiber p b) :=
      ⟨fun z => (z.2.1,⟨M.A.deform true z.1 z.2.2.val,(M.vertical _ _).trans z.2.2.property⟩),
        continuous_snd.fst.prodMk ((M.zero_cont.comp (f := fun z : I × W × StrictFiber p b => (z.1,z.2.2))
          (continuous_fst.prodMk continuous_snd.snd)).subtype_mk _)⟩
    exact ⟨⟨⟨H,fun z => Prod.ext (lift_q z.1 (f z) (hf z).1.1).symm (M.back_eq (hf z)).symm,
      fun z => Prod.ext rfl (Subtype.ext (M.A.deform_one z.2.val))⟩,fun _ _ => rfl⟩⟩
  exact ⟨⟨g,d,fun z => lift_q z.1 (f z) (hf z).1.1,left.some,right.some⟩,fun x => M.A.coord_graph (inc x)⟩
end Model

lemma raise_inj {x y : Sph r × I} (hx : x ∈ active r) (hy : y ∈ active r)
    (h : raiseLabel r x = raiseLabel r y) : x = y := by
  have e : raiseHomeo r ⟨x,hx⟩ = raiseHomeo r ⟨y,hy⟩ := by
    apply Subtype.ext
    rw [raiseHomeo_apply,raiseHomeo_apply,h]
  exact congrArg Subtype.val ((raiseHomeo r).injective e)

def singletonCode (r : ℕ) (x : Sph (r+1)) : Set (Sph (r+1)) := {z | x = z ∧ z ≠ pole (r+1)}

lemma code_count (x : Sph (r+1)) (h : x ≠ pole (r+1)) : (singletonCode r x).ncard = 1 := by
  have e : singletonCode r x = {x} := Set.ext fun _ =>
    ⟨fun a => a.1.symm,fun a => by obtain rfl := mem_singleton_iff.mp a; exact ⟨rfl,h⟩⟩
  rw [e,ncard_singleton]

lemma first_project (x : TotalOne r) :
    singletonCode r (first r x) = (fun z => raiseLabel r z.2) '' moving x := by
  obtain ⟨u,rfl⟩ := (horizontal.pack_quot (pole r)).surjective x
  ext y
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨z,hz,rfl⟩ := (readOne_hit u h).mp e
    exact ⟨z,⟨hz,((raised _).mp h).2.2⟩,rfl⟩
  · rintro ⟨z,⟨hz,ht⟩,rfl⟩
    have h := (raised z.2).mpr ⟨hz.1.1,hz.1.2,ht⟩
    exact ⟨(readOne_hit u h).mpr ⟨z,hz,rfl⟩,h⟩

def oneModel (r : ℕ) : Model horizontal r (first r) (pole (r+1)) where
  A := ax1
  D := Sph (r+1)
  code z := raiseLabel r z.2
  base := singletonCode r
  injective := by
    intro x y e
    by_cases hx : x = pole (r+1)
    · by_cases hy : y = pole (r+1)
      · exact hx.trans hy.symm
      exact (show y ∈ singletonCode r x from e.symm ▸ (show y ∈ singletonCode r y from ⟨rfl,hy⟩)).1
    exact (show x ∈ singletonCode r y from e ▸ (show x ∈ singletonCode r x from ⟨rfl,hx⟩)).1.symm
  project := first_project
  invariant _ _ := rfl
  unique := by
    intro x y hx hy e
    simp only [Axis.move,Prod.map,Axis.shift_zero]
    exact Prod.ext rfl (raise_inj ⟨hx.1.1,hx.1.2,hx.2⟩ ⟨hy.1.1,hy.1.2,hy.2⟩ e)
  empty := eq_empty_of_forall_notMem fun _ h => h.2 h.1.symm
  closed := isClosed_singleton
  rank := by
    intro n u
    rw [first_project]
    have he : moving (horizontal.pack (pole r) ⟨n,u⟩) = u.val '' slots u := by
      ext x
      constructor
      · rintro ⟨⟨h,i,rfl⟩,k⟩
        exact ⟨i,⟨h,k⟩,rfl⟩
      · rintro ⟨i,h,rfl⟩
        exact ⟨⟨h.1,i,rfl⟩,h.2⟩
    rw [he,image_image]
    symm
    apply InjOn.ncard_image
    intro i hi j hj _
    exact mark_unique u i j ((raised _).mpr ⟨hi.1.1,hi.1.2,hi.2⟩)
      ((raised _).mpr ⟨hj.1.1,hj.1.2,hj.2⟩)

def twoModel (r : ℕ) : Model plane r (second r) (origin (r+1)) where
  A := ax2
  D := Particle Span (Sph (r+1))
  code := drop
  base x := survivors (r+1) x.val
  injective := fun _ _ h => Subtype.ext (particles_inj (L := horizontal) (r := r+1) h)
  project := by
    intro x
    obtain ⟨u,rfl⟩ := (plane.pack_quot (pole r)).surjective x
    exact lower_graph u
  invariant _ _ := rfl
  unique := by
    intro x y hx hy e
    simp only [drop,Prod.mk.injEq] at e
    simp only [Axis.move,Prod.map,Axis.shift_zero]
    exact Prod.ext (Prod.ext rfl e.1) (raise_inj ⟨hx.1.1,hx.1.2,hx.2⟩ ⟨hy.1.1,hy.1.2,hy.2⟩ e.2.1)
  empty := horizontal.graph_nil _
  closed := by
    let := Filtration.total_t1 (r+1)
    exact isClosed_singleton
  rank := by
    intro n u
    have he : slots u = Filtration.indices (projectOne u) :=
      Set.ext fun i => (drop_live (u.val i)).symm
    rw [he]
    exact (Filtration.count (projectOne u)).symm

def unraise (r : ℕ) (y : ({pole (r+1)}ᶜ : Set (Sph (r+1)))) :=
  ((raiseHomeo r).symm y).val

lemma unraise_eq (y : ({pole (r+1)}ᶜ : Set (Sph (r+1)))) :
    raiseLabel r (unraise r y) = y.val := by
  unfold unraise
  rw [← raiseHomeo_apply, Homeomorph.apply_symm_apply]

def singleFrame (y : Sph (r+1)) (h : y ≠ pole (r+1)) : (oneModel r).Frame y 1 where
  u := ⟨fun _ => (rightSpan,unraise r ⟨y,h⟩),fun i j e => (e (Subsingleton.elim i j)).elim⟩
  fly _ := by
    have a := (raised (unraise r ⟨y,h⟩)).mp (by rw [unraise_eq]; exact h)
    exact ⟨⟨a.1,a.2.1⟩,a.2.2⟩
  covers := by
    have a := (raised (unraise r ⟨y,h⟩)).mp (by rw [unraise_eq]; exact h)
    ext z
    constructor
    · rintro ⟨_,⟨_,i,rfl⟩,rfl⟩
      exact ⟨(unraise_eq ⟨y,h⟩).symm,by change raiseLabel r (unraise r ⟨y,h⟩) ≠ _; rw [unraise_eq]; exact h⟩
    · rintro ⟨rfl,_⟩
      exact ⟨_,⟨⟨a.1,a.2.1⟩,0,rfl⟩,unraise_eq ⟨_,h⟩⟩

def emptyFrame {p : C(L.Total (pole r),B)} {b : B} (M : Model L r p b) : M.Frame b 0 :=
  ⟨(L.nil _).2,fun i => Fin.elim0 i,by rw [M.empty]; exact image_eq_empty.mpr (L.graph_nil _)⟩

def chartOver {p : C(L.Total (pole r),B)} {b : B} (M : Model L r p b)
    {U : Set B} {W : Set U} (hw : IsOpen W)
    {P : Type} [TopologicalSpace P] [LocallyCompactSpace P] (q : P → U)
    (hc : Continuous q) (ho : IsOpenMap q) (hs : ∀ w ∈ W, ∃ x, q x = w)
    (v : ∀ x, M.Frame (q x).val n) (hv : Continuous fun x => (v x).u) :
    M.Chart (fun w : W => w.val.val) :=
  letI := (hw.preimage hc).locallyCompactSpace
  { P := q ⁻¹' W
    q := W.restrictPreimage q
    cont := hc.restrictPreimage
    op := ho.restrictPreimage W
    surj := by
      rintro ⟨w,h⟩
      obtain ⟨x,rfl⟩ := hs w h
      exact ⟨⟨x,h⟩,rfl⟩
    size := n
    frame := fun z => v z.val
    regular := hv.comp continuous_subtype_val }

lemma one_strata (r : ℕ) : strata (first r) (pole (r+1)) (firstStage r) := by
  intro n W hw hn
  have ne (z : firstStage r (n+1)) (hz : z ∈ W) : z.val ≠ pole (r+1) := by
    intro e
    apply hn z hz
    rw [e]
    unfold firstStage
    split <;> simp
  let P := ({pole (r+1)}ᶜ : Set (Sph (r+1)))
  have hp : IsOpen P := isClosed_singleton.isOpen_compl
  let := hp.locallyCompactSpace
  let q : P → firstStage r (n+1) := fun x => ⟨x.val,mem_univ _⟩
  have hq : IsOpenMap q := by
    intro s hs
    have he : q '' s = Subtype.val ⁻¹' (Subtype.val '' s) := by
      ext y
      exact ⟨fun ⟨x,h,e⟩ => ⟨x,h,congrArg Subtype.val e⟩,
        fun ⟨x,h,e⟩ => ⟨x,h,Subtype.ext e⟩⟩
    rw [he]
    exact (hp.isOpenMap_subtype_val _ hs).preimage continuous_subtype_val
  have hv : Continuous fun x : P => (singleFrame x.val x.property).u := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_const.prodMk (continuous_subtype_val.comp (raiseHomeo r).symm.continuous)
  let C := chartOver (oneModel r) hw q (continuous_subtype_val.subtype_mk _) hq
    (fun w h => ⟨⟨w.val,ne w h⟩,rfl⟩) (fun x => singleFrame x.val x.property) hv
  exact (oneModel r).trivialize W C hp.isLocallyClosed 1 (fun y h => code_count y h)
    (fun w => ne _ w.property)

lemma one_fibers (r : ℕ) : fibers (first r) (pole (r+1)) leftSpan (fun _ => rightSpan) := by
  intro y
  by_cases h : y = pole (r+1)
  · subst y
    exact (oneModel r).fiber isClosed_singleton (emptyFrame (oneModel r))
  · exact (oneModel r).fiber isClosed_singleton (singleFrame y h)


namespace Lists
open Filtration
abbrev Row (r n : ℕ) := Fin n → Particle Span (Sph (r+1))

def awake (r n : ℕ) : Set (Row r n) := {u | ∀ i, live (pole (r+1)) (u i)}
def fixedRows (r n : ℕ) : Set (Row r n) :=
  {u | (∀ i, (u i).2.2 = 1) ∧ ∀ i j, i ≠ j →
    horizontal.hi (u i).1 ≤ horizontal.lo (u j).1 ∨ horizontal.hi (u j).1 ≤ horizontal.lo (u i).1}

abbrev Rows (r n : ℕ) := awake r n ∩ fixedRows r n

lemma awake_open (r n : ℕ) : IsOpen (awake r n) := by
  unfold awake
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_ne_fun (continuous_apply i).snd.fst continuous_const).inter
    (isOpen_ne_fun (continuous_apply i).snd.snd continuous_const)

lemma rows_lc (r n : ℕ) : LocallyCompactSpace (Rows r n) := by
  have hc : IsClosed (fixedRows r n) := by
    unfold fixedRows
    simp only [ofPred_and,ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i =>
      isClosed_eq (continuous_apply i).snd.snd continuous_const) ?_
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h => ?_
    exact (isClosed_le (continuous_subtype_val.comp (horizontal.hi.continuous.comp (continuous_apply i).fst))
      (continuous_subtype_val.comp (horizontal.lo.continuous.comp (continuous_apply j).fst))).union
      (isClosed_le (continuous_subtype_val.comp (horizontal.hi.continuous.comp (continuous_apply j).fst))
        (continuous_subtype_val.comp (horizontal.lo.continuous.comp (continuous_apply i).fst)))
  let : LocallyCompactSpace (Ioi (0:ℝ)) := isOpen_Ioi.locallyCompactSpace
  exact ((awake_open r n).isLocallyClosed.inter hc.isLocallyClosed).locallyCompactSpace

def orderRow (u : Rows r n) : One (r+1) n :=
  ⟨u.val,fun i j e _ _ => Or.inr ((u.property.2.2 i j e).imp
    (fun h => ⟨h,u.property.2.1 i⟩) (fun h => ⟨h,u.property.2.1 j⟩))⟩

lemma row_graph (u : Rows r n) :
    horizontal.graph (pole (r+1)) ⟨n,orderRow u⟩ = range u.val := by
  ext x
  exact ⟨fun h => h.2,fun ⟨i,h⟩ => ⟨h ▸ u.property.1 i,i,h⟩⟩

lemma row_count (u : Rows r n) : (range u.val).ncard = n := by
  rw [← row_graph,count]
  have he : indices (orderRow u) = univ := eq_univ_of_forall u.property.1
  rw [he]
  simp

def rowMap (u : Rows r n) : secondStage r n :=
  ⟨⟨horizontal.pack _ ⟨n,orderRow u⟩,(first_zero _).mpr (by
    rintro _ ⟨_,i,rfl⟩
    exact u.property.2.1 i)⟩,by
    change (horizontal.graph _ ⟨n,orderRow u⟩).ncard ≤ n
    rw [row_graph,row_count]⟩

lemma row_cont (r n : ℕ) : Continuous (rowMap (r := r) (n := n)) := by
  have h : Continuous (orderRow (r := r) (n := n)) := continuous_subtype_val.subtype_mk _
  exact (((horizontal.pack_quot _).continuous.comp
    (continuous_sigmaMk.comp h)).subtype_mk _).subtype_mk _

def layer (r n : ℕ) := {x : TotalOne (r+1) | first (r+1) x = pole (r+2)} ∩ level (r+1) n
lemma layer_closed (r n : ℕ) : IsClosed (layer r n) :=
  (isClosed_eq (first (r+1)).continuous continuous_const).inter (level_closed _ _)

def toStage (x : layer r n) : secondStage r n := ⟨⟨x.val,x.property.1⟩,x.property.2⟩

lemma toStage_quot (r n : ℕ) : IsQuotientMap (toStage (r := r) (n := n)) := by
  let g : secondStage r n → layer r n :=
    fun x => ⟨x.val.val,x.val.property,x.property⟩
  have hg : Continuous g := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact (show layer r n ≃ₜ secondStage r n from
    ⟨⟨toStage,g,fun _ => rfl,fun _ => rfl⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _,hg⟩).isQuotientMap

lemma from_indices {m : ℕ} (u : Rep (layer r n) m) (a : Fin n → Fin m)
    (ha : Function.Injective a) (h : u.val.val ∘ a ∈ awake r n) :
    ∃ v : Rows r n, v.val = u.val.val ∘ a ∧ rowMap v = toStage (reprMap _ ⟨m,u⟩) := by
  have ht (i) : (u.val.val (a i)).2.2 = 1 :=
    (first_zero _).mp u.property.1 _ ⟨h i,a i,rfl⟩
  let v : Rows r n := ⟨u.val.val ∘ a,h,ht,by
    intro i j e
    rcases u.val.property _ _ (ha.ne e) (h i) (h j) with bad|l|l
    · exact bad.elim
    · exact Or.inl l.1
    · exact Or.inr l.1⟩
  refine ⟨v,rfl,Subtype.ext (Subtype.ext (Quotient.sound ?_))⟩
  change horizontal.graph _ ⟨n,orderRow v⟩ = horizontal.graph _ ⟨m,u.val⟩
  rw [row_graph]
  exact eq_of_subset_of_ncard_le (by rintro _ ⟨i,rfl⟩; exact ⟨h i,a i,rfl⟩)
    (by rw [row_count]; exact u.property.2) (finite_graph _)

lemma row_injective (v : Rows r n) : Function.Injective v.val := by
  intro i j e
  by_contra h
  have a := v.property.2.2 i j h
  rw [e] at a
  exact (horizontal.width _).not_ge (a.elim id id)

lemma row_open (r n : ℕ) : IsOpenMap (rowMap (r := r) (n := n)) := by
  intro s hs
  obtain ⟨t,ht,he⟩ := isOpen_induced_iff.mp hs
  rw [← (toStage_quot r n).isCoinducing.isOpen_preimage,
    ← (repr_quot (layer_closed r n).isLocallyClosed).isCoinducing.isOpen_preimage,
    isOpen_sigma_iff]
  intro m
  let f (a : Fin n ↪ Fin m) (u : Rep (layer r n) m) := u.val.val ∘ a
  have hc (a : Fin n ↪ Fin m) : Continuous (f a) :=
    continuous_pi fun i => (continuous_apply (a i)).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  have eq : Sigma.mk m ⁻¹' (reprMap (layer r n) ⁻¹' (toStage ⁻¹' (rowMap '' s))) =
      ⋃ a, f a ⁻¹' (awake r n ∩ t) := by
    ext u
    constructor
    · rintro ⟨v,hv,ev⟩
      have e : horizontal.graph _ ⟨n,orderRow v⟩ = horizontal.graph _ ⟨m,u.val⟩ :=
        Quotient.exact (congrArg (fun z : secondStage r n => z.val.val) ev)
      rw [row_graph] at e
      have ex (i) : ∃ j, u.val.val j = v.val i := by
        have h : v.val i ∈ horizontal.graph _ ⟨m,u.val⟩ := e ▸ mem_range_self i
        exact h.2
      choose a ha using ex
      let j : Fin n ↪ Fin m := ⟨a,fun i k hik => row_injective v
        ((ha i).symm.trans ((congrArg u.val.val hik).trans (ha k)))⟩
      apply mem_iUnion.mpr
      refine ⟨j,?_⟩
      change f j u ∈ awake r n ∩ t
      rw [show f j u = v.val from funext ha]
      exact ⟨v.property.1,show v ∈ Subtype.val ⁻¹' t by rwa [he]⟩
    · intro h
      obtain ⟨a,h₁,h₂⟩ := mem_iUnion.mp h
      obtain ⟨v,hv,ev⟩ := from_indices u a a.injective h₁
      refine ⟨v,?_,ev⟩
      rw [← he,mem_preimage,hv]
      exact h₂
  rw [eq]
  exact isOpen_iUnion fun a => ((awake_open _ _).inter ht).preimage (hc a)

lemma row_surj (y : secondStage r n) (h : (survivors (r+1) y.val.val).ncard = n) :
    ∃ v : Rows r n, rowMap v = y := by
  obtain ⟨⟨m,u⟩,hu⟩ := (repr_quot (layer_closed r n).isLocallyClosed).surjective
    ⟨y.val.val,y.val.property,y.property⟩
  have he : horizontal.pack _ ⟨m,u.val⟩ = y.val.val := congrArg Subtype.val hu
  rw [← he] at h
  change (horizontal.graph _ ⟨m,u.val⟩).ncard = n at h
  rw [count] at h
  classical
  let e : Fin n ≃ indices u.val := (Fintype.equivFinOfCardEq
    (show Fintype.card (indices u.val) = n by rw [Set.fintypeCard_eq_ncard,h])).symm
  obtain ⟨v,_,ev⟩ := from_indices u (fun i => (e i).val)
    (Subtype.val_injective.comp e.injective) (fun i => (e i).property)
  exact ⟨v,ev.trans (congrArg toStage hu)⟩

def restore (v : Rows r n) (i : Fin n) : Particle (Span × Span) (Sph r) :=
  ((rightSpan,(v.val i).1),unraise r ⟨(v.val i).2.1,(v.property.1 i).1⟩)

lemma restore_drop (v : Rows r n) (i : Fin n) : drop (restore v i) = v.val i :=
  Prod.ext rfl (Prod.ext (unraise_eq ⟨_,(v.property.1 i).1⟩) (v.property.2.1 i).symm)

lemma restore_fly (v : Rows r n) (i : Fin n) : flying (restore v i) :=
  (drop_live _).mp (by rw [restore_drop]; exact v.property.1 i)

def frame (v : Rows r n) : (twoModel r).Frame (rowMap v).val n where
  u := ⟨restore v, fun i j h _ _ => Or.inl (v.property.2.2 i j h)⟩
  fly := restore_fly v
  covers := by
    change drop '' _ = horizontal.graph _ ⟨n,orderRow v⟩
    rw [row_graph]
    ext z
    constructor
    · rintro ⟨_,⟨_,i,rfl⟩,rfl⟩
      exact ⟨i,(restore_drop v i).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨restore v i,⟨(restore_fly v i).1,i,rfl⟩,restore_drop v i⟩

lemma frame_cont (r n : ℕ) : Continuous fun v : Rows r n => (frame v).u := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hi : Continuous fun v : Rows r n => v.val i := (continuous_apply _).comp continuous_subtype_val
  exact (continuous_const.prodMk hi.fst).prodMk
    (continuous_subtype_val.comp ((raiseHomeo r).symm.continuous.comp (hi.snd.fst.subtype_mk _)))

lemma two_strata (r : ℕ) : strata (second r) (origin (r+1)) (secondStage r) := by
  intro n W hw hn
  let s := (secondStage r n)ᶜ ∩ secondStage r (n+1)
  have hs : IsLocallyClosed s := ((stages r).2.2.1 n).isOpen_compl.isLocallyClosed.inter
    ((stages r).2.2.1 (n+1)).isLocallyClosed
  have hk (y : Intervals (r+1)) (hy : y ∈ s) : (survivors (r+1) y.val).ncard = n+1 :=
    Nat.le_antisymm hy.2 (Nat.lt_of_not_ge hy.1)
  have hW (w : W) : w.val.val ∈ s := ⟨hn w.val w.property,w.val.property⟩
  let := rows_lc r (n+1)
  let C := chartOver (twoModel r) hw rowMap (row_cont r (n+1)) (row_open r (n+1))
    (fun w h => row_surj w (hk _ (hW ⟨w,h⟩))) frame (frame_cont r (n+1))
  exact (twoModel r).trivialize W C hs (n+1) hk hW

lemma two_fibers (r : ℕ) : fibers (second r) (origin (r+1)) (Prod.map leftSpan id)
    (Prod.map (fun _ => rightSpan) id) := by
  intro y
  let n := (survivors (r+1) y.val).ncard
  let w : secondStage r n := ⟨y,Nat.le_refl n⟩
  obtain ⟨v,e⟩ := row_surj w rfl
  have he : (rowMap v).val = y := congrArg Subtype.val e
  let := total_t1 (r+1)
  rw [← he]
  exact (twoModel r).fiber isClosed_singleton (frame v)

end Lists
end Strata

theorem firstStrata : StrataSpec.firstStrata := fun r _ => Strata.one_strata (r+1)

theorem secondStrata : StrataSpec.secondStrata := fun r _ => Strata.Lists.two_strata r

theorem firstFibers : StrataSpec.firstFibers := fun r _ => Strata.one_fibers (r+1)

theorem secondFibers : StrataSpec.secondFibers := fun r _ => Strata.Lists.two_fibers r

/-- Forget every live particle strictly below the top of the cone. -/
def firstFiberEquiv (r : ℕ) (y : Sph (r+1)) :
    ContinuousMap.HomotopyEquiv (StrictFiber (first r) y) (Intervals r) :=
  (Strata.one_fibers r y).choose

/-- The rectangle analogue, retaining the original positions of all full particles. -/
def secondFiberEquiv (r : ℕ) (y : Intervals (r+1)) :
    ContinuousMap.HomotopyEquiv (StrictFiber (second r) y)
      (StrictFiber (second r) (origin (r+1))) :=
  (Strata.Lists.two_fibers r y).choose

variable {r : ℕ}

lemma firstFiberEquiv_graph {y : Sph (r+1)} (x : StrictFiber (first r) y) :
    particles horizontal r (firstFiberEquiv r y x).val = tops x.val :=
  (Strata.one_fibers r y).choose_spec.1 x

lemma secondFiberEquiv_graph {y : Intervals (r+1)} (x : StrictFiber (second r) y) :
    particles plane r (secondFiberEquiv r y x).val = tops x.val :=
  (Strata.Lists.two_fibers r y).choose_spec.1 x

lemma firstFiberEquiv_inv_graph {y : Sph (r+1)} (x : StrictFiber (first r) y)
    (a : Intervals r) :
    particles horizontal r ((firstFiberEquiv r y).invFun a).val =
      Prod.map leftSpan id '' particles horizontal r a.val ∪
      Prod.map (fun _ => rightSpan) id '' moving x.val :=
  (Strata.one_fibers r y).choose_spec.2 x a

lemma secondFiberEquiv_inv_graph {y : Intervals (r+1)} (x : StrictFiber (second r) y)
    (a : StrictFiber (second r) (origin (r+1))) :
    particles plane r ((secondFiberEquiv r y).invFun a).val =
      Prod.map (Prod.map leftSpan id) id '' particles plane r a.val ∪
      Prod.map (Prod.map (fun _ => rightSpan) id) id '' moving x.val :=
  (Strata.Lists.two_fibers r y).choose_spec.2 x a

lemma firstFiberEquiv_pack (u : horizontal.Raw (pole r)) {y : Sph (r+1)}
    (h : first r (horizontal.pack _ u) = y) :
    survivors r (firstFiberEquiv r y ⟨horizontal.pack _ u,h⟩).val =
      {z ∈ horizontal.graph _ u | z.2.2 = 1} :=
  firstFiberEquiv_graph ⟨horizontal.pack _ u,h⟩

lemma secondFiberEquiv_pack (u : plane.Raw (pole r)) {y : Intervals (r+1)}
    (h : second r (plane.pack _ u) = y) :
    particles plane r (secondFiberEquiv r y ⟨plane.pack _ u,h⟩).val =
      {z ∈ plane.graph _ u | z.2.2 = 1} :=
  secondFiberEquiv_graph ⟨plane.pack _ u,h⟩

end IndexGeometry.TOP05.JamesApproximation.May
