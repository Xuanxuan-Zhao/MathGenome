import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PointedCWDominance
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopicAttachments

/-! The telescope proof of CW domination, with the marked ray retained. -/

open Set Topology P202.Cellular P202Specs.Topology
open scoped unitInterval NNReal

universe u v i

noncomputable section

namespace KTheoryFoundations.Topology
namespace PointedTelescope

variable {J : Type i} {X : J → Type u} [∀ j, TopologicalSpace (X j)]
  {s : J → J}

/-- The two ends of each strip are attached according to the diagram. -/
inductive Glue (d : ∀ j, C(X j, X (s j))) : (Σ j, X j × I) → (Σ j, X j × I) → Prop
  | step (j : J) (x : X j) : Glue d ⟨j, (x, 1)⟩ ⟨s j, (d j x, 0)⟩

abbrev Space (d : ∀ j, C(X j, X (s j))) := Quot (Glue d)

variable (d : ∀ j, C(X j, X (s j)))

def strip (j : J) : C(X j × I, Space d) :=
  ⟨fun p => Quot.mk _ ⟨j, p⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

@[simp] theorem strip_one (j : J) (x : X j) :
    strip d j (x, 1) = strip d (s j) (d j x, 0) := Quot.sound (.step j x)

theorem continuous_iff_strips {Y : Type v} [TopologicalSpace Y] {f : Space d → Y} :
    Continuous f ↔ ∀ j, Continuous (f ∘ strip d j) := by
  rw [(isQuotientMap_quot_mk (r := Glue d)).continuous_iff, continuous_sigma_iff]
  rfl

/-- Collapsing the marked line from the outset is convenient for the
telescope comparisons, which can move points along that line. -/
inductive GlueMarked (m : ∀ j, X j) : (Σ j, X j × I) → (Σ j, X j × I) → Prop
  | step (j : J) (x : X j) : GlueMarked m ⟨j, (x, 1)⟩ ⟨s j, (d j x, 0)⟩
  | mark (j k : J) (t r : I) : GlueMarked m ⟨j, (m j, t)⟩ ⟨k, (m k, r)⟩

abbrev Marked (m : ∀ j, X j) := Quot (GlueMarked d m)

variable (m : ∀ j, X j)

def imageStrip (j : J) : C(X j × I, Marked d m) :=
  ⟨fun p => Quot.mk _ ⟨j, p⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

@[simp] theorem imageStrip_one (j : J) (x : X j) :
    imageStrip d m j (x, 1) = imageStrip d m (s j) (d j x, 0) :=
  Quot.sound (.step j x)

def markedPoint (j : J) : Marked d m := imageStrip d m j (m j, 0)

theorem imageStrip_mark (j k : J) (t : I) :
    imageStrip d m j (m j, t) = markedPoint d m k :=
  Quot.sound (.mark j k t 0)

variable {Y : Type v} [TopologicalSpace Y]

def descend (F : ∀ j, C(X j × I, Y))
    (step : ∀ j x, F j (x, 1) = F (s j) (d j x, 0)) : C(Space d, Y) where
  toFun := Quot.lift (fun p => F p.1 p.2) (by
    intro p q h
    cases h with | step j x => exact step j x)
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun j => (F j).continuous)

@[simp] theorem descend_strip (F : ∀ j, C(X j × I, Y))
    (step : ∀ j x, F j (x, 1) = F (s j) (d j x, 0)) (j : J) (p : X j × I) :
    descend d F step (strip d j p) = F j p := rfl

def descendMarked (y : Y) (F : ∀ j, C(X j × I, Y))
    (step : ∀ j x, F j (x, 1) = F (s j) (d j x, 0))
    (fix : ∀ j t, F j (m j, t) = y) : C(Marked d m, Y) where
  toFun := Quot.lift (fun p => F p.1 p.2) (by
    intro p q h
    cases h with
    | step j x => exact step j x
    | mark j k t r => exact (fix j t).trans (fix k r).symm)
  continuous_toFun := continuous_quot_lift _ (continuous_sigma fun j => (F j).continuous)

@[simp] theorem descendMarked_strip (y : Y) (F : ∀ j, C(X j × I, Y))
    (step : ∀ j x, F j (x, 1) = F (s j) (d j x, 0))
    (fix : ∀ j t, F j (m j, t) = y) (j : J) (p : X j × I) :
    descendMarked d m y F step fix (imageStrip d m j p) = F j p := rfl

def pointedDescend (j₀ : J) (y : Y) (F : ∀ j, C(X j × I, Y))
    (step : ∀ j x, F j (x, 1) = F (s j) (d j x, 0))
    (fix : ∀ j t, F j (m j, t) = y) :
    PointedMap (Marked d m) Y (markedPoint d m j₀) y :=
  ⟨descendMarked d m y F step fix, fix j₀ 0⟩

@[simp] theorem pointedDescend_strip (j₀ : J) (y : Y) (F : ∀ j, C(X j × I, Y))
    (step : ∀ j x, F j (x, 1) = F (s j) (d j x, 0))
    (fix : ∀ j t, F j (m j, t) = y) (j : J) (p : X j × I) :
    (pointedDescend d m j₀ y F step fix).map (imageStrip d m j p) = F j p := rfl

/-- Descent of a homotopy that is compatible at stage boundaries and
constant on the markings. The exponential law supplies joint continuity. -/
def markedHomotopy {j₀ : J} {y : Y}
    {f g : PointedMap (Marked d m) Y (markedPoint d m j₀) y}
    (F : ∀ j, C(I × (X j × I), Y))
    (step : ∀ j x t, F j (t, (x, 1)) = F (s j) (t, (d j x, 0)))
    (fix : ∀ j t r, F j (t, (m j, r)) = y)
    (zero : ∀ j p, F j (0, p) = f.map (imageStrip d m j p))
    (one : ∀ j p, F j (1, p) = g.map (imageStrip d m j p)) :
    f.BasedHomotopy g := by
  let curried : ∀ j, C(X j × I, C(I, Y)) :=
    fun j => ContinuousMap.curry ((F j).comp ⟨Prod.swap, continuous_swap⟩)
  let K := descendMarked d m (ContinuousMap.const I y) curried
    (fun j x => by ext t; exact step j x t)
    (fun j r => by ext t; exact fix j t r)
  exact
    { toFun := fun p => K p.2 p.1
      continuous_toFun := (ContinuousMap.continuous_uncurry_of_continuous K).comp continuous_swap
      map_zero_left := fun q => Quot.inductionOn q fun ⟨j, p⟩ => zero j p
      map_one_left := fun q => Quot.inductionOn q fun ⟨j, p⟩ => one j p
      prop' := by
        intro t q hq
        have h : q = markedPoint d m j₀ := mem_singleton_iff.mp hq
        subst q
        exact (fix j₀ t 0).trans f.point.symm }


def reverseEquivalence {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} {b : B} (e : PointedHomotopyEquivalence A B a b) :
    PointedHomotopyEquivalence B A b a :=
  ⟨e.backward, e.forward, e.right, e.left⟩

private def sandwich {A B C D : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] {a : A} {b : B} {c : C} {e : D}
    {f g : PointedMap B C b c} (H : f.BasedHomotopy g)
    (l : PointedMap A B a b) (r : PointedMap C D c e) :
    ((r.comp f).comp l).BasedHomotopy ((r.comp g).comp l) where
  toHomotopy := (ContinuousMap.Homotopy.refl r.map).comp (H.toHomotopy.compContinuousMap l.map)
  prop' t x hx := by
    have hxl : l.map x = b := (congrArg l.map (mem_singleton_iff.mp hx)).trans l.point
    exact congrArg r.map (H.prop' t (l.map x) (mem_singleton_iff.mpr hxl))

def composeEquivalence {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {a : A} {b : B} {c : C}
    (e : PointedHomotopyEquivalence A B a b) (k : PointedHomotopyEquivalence B C b c) :
    PointedHomotopyEquivalence A C a c :=
  ⟨k.forward.comp e.forward, e.backward.comp k.backward,
    (sandwich k.left e.forward e.backward).trans e.left,
    (sandwich e.right k.backward k.forward).trans k.right⟩

/-- Clamping a real coordinate makes the two-strip parametrization continuous
even past the ends of the strips. -/
private def clamp : C(ℝ, I) :=
  ⟨fun r => ⟨max 0 (min 1 r), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _⟩

@[simp] private theorem clamp_val (t : I) : clamp (t : ℝ) = t := by
  apply Subtype.ext
  change max 0 (min 1 (t : ℝ)) = (t : ℝ)
  rw [min_eq_right t.2.2, max_eq_right t.2.1]

private theorem clamp_of_ge_one {r : ℝ} (h : 1 ≤ r) : clamp r = 1 := by
  apply Subtype.ext
  change max 0 (min 1 r) = 1
  rw [min_eq_left h, max_eq_right zero_le_one]

@[simp] private theorem clamp_zero : clamp 0 = 0 := clamp_val 0
@[simp] private theorem clamp_one : clamp 1 = 1 := clamp_val 1

section TwoStrips

variable {A : Type u} [TopologicalSpace A] {B : Type v} [TopologicalSpace B]
    (F G : C(A × I, B))

def twoStrips (h : ∀ x, F (x, 1) = G (x, 0)) : C(A × ℝ, B) where
  toFun p := if p.2 ≤ 1 then F (p.1, clamp p.2) else G (p.1, clamp (p.2 - 1))
  continuous_toFun := by
    apply Continuous.if
    · intro p hp
      have he : p.2 = 1 := by
        have hh := frontier_le_subset_eq (f := fun p : A × ℝ => p.2)
          (g := fun _ => (1 : ℝ)) continuous_snd continuous_const hp
        exact hh
      simp [he, h]
    · exact F.continuous.comp (continuous_fst.prodMk (clamp.continuous.comp continuous_snd))
    · exact G.continuous.comp (continuous_fst.prodMk
        (clamp.continuous.comp (continuous_snd.sub continuous_const)))

theorem twoStrips_left (h : ∀ x, F (x, 1) = G (x, 0)) (x : A) {r : ℝ}
    (hr : r ≤ 1) : twoStrips F G h (x, r) = F (x, clamp r) := ite_eq_left hr

theorem twoStrips_right (h : ∀ x, F (x, 1) = G (x, 0)) (x : A) {r : ℝ}
    (hr : 1 ≤ r) : twoStrips F G h (x, r) = G (x, clamp (r - 1)) := by
  rcases hr.eq_or_lt with rfl | hh
  · simpa only [twoStrips_left F G h x le_rfl, clamp_one, sub_self, clamp_zero] using h x
  · exact ite_eq_right (not_le.mpr hh)

end TwoStrips

section Alternating

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} {b : B} (r : PointedMap A B a b) (k : PointedMap B A b a)

@[reducible] private def alternatingStage : ℕ × Bool → Type u
  | (_, false) => A
  | (_, true) => B

local instance alternatingTopology (i : ℕ × Bool) :
    TopologicalSpace (alternatingStage (A := A) (B := B) i) := by
  obtain ⟨n, i⟩ := i
  cases i
  · exact ‹TopologicalSpace A›
  · exact ‹TopologicalSpace B›

@[reducible] private def alternatingNext : ℕ × Bool → ℕ × Bool
  | (n, false) => (n, true)
  | (n, true) => (n + 1, false)

private def alternatingBond (i : ℕ × Bool) :
    C(alternatingStage (A := A) (B := B) i,
      alternatingStage (A := A) (B := B) (alternatingNext i)) := by
  obtain ⟨n, i⟩ := i
  cases i
  · exact r.map
  · exact k.map

private def alternatingMark (i : ℕ × Bool) :
    alternatingStage (A := A) (B := B) i := by
  obtain ⟨n, i⟩ := i
  cases i
  · exact a
  · exact b

private abbrev Alternating := Marked (alternatingBond r k) (alternatingMark (a := a) (b := b))

private def alternatingPoint : Alternating r k :=
  markedPoint (alternatingBond r k) alternatingMark (0, false)

private abbrev Sequential (h : PointedMap A A a a) :=
  Marked (s := Nat.succ) (fun _ : ℕ => h.map) (fun _ : ℕ => a)

private def sequentialPoint (h : PointedMap A A a a) : Sequential h :=
  markedPoint (fun _ : ℕ => h.map) (fun _ : ℕ => a) 0

private abbrev firstStrip (n : ℕ) : C(A × I, Alternating r k) :=
  imageStrip (alternatingBond r k) alternatingMark (n, false)

private abbrev secondStrip (n : ℕ) : C(B × I, Alternating r k) :=
  imageStrip (alternatingBond r k) alternatingMark (n, true)

private abbrev seqStrip (h : PointedMap A A a a) (n : ℕ) : C(A × I, Sequential h) :=
  imageStrip (fun _ : ℕ => h.map) (fun _ : ℕ => a) n

@[simp] private theorem firstStrip_one (n : ℕ) (x : A) :
    firstStrip r k n (x, 1) = secondStrip r k n (r.map x, 0) :=
  imageStrip_one (alternatingBond r k) alternatingMark (n, false) x

@[simp] private theorem secondStrip_one (n : ℕ) (x : B) :
    secondStrip r k n (x, 1) = firstStrip r k (n + 1) (k.map x, 0) :=
  imageStrip_one (alternatingBond r k) alternatingMark (n, true) x

@[simp] private theorem firstStrip_mark (n : ℕ) (t : I) :
    firstStrip r k n (a, t) = alternatingPoint r k :=
  imageStrip_mark (alternatingBond r k) alternatingMark (n, false) (0, false) t

@[simp] private theorem secondStrip_mark (n : ℕ) (t : I) :
    secondStrip r k n (b, t) = alternatingPoint r k :=
  imageStrip_mark (alternatingBond r k) alternatingMark (n, true) (0, false) t

@[simp] private theorem seqStrip_one (h : PointedMap A A a a) (n : ℕ) (x : A) :
    seqStrip h n (x, 1) = seqStrip h (n + 1) (h.map x, 0) :=
  imageStrip_one (fun _ : ℕ => h.map) (fun _ : ℕ => a) n x

@[simp] private theorem seqStrip_mark (h : PointedMap A A a a) (n : ℕ) (t : I) :
    seqStrip h n (a, t) = sequentialPoint h :=
  imageStrip_mark (fun _ : ℕ => h.map) (fun _ : ℕ => a) n 0 t

private def doubleStrip (n : ℕ) : C(A × ℝ, Alternating r k) :=
  twoStrips (firstStrip r k n)
    ((secondStrip r k n).comp ⟨Prod.map r.map id, r.map.continuous.prodMap continuous_id⟩)
    (firstStrip_one r k n)

private theorem doubleStrip_left (n : ℕ) (x : A) {t : ℝ} (ht : t ≤ 1) :
    doubleStrip r k n (x, t) = firstStrip r k n (x, clamp t) :=
  twoStrips_left _ _ _ _ ht

private theorem doubleStrip_right (n : ℕ) (x : A) {t : ℝ} (ht : 1 ≤ t) :
    doubleStrip r k n (x, t) = secondStrip r k n (r.map x, clamp (t - 1)) :=
  twoStrips_right _ _ _ _ ht

@[simp] private theorem doubleStrip_zero (n : ℕ) (x : A) :
    doubleStrip r k n (x, 0) = firstStrip r k n (x, 0) := by
  rw [doubleStrip_left r k n x zero_le_one, clamp_zero]

@[simp] private theorem doubleStrip_two (n : ℕ) (x : A) :
    doubleStrip r k n (x, 2) = firstStrip r k (n + 1) ((k.comp r).map x, 0) := by
  rw [doubleStrip_right r k n x (by norm_num)]
  have h : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h, clamp_one, secondStrip_one]
  rfl

@[simp] private theorem doubleStrip_mark (n : ℕ) (t : ℝ) :
    doubleStrip r k n (a, t) = alternatingPoint r k := by
  rcases le_total t 1 with ht | ht
  · rw [doubleStrip_left r k n a ht, firstStrip_mark]
  · rw [doubleStrip_right r k n a ht, r.point, secondStrip_mark]

private def blockIn : PointedMap (Sequential (k.comp r)) (Alternating r k)
    (sequentialPoint (k.comp r)) (alternatingPoint r k) :=
  pointedDescend _ _ 0 _ (fun n => (doubleStrip r k n).comp
    ⟨fun p => (p.1, 2 * (p.2 : ℝ)), by fun_prop⟩)
    (fun n x => by
      change doubleStrip r k n (x, 2 * 1) =
        doubleStrip r k (n + 1) ((k.comp r).map x, 2 * 0)
      rw [mul_one, mul_zero, doubleStrip_two, doubleStrip_zero])
    (fun n t => doubleStrip_mark r k n _)

@[simp] private theorem blockIn_strip (n : ℕ) (x : A) (t : I) :
    (blockIn r k).map (seqStrip (k.comp r) n (x, t)) = doubleStrip r k n (x, 2 * (t : ℝ)) :=
  rfl

private def blockOutStrip (i : ℕ × Bool) :
    C(alternatingStage (A := A) (B := B) i × I, Sequential (k.comp r)) := by
  obtain ⟨n, i⟩ := i
  cases i
  · exact seqStrip (k.comp r) n
  · exact (seqStrip (k.comp r) (n + 1)).comp
      ⟨fun p => (k.map p.1, 0), (k.map.continuous.comp continuous_fst).prodMk continuous_const⟩

private def blockOut : PointedMap (Alternating r k) (Sequential (k.comp r))
    (alternatingPoint r k) (sequentialPoint (k.comp r)) :=
  pointedDescend _ _ (0, false) _ (blockOutStrip r k)
    (by
      rintro ⟨n, i⟩ x
      cases i
      · change seqStrip (k.comp r) n (x, 1) = seqStrip (k.comp r) (n + 1) (_, 0)
        exact seqStrip_one (k.comp r) n x
      · rfl)
    (by
      rintro ⟨n, i⟩ t
      cases i
      · exact seqStrip_mark (k.comp r) n t
      · change seqStrip (k.comp r) (n + 1) (k.map b, 0) = _
        rw [k.point, seqStrip_mark])

@[simp] private theorem blockOut_first (n : ℕ) (x : A) (t : I) :
    (blockOut r k).map (firstStrip r k n (x, t)) = seqStrip (k.comp r) n (x, t) := rfl

@[simp] private theorem blockOut_second (n : ℕ) (x : B) (t : I) :
    (blockOut r k).map (secondStrip r k n (x, t)) = seqStrip (k.comp r) (n + 1) (k.map x, 0) :=
  rfl

private theorem blockOut_double (n : ℕ) (x : A) (t : ℝ) :
    (blockOut r k).map (doubleStrip r k n (x, t)) = seqStrip (k.comp r) n (x, clamp t) := by
  rcases le_total t 1 with ht | ht
  · rw [doubleStrip_left r k n x ht, blockOut_first]
  · rw [doubleStrip_right r k n x ht, blockOut_second, clamp_of_ge_one ht, seqStrip_one]
    rfl

/-- Move the time on the second strip towards its terminal end. -/
private def advance (u t : I) : I :=
  clamp ((t : ℝ) + (1 - (t : ℝ)) * (u : ℝ))

@[simp] private theorem advance_zero (t : I) : advance 0 t = t := by
  simp [advance]

@[simp] private theorem advance_one (t : I) : advance 1 t = 1 := by
  unfold advance
  have ht : (t : ℝ) + (1 - (t : ℝ)) * ((1 : I) : ℝ) = 1 := by
    change (t : ℝ) + (1 - (t : ℝ)) * 1 = 1
    ring
  rw [ht, clamp_one]

@[simp] private theorem advance_end (t : I) : advance t 1 = 1 := by simp [advance]
@[simp] private theorem advance_start (t : I) : advance t 0 = t := by simp [advance]

private theorem advance_continuous : Continuous (fun p : I × I => advance p.1 p.2) :=
  clamp.continuous.comp (by fun_prop)

private def blockHomotopyStrip (i : ℕ × Bool) :
    C(I × (alternatingStage (A := A) (B := B) i × I), Alternating r k) := by
  obtain ⟨n, i⟩ := i
  cases i
  · exact (doubleStrip r k n).comp
      ⟨fun p => (p.2.1, (1 + (p.1 : ℝ)) * (p.2.2 : ℝ)), by fun_prop⟩
  · exact (secondStrip r k n).comp
      ⟨fun p => (p.2.1, advance p.1 p.2.2), (continuous_fst.comp continuous_snd).prodMk
        (advance_continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩

private def blockLeft :
    ((PointedMap.id (sequentialPoint (k.comp r))).BasedHomotopy
      ((blockOut r k).comp (blockIn r k))) :=
  markedHomotopy _ _ (fun n => (seqStrip (k.comp r) n).comp ⟨
    fun p => (p.2.1, clamp ((1 + (p.1 : ℝ)) * (p.2.2 : ℝ))),
    (continuous_fst.comp continuous_snd).prodMk (clamp.continuous.comp (by fun_prop))⟩)
    (fun n x t => by
      change seqStrip (k.comp r) n (x, clamp ((1 + (t : ℝ)) * ((1 : I) : ℝ))) =
        seqStrip (k.comp r) (n + 1) (_, clamp ((1 + (t : ℝ)) * ((0 : I) : ℝ)))
      change seqStrip (k.comp r) n (x, clamp ((1 + (t : ℝ)) * 1)) =
        seqStrip (k.comp r) (n + 1) (_, clamp ((1 + (t : ℝ)) * 0))
      rw [mul_one, mul_zero, clamp_of_ge_one (by linarith [t.2.1]), clamp_zero, seqStrip_one])
    (fun n t u => seqStrip_mark (k.comp r) n _)
    (by
      rintro n ⟨x, t⟩
      change seqStrip (k.comp r) n (x, clamp ((1 + (0 : ℝ)) * (t : ℝ))) = _
      simp only [add_zero, one_mul, clamp_val]
      rfl)
    (by
      rintro n ⟨x, t⟩
      change seqStrip (k.comp r) n (x, clamp ((1 + (1 : ℝ)) * (t : ℝ))) =
        (blockOut r k).map ((blockIn r k).map (seqStrip (k.comp r) n (x, t)))
      rw [blockIn_strip, blockOut_double]
      norm_num)

private def blockRight :
    (PointedMap.id (alternatingPoint r k)).BasedHomotopy
      ((blockIn r k).comp (blockOut r k)) :=
  markedHomotopy _ _ (blockHomotopyStrip r k)
    (by
      rintro ⟨n, i⟩ x t
      cases i
      · change doubleStrip r k n (x, (1 + (t : ℝ)) * 1) =
          secondStrip r k n (r.map x, advance t 0)
        rw [mul_one, doubleStrip_right r k n x (by linarith [t.2.1]), advance_start]
        have h : 1 + (t : ℝ) - 1 = (t : ℝ) := by ring
        rw [h, clamp_val]
      · change secondStrip r k n (x, advance t 1) =
          doubleStrip r k (n + 1) (k.map x, (1 + (t : ℝ)) * 0)
        rw [advance_end, mul_zero, doubleStrip_zero, secondStrip_one])
    (by
      rintro ⟨n, i⟩ t u
      cases i
      · exact doubleStrip_mark r k n _
      · exact secondStrip_mark r k n _)
    (by
      rintro ⟨n, i⟩ ⟨x, t⟩
      cases i
      · change doubleStrip r k n (x, (1 + (0 : ℝ)) * (t : ℝ)) = firstStrip r k n (x, t)
        rw [add_zero, one_mul, doubleStrip_left r k n x t.2.2, clamp_val]
      · exact congrArg (fun t => secondStrip r k n (x, t)) (advance_zero t))
    (by
      rintro ⟨n, i⟩ ⟨x, t⟩
      cases i
      · change doubleStrip r k n (x, (1 + (1 : ℝ)) * (t : ℝ)) =
          (blockIn r k).map ((blockOut r k).map (firstStrip r k n (x, t)))
        rw [blockOut_first, blockIn_strip]
        norm_num
      · change secondStrip r k n (x, advance 1 t) =
          (blockIn r k).map ((blockOut r k).map (secondStrip r k n (x, t)))
        rw [blockOut_second, blockIn_strip, advance_one, secondStrip_one]
        change _ = doubleStrip r k (n + 1) (k.map x, 2 * 0)
        rw [mul_zero, doubleStrip_zero])

private def blockEquivalence :
    PointedHomotopyEquivalence (Sequential (k.comp r)) (Alternating r k)
      (sequentialPoint (k.comp r)) (alternatingPoint r k) :=
  ⟨blockIn r k, blockOut r k, (blockLeft r k).symm, (blockRight r k).symm⟩

private def tailInStrip (i : ℕ × Bool) :
    C(alternatingStage (A := B) (B := A) i × I, Alternating r k) := by
  obtain ⟨n, i⟩ := i
  cases i
  · exact secondStrip r k n
  · exact firstStrip r k (n + 1)

private def tailIn : PointedMap (Alternating k r) (Alternating r k)
    (alternatingPoint k r) (alternatingPoint r k) :=
  pointedDescend _ _ (0, false) _ (tailInStrip r k)
    (by
      rintro ⟨n, i⟩ x
      cases i
      · exact secondStrip_one r k n x
      · exact firstStrip_one r k (n + 1) x)
    (by
      rintro ⟨n, i⟩ t
      cases i
      · exact secondStrip_mark r k n t
      · exact firstStrip_mark r k (n + 1) t)

private def tailOutStrip (i : ℕ × Bool) :
    C(alternatingStage (A := A) (B := B) i × I, Alternating k r) := by
  obtain ⟨n, i⟩ := i
  cases i
  · cases n with
    | zero =>
      exact (firstStrip k r 0).comp
        ⟨fun p => (r.map p.1, 0), (r.map.continuous.comp continuous_fst).prodMk continuous_const⟩
    | succ n => exact secondStrip k r n
  · exact firstStrip k r n

private def tailOut : PointedMap (Alternating r k) (Alternating k r)
    (alternatingPoint r k) (alternatingPoint k r) :=
  pointedDescend _ _ (0, false) _ (tailOutStrip r k)
    (by
      rintro ⟨n, i⟩ x
      cases i
      · cases n with
        | zero => rfl
        | succ n => exact secondStrip_one k r n x
      · exact firstStrip_one k r n x)
    (by
      rintro ⟨n, i⟩ t
      cases i
      · cases n with
        | zero =>
          change firstStrip k r 0 (r.map a, 0) = _
          rw [r.point, firstStrip_mark]
        | succ n => exact secondStrip_mark k r n t
      · exact firstStrip_mark k r n t)

private theorem tailLeft :
    (tailOut r k).comp (tailIn r k) = PointedMap.id (alternatingPoint k r) := by
  have hm : ((tailOut r k).comp (tailIn r k)).map =
      (PointedMap.id (alternatingPoint k r)).map := by
    ext q
    refine Quot.inductionOn q ?_
    rintro ⟨⟨n, i⟩, p⟩
    cases i <;> rfl
  generalize ((tailOut r k).comp (tailIn r k)) = f at hm ⊢
  generalize PointedMap.id (alternatingPoint k r) = g at hm ⊢
  cases f
  cases g
  cases hm
  rfl

private def tailHomotopyStrip (i : ℕ × Bool) :
    C(I × (alternatingStage (A := A) (B := B) i × I), Alternating r k) := by
  obtain ⟨n, i⟩ := i
  cases i
  · cases n with
    | zero =>
      exact (firstStrip r k 0).comp ⟨fun p => (p.2.1, advance p.1 p.2.2),
        (continuous_fst.comp continuous_snd).prodMk
        (advance_continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))⟩
    | succ n => exact (firstStrip r k (n + 1)).comp ContinuousMap.snd
  · exact (secondStrip r k n).comp ContinuousMap.snd

private def tailRight :
    (PointedMap.id (alternatingPoint r k)).BasedHomotopy
      ((tailIn r k).comp (tailOut r k)) :=
  markedHomotopy _ _ (tailHomotopyStrip r k)
    (by
      rintro ⟨n, i⟩ x t
      cases i
      · cases n with
        | zero =>
          change firstStrip r k 0 (x, advance t 1) = secondStrip r k 0 (r.map x, 0)
          rw [advance_end, firstStrip_one]
        | succ n => exact firstStrip_one r k (n + 1) x
      · exact secondStrip_one r k n x)
    (by
      rintro ⟨n, i⟩ t u
      cases i
      · cases n with
        | zero => exact firstStrip_mark r k 0 _
        | succ n => exact firstStrip_mark r k (n + 1) _
      · exact secondStrip_mark r k n _)
    (by
      rintro ⟨n, i⟩ ⟨x, t⟩
      cases i
      · cases n with
        | zero => exact congrArg (fun t => firstStrip r k 0 (x, t)) (advance_zero t)
        | succ n => rfl
      · rfl)
    (by
      rintro ⟨n, i⟩ ⟨x, t⟩
      cases i
      · cases n with
        | zero =>
          change firstStrip r k 0 (x, advance 1 t) = secondStrip r k 0 (r.map x, 0)
          rw [advance_one, firstStrip_one]
        | succ n => rfl
      · rfl)

private def tailEquivalence :
    PointedHomotopyEquivalence (Alternating k r) (Alternating r k)
      (alternatingPoint k r) (alternatingPoint r k) :=
  ⟨tailIn r k, tailOut r k, tailLeft r k ▸
    ContinuousMap.HomotopyRel.refl _ _, (tailRight r k).symm⟩

/-- Interchanging the two maps leaves the pointed homotopy type of the
telescope of their composite invariant. -/
private def swapEquivalence :
    PointedHomotopyEquivalence (Sequential (k.comp r)) (Sequential (r.comp k))
      (sequentialPoint (k.comp r)) (sequentialPoint (r.comp k)) :=
  composeEquivalence (blockEquivalence r k)
    (composeEquivalence (reverseEquivalence (tailEquivalence r k))
      (reverseEquivalence (blockEquivalence k r)))

end Alternating

section RayPasting

variable {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]

private def raySegment (n : ℕ) : Set ℝ≥0 := {t | (n : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ n + 1}

private theorem raySegment_closed (n : ℕ) : IsClosed (raySegment n) :=
  (isClosed_le continuous_const NNReal.continuous_coe).inter
    (isClosed_le NNReal.continuous_coe continuous_const)

private theorem raySegment_locallyFinite : LocallyFinite raySegment := by
  intro t
  obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
  refine ⟨(fun u : ℝ≥0 => (u : ℝ)) ⁻¹' Iio (N : ℝ),
    (isOpen_Iio.preimage NNReal.continuous_coe).mem_nhds hN, ?_⟩
  apply (Set.finite_lt_nat N).subset
  rintro n ⟨v, hv, hv'⟩
  have h := lt_of_le_of_lt hv.1 hv'
  exact_mod_cast h

private theorem self_floor_mem_segment (t : ℝ≥0) : t ∈ raySegment ⌊(t : ℝ)⌋₊ :=
  ⟨Nat.floor_le t.2, by
    exact le_of_lt (by simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t : ℝ))⟩

private def rayValue (F : ℕ → C(A × I, B)) (p : A × ℝ≥0) : B :=
  let n := Nat.floor p.2.val
  F n (p.1, clamp (p.2.val - (n : ℝ)))

/-- Glue continuous strips end to end along the nonnegative real ray. -/
private def pasteAlongRay (F : ℕ → C(A × I, B))
    (h : ∀ n x, F n (x, 1) = F (n + 1) (x, 0)) : C(A × ℝ≥0, B) := by
  let P := rayValue F
  have onSegment (n : ℕ) (p : A × ℝ≥0) (hp : p.2 ∈ raySegment n) :
      P p = F n (p.1, clamp ((p.2 : ℝ) - (n : ℝ))) := by
    rcases lt_or_eq_of_le hp.2 with hl | he
    · have hf : ⌊(p.2 : ℝ)⌋₊ = n := (Nat.floor_eq_iff p.2.2).mpr
        ⟨hp.1, hl⟩
      simp [P, rayValue, hf]
    · have hf : ⌊(p.2 : ℝ)⌋₊ = n + 1 := by
        rw [he, ← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast]
      have hsub : (n : ℝ) + 1 - n = 1 := by ring
      unfold P rayValue
      change F (Nat.floor p.2.val) (p.1, clamp (p.2.val - (Nat.floor p.2.val : ℝ))) =
        F n (p.1, clamp (p.2.val - (n : ℝ)))
      rw [show Nat.floor p.2.val = n + 1 from hf, show p.2.val = n + 1 from he]
      simp only [Nat.cast_add, Nat.cast_one, sub_self, clamp_zero, hsub, clamp_one]
      exact (h n p.1).symm
  refine ⟨P, (raySegment_locallyFinite.preimage_continuous continuous_snd).continuous ?_
    (fun n => (raySegment_closed n).preimage continuous_snd) ?_⟩
  · exact Set.eq_univ_of_forall fun p => mem_iUnion.mpr ⟨_, self_floor_mem_segment p.2⟩
  · intro n
    refine ((F n).continuous.comp (continuous_fst.prodMk (clamp.continuous.comp
      ((NNReal.continuous_coe.comp continuous_snd).sub (continuous_const (y := (n : ℝ))))))).continuousOn.congr ?_
    exact fun p hp => onSegment n p hp

private theorem pasteAlongRay_value (F : ℕ → C(A × I, B)) (h) (p : A × ℝ≥0) :
    pasteAlongRay F h p = rayValue F p := rfl

private theorem pasteAlongRay_apply (F : ℕ → C(A × I, B)) (h)
    (n : ℕ) (x : A) (t : I) :
    pasteAlongRay F h (x, ⟨(n : ℝ) + (t : ℝ), add_nonneg (Nat.cast_nonneg n) t.2.1⟩) = F n (x, t) := by
  rw [pasteAlongRay_value]
  unfold rayValue
  dsimp only
  by_cases ht : t = 1
  · subst t
    change F (Nat.floor ((n : ℝ) + 1))
      (x, clamp ((n : ℝ) + 1 - (Nat.floor ((n : ℝ) + 1) : ℝ))) = _
    rw [← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast, sub_self, clamp_zero, h]
  · have hf : ⌊(n : ℝ) + (t : ℝ)⌋₊ = n := (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg n) t.2.1)).mpr
        ⟨by linarith [t.2.1], by
          have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun he => ht (Subtype.ext he))
          linarith⟩
    rw [show Nat.floor ((n : ℝ) + t.val) = n from hf, add_sub_cancel_left, clamp_val]

end RayPasting

section Identity

variable {A : Type u} [TopologicalSpace A] (a : A)

private def identityRay : C(A × ℝ≥0, Sequential (PointedMap.id a)) :=
  pasteAlongRay (seqStrip (PointedMap.id a)) (seqStrip_one (PointedMap.id a))

private def identityOut : PointedMap (Sequential (PointedMap.id a)) A
    (sequentialPoint (PointedMap.id a)) a :=
  pointedDescend _ _ 0 a (fun _ => ContinuousMap.fst) (fun _ _ => rfl) (fun _ _ => rfl)

private def identityIn : PointedMap A (Sequential (PointedMap.id a)) a
    (sequentialPoint (PointedMap.id a)) :=
  ⟨(seqStrip (PointedMap.id a) 0).comp ⟨fun x => (x, 0),
    continuous_id.prodMk continuous_const⟩, rfl⟩

private def identityDeformation :
    ((identityIn a).comp (identityOut a)).BasedHomotopy
      (PointedMap.id (sequentialPoint (PointedMap.id a))) :=
  markedHomotopy _ _
    (fun n => (identityRay a).comp
      ⟨fun p => (p.2.1, ⟨(p.1 : ℝ) * ((n : ℝ) + (p.2.2 : ℝ)),
          mul_nonneg p.1.2.1 (add_nonneg (Nat.cast_nonneg n) p.2.2.2.1)⟩),
        (continuous_fst.comp continuous_snd).prodMk (by fun_prop)⟩)
    (fun n x t => by
      change identityRay a (x, ⟨(t : ℝ) * (n + 1), _⟩) =
        identityRay a (x, ⟨(t : ℝ) * (((n + 1 : ℕ) : ℝ) + 0), _⟩)
      congr 2
      apply Subtype.ext
      push_cast
      ring)
    (fun n t s => by
      let h : ℝ≥0 := ⟨(t : ℝ) * (n + (s : ℝ)), mul_nonneg t.2.1 (add_nonneg (Nat.cast_nonneg n) s.2.1)⟩
      let j := ⌊(h : ℝ)⌋₊
      change pasteAlongRay (seqStrip (PointedMap.id a)) (seqStrip_one (PointedMap.id a)) (a, h) = _
      erw [pasteAlongRay_value]
      change seqStrip (PointedMap.id a) j (a, clamp ((h : ℝ) - (j : ℝ))) = _
      rw [seqStrip_mark])
    (by
      rintro n ⟨x, t⟩
      change identityRay a (x, ⟨0 * (n + (t : ℝ)), _⟩) = seqStrip (PointedMap.id a) 0 (x, 0)
      have hr : (⟨0 * ((n : ℝ) + (t : ℝ)), by simp⟩ : ℝ≥0) =
          ⟨((0 : ℕ) : ℝ) + ((0 : I) : ℝ), add_nonneg (Nat.cast_nonneg 0) ((0 : I).2.1)⟩ := by
        apply Subtype.ext
        simp
      rw [hr]
      exact pasteAlongRay_apply _ _ 0 x 0)
    (by
      rintro n ⟨x, t⟩
      change identityRay a (x, ⟨1 * (n + (t : ℝ)), _⟩) = seqStrip (PointedMap.id a) n (x, t)
      have hr : (⟨1 * ((n : ℝ) + (t : ℝ)), mul_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg n) t.2.1)⟩ : ℝ≥0) =
          ⟨(n : ℝ) + (t : ℝ), add_nonneg (Nat.cast_nonneg n) t.2.1⟩ := Subtype.ext (one_mul _)
      rw [hr]
      exact pasteAlongRay_apply _ _ n x t)

private def identityEquivalence :
    PointedHomotopyEquivalence (Sequential (PointedMap.id a)) A
      (sequentialPoint (PointedMap.id a)) a :=
  ⟨identityOut a, identityIn a, identityDeformation a, ContinuousMap.HomotopyRel.refl _ _⟩

end Identity

section Square

open P202.Topology.DiskCylinder P202.Attachments

private def intervalDisk : C(I, Disk 1) :=
  ⟨fun t => (parametrization 0).symm
    (⟨0, by simp [P202.Cellular.Disk, Metric.mem_closedBall]⟩, t),
    (parametrization 0).symm.continuous.comp (continuous_const.prodMk continuous_id)⟩

private theorem intervalDisk_coord (t : I) : (parametrization 0 (intervalDisk t)).2 = t :=
  congrArg Prod.snd ((parametrization 0).apply_symm_apply _)

private theorem disk_zero_norm (x : Disk 0) : ‖x.1‖ = 0 := by
  rw [Subsingleton.elim x.1 0, norm_zero]

private theorem disk_one_boundary (x : Disk 1) :
    ‖x.1‖ = 1 ↔ (parametrization 0 x).2 = 0 ∨ (parametrization 0 x).2 = 1 := by
  rw [parametrization_boundary, disk_zero_norm]
  simp

private def squareSqueeze : C(I × (I × I), I × I) :=
  ⟨fun p =>
    let q := cylinderSqueeze 1 (p.1, p.2.1, intervalDisk p.2.2)
    (q.1, (parametrization 0 q.2).2),
    by
      have hc : Continuous (fun p : I × (I × I) =>
          cylinderSqueeze 1 (p.1, p.2.1, intervalDisk p.2.2)) :=
        (cylinderSqueeze 1).continuous.comp (continuous_fst.prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            (intervalDisk.continuous.comp (continuous_snd.comp continuous_snd))))
      exact (continuous_fst.comp hc).prodMk
        (continuous_snd.comp ((parametrization 0).continuous.comp (continuous_snd.comp hc)))⟩

@[simp] private theorem squareSqueeze_start (p : I × I) : squareSqueeze (0, p) = p := by
  change (let q := cylinderSqueeze 1 (0, p.1, intervalDisk p.2)
    ; (q.1, (parametrization 0 q.2).2)) = p
  rw [cylinderSqueeze_zero]
  exact Prod.ext rfl (intervalDisk_coord p.2)

private theorem squareSqueeze_fixed (t : I) (p : I × I)
    (h : p.1 = 0 ∨ p.2 = 0 ∨ p.2 = 1) : squareSqueeze (t, p) = p := by
  have hf : ((p.1, intervalDisk p.2) : I × Disk 1).1 = 0 ∨ ‖(intervalDisk p.2).1‖ = 1 := by
    simpa only [disk_one_boundary, intervalDisk_coord] using h
  change (let q := cylinderSqueeze 1 (t, p.1, intervalDisk p.2)
    ; (q.1, (parametrization 0 q.2).2)) = p
  rw [cylinderSqueeze_fixed 1 t _ hf]
  exact Prod.ext rfl (intervalDisk_coord p.2)

private theorem squareSqueeze_lands (p : I × I) :
    (squareSqueeze (1, p)).1 = 0 ∨ (squareSqueeze (1, p)).2 = 0 ∨
      (squareSqueeze (1, p)).2 = 1 := by
  unfold squareSqueeze
  exact (cylinderSqueeze_lands 1 (p.1, intervalDisk p.2)).imp id
    ((disk_one_boundary _).mp)

private abbrev SquareBoundary := {p : I × I // p.1 = 0 ∨ p.2 = 0 ∨ p.2 = 1}

private def squareRetract : C(I × I, SquareBoundary) :=
  ⟨fun p => ⟨squareSqueeze (1, p), squareSqueeze_lands p⟩,
    (squareSqueeze.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

variable {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    (L M R : C(A × I, B)) (h0 : ∀ x, M (x, 0) = L (x, 0))
    (h1 : ∀ x, M (x, 1) = R (x, 0))

/-- Paste the maps on the three edges of the square retraction. -/
private def onSquareBoundary : C(A × SquareBoundary, B) := by
  let F : A × SquareBoundary → B := fun p =>
    if p.2.1.1 = 0 then M (p.1, p.2.1.2)
    else if p.2.1.2 = 0 then L (p.1, p.2.1.1) else R (p.1, p.2.1.1)
  have left (p : A × SquareBoundary) (hp : p.2.1.2 = 0) :
      F p = L (p.1, p.2.1.1) := by
    by_cases ht : p.2.1.1 = 0 <;> simp [F, ht, hp, h0]
  have middle (p : A × SquareBoundary) (hp : p.2.1.1 = 0) :
      F p = M (p.1, p.2.1.2) := by simp [F, hp]
  have right (p : A × SquareBoundary) (hp : p.2.1.2 = 1) :
      F p = R (p.1, p.2.1.1) := by
    by_cases ht : p.2.1.1 = 0 <;> simp [F, ht, hp, h1]
  let S : Set (A × SquareBoundary) := {p | p.2.1.1 = 0}
  let T : Set (A × SquareBoundary) := {p | p.2.1.2 = 0}
  let U : Set (A × SquareBoundary) := {p | p.2.1.2 = 1}
  have ct : Continuous (fun p : A × SquareBoundary => p.2.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have cu : Continuous (fun p : A × SquareBoundary => p.2.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have hs : IsClosed S := isClosed_eq ct continuous_const
  have ht : IsClosed T := isClosed_eq cu continuous_const
  have hu : IsClosed U := isClosed_eq cu continuous_const
  have hS : ContinuousOn F S :=
    (M.continuous.comp (continuous_fst.prodMk cu)).continuousOn.congr middle
  have hT : ContinuousOn F T :=
    (L.continuous.comp (continuous_fst.prodMk ct)).continuousOn.congr left
  have hU : ContinuousOn F U :=
    (R.continuous.comp (continuous_fst.prodMk ct)).continuousOn.congr right
  have cover : S ∪ (T ∪ U) = univ := Set.eq_univ_of_forall fun p => p.2.2
  exact ⟨F, continuousOn_univ.mp (cover ▸ hS.union_of_isClosed
    (hT.union_of_isClosed hU ht hu) hs (ht.union hu))⟩

private theorem squareBoundary_bottom (x : A) (t : I) (hp) :
    onSquareBoundary L M R h0 h1 (x, ⟨(0, t), hp⟩) = M (x, t) := by
  simp [onSquareBoundary]

private theorem squareBoundary_left (x : A) (t : I) (hp) :
    onSquareBoundary L M R h0 h1 (x, ⟨(t, 0), hp⟩) = L (x, t) := by
  by_cases ht : t = 0 <;> simp [onSquareBoundary, ht, h0]

private theorem squareBoundary_right (x : A) (t : I) (hp) :
    onSquareBoundary L M R h0 h1 (x, ⟨(t, 1), hp⟩) = R (x, t) := by
  by_cases ht : t = 0 <;> simp [onSquareBoundary, ht, h1]

end Square

section Track

variable {A : Type u} [TopologicalSpace A] {a : A}

private abbrev TrackPieces (A : Type u) := (ℕ × A) ⊕ (Σ _ : ℕ, A × (I × I))

/-- The product strips in a common track have an extra parameter for
the homotopy of the attaching maps. Both ends land on the stage copies. -/
private inductive TrackGlue (H : C(I × A, A)) (a : A) :
    TrackPieces A → TrackPieces A → Prop
  | bottom (n : ℕ) (x : A) (t : I) :
      TrackGlue H a (.inr ⟨n, (x, t, 0)⟩) (.inl (n, x))
  | top (n : ℕ) (x : A) (t : I) :
      TrackGlue H a (.inr ⟨n, (x, t, 1)⟩) (.inl (n + 1, H (t, x)))
  | markStage (n : ℕ) : TrackGlue H a (.inl (n, a)) (.inl (0, a))
  | markStrip (n : ℕ) (t s : I) :
      TrackGlue H a (.inr ⟨n, (a, t, s)⟩) (.inl (0, a))

private abbrev Track (H : C(I × A, A)) (a : A) := Quot (TrackGlue H a)

variable (H : C(I × A, A))

private def trackStage (n : ℕ) : C(A, Track H a) :=
  ⟨fun x => Quot.mk _ (.inl (n, x)),
    continuous_quot_mk.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))⟩

private def trackStrip (n : ℕ) : C(A × (I × I), Track H a) :=
  ⟨fun p => Quot.mk _ (.inr ⟨n, p⟩),
    continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)⟩

private def trackPoint : Track H a := trackStage H 0 a

@[simp] private theorem trackStrip_bottom (n : ℕ) (x : A) (t : I) :
    trackStrip (a := a) H n (x, t, 0) = trackStage H n x :=
  Quot.sound (.bottom n x t)

@[simp] private theorem trackStrip_top (n : ℕ) (x : A) (t : I) :
    trackStrip (a := a) H n (x, t, 1) = trackStage H (n + 1) (H (t, x)) :=
  Quot.sound (.top n x t)

@[simp] private theorem trackStage_mark (n : ℕ) :
    trackStage H n a = trackPoint H (a := a) := Quot.sound (.markStage n)

@[simp] private theorem trackStrip_mark (n : ℕ) (t s : I) :
    trackStrip H n (a, t, s) = trackPoint H (a := a) := Quot.sound (.markStrip n t s)

variable {B : Type v} [TopologicalSpace B]

private def trackDescend (V : ℕ → C(A, B)) (F : ℕ → C(A × (I × I), B)) (b : B)
    (h0 : ∀ n x t, F n (x, t, 0) = V n x)
    (h1 : ∀ n x t, F n (x, t, 1) = V (n + 1) (H (t, x)))
    (hv : ∀ n, V n a = b) (hf : ∀ n t s, F n (a, t, s) = b) : C(Track H a, B) where
  toFun := Quot.lift (Sum.elim (fun p => V p.1 p.2) (fun p => F p.1 p.2)) (by
    intro p q hpq
    cases hpq with
    | bottom n x t => exact h0 n x t
    | top n x t => exact h1 n x t
    | markStage n => exact (hv n).trans (hv 0).symm
    | markStrip n t s => exact (hf n t s).trans (hv 0).symm)
  continuous_toFun := continuous_quot_lift _
    ((continuous_prod_of_discrete_left.mpr (fun n => (V n).continuous)).sumElim
      (continuous_sigma fun n => (F n).continuous))

private def trackHomotopy {b : B} {f g : PointedMap (Track H a) B (trackPoint H) b}
    (V : ℕ → C(I × A, B)) (F : ℕ → C(I × (A × (I × I)), B))
    (h0 : ∀ n x t s, F n (s, x, t, 0) = V n (s, x))
    (h1 : ∀ n x t s, F n (s, x, t, 1) = V (n + 1) (s, H (t, x)))
    (hv : ∀ n s, V n (s, a) = b) (hf : ∀ n t s u, F n (u, a, t, s) = b)
    (v0 : ∀ n x, V n (0, x) = f.map (trackStage H n x))
    (v1 : ∀ n x, V n (1, x) = g.map (trackStage H n x))
    (f0 : ∀ n p, F n (0, p) = f.map (trackStrip H n p))
    (f1 : ∀ n p, F n (1, p) = g.map (trackStrip H n p)) :
    f.BasedHomotopy g := by
  let K := trackDescend H
    (fun n => ((V n).comp ContinuousMap.prodSwap).curry)
    (fun n => ((F n).comp ContinuousMap.prodSwap).curry)
    (ContinuousMap.const I b)
    (fun n x t => by ext s; exact h0 n x t s)
    (fun n x t => by ext s; exact h1 n x t s)
    (fun n => by ext s; exact hv n s)
    (fun n t s => by ext u; exact hf n t s u)
  exact
    { toFun := fun p => K p.2 p.1
      continuous_toFun := (ContinuousMap.continuous_uncurry_of_continuous K).comp continuous_swap
      map_zero_left := by
        intro q
        refine Quot.inductionOn q ?_
        intro p
        cases p with
        | inl p => exact v0 p.1 p.2
        | inr p => exact f0 p.1 p.2
      map_one_left := by
        intro q
        refine Quot.inductionOn q ?_
        intro p
        cases p with
        | inl p => exact v1 p.1 p.2
        | inr p => exact f1 p.1 p.2
      prop' := by
        intro t q hq
        rw [mem_singleton_iff.mp hq]
        exact (hv 0 t).trans f.point.symm }

private def orient (e : Bool) : C(I, I) :=
  if e then ⟨unitInterval.symm, unitInterval.continuous_symm⟩ else ContinuousMap.id I

@[simp] private theorem orient_involutive (e : Bool) (t : I) :
    orient e (orient e t) = t := by
  cases e <;> simp [orient]

variable (hH : ∀ t, H (t, a) = a)

private def endpointBond (e : Bool) : PointedMap A A a a :=
  ⟨H.comp ⟨fun x => (orient e 0, x), continuous_const.prodMk continuous_id⟩, hH _⟩

private def trackIn (e : Bool) :
    PointedMap (Sequential (endpointBond H hH e)) (Track H a)
      (sequentialPoint (endpointBond H hH e)) (trackPoint H) :=
  pointedDescend _ _ 0 _
    (fun n => (trackStrip H n).comp ⟨fun p => (p.1, orient e 0, p.2),
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)⟩)
    (fun n x => (trackStrip_top H n x (orient e 0)).trans (trackStrip_bottom H (n + 1) _ _).symm)
    (fun n t => trackStrip_mark H n _ t)

@[simp] private theorem trackIn_strip (e : Bool) (n : ℕ) (x : A) (t : I) :
    (trackIn H hH e).map (seqStrip (endpointBond H hH e) n (x, t)) =
      trackStrip H n (x, orient e 0, t) := rfl

private def endpointStage (e : Bool) (n : ℕ) : C(A, Sequential (endpointBond H hH e)) :=
  (seqStrip (endpointBond H hH e) n).comp
    ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩

private def edgeStart (e : Bool) (n : ℕ) : C(A × I, Sequential (endpointBond H hH e)) :=
  (endpointStage H hH e n).comp ContinuousMap.fst

private def edgeFinish (e : Bool) (n : ℕ) : C(A × I, Sequential (endpointBond H hH e)) :=
  (endpointStage H hH e (n + 1)).comp (H.comp
    ⟨fun p => (orient e p.2, p.1),
      ((orient e).continuous.comp continuous_snd).prodMk continuous_fst⟩)

private abbrev endpointBoundary (e : Bool) (n : ℕ) :=
  onSquareBoundary (edgeStart H hH e n) (seqStrip (endpointBond H hH e) n)
    (edgeFinish H hH e n) (fun _ => rfl) (seqStrip_one (endpointBond H hH e) n)

private def trackOutStrip (e : Bool) (n : ℕ) : C(A × (I × I), Sequential (endpointBond H hH e)) :=
  (endpointBoundary H hH e n).comp ⟨fun p =>
    (p.1, squareRetract (orient e p.2.1, p.2.2)),
    continuous_fst.prodMk (squareRetract.continuous.comp
      (((orient e).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))⟩

private theorem trackOutStrip_left (e : Bool) (n : ℕ) (x : A) (t : I) :
    trackOutStrip H hH e n (x, t, 0) = endpointStage H hH e n x := by
  have hs : squareRetract (orient e t, 0) =
      ⟨(orient e t, 0), Or.inr (Or.inl rfl)⟩ :=
    Subtype.ext (squareSqueeze_fixed 1 _ (Or.inr (Or.inl rfl)))
  change endpointBoundary H hH e n (x, squareRetract (orient e t, 0)) = _
  rw [hs]
  exact squareBoundary_left _ _ _ _ _ _ _ _

private theorem trackOutStrip_right (e : Bool) (n : ℕ) (x : A) (t : I) :
    trackOutStrip H hH e n (x, t, 1) = endpointStage H hH e (n + 1) (H (t, x)) := by
  have hs : squareRetract (orient e t, 1) =
      ⟨(orient e t, 1), Or.inr (Or.inr rfl)⟩ :=
    Subtype.ext (squareSqueeze_fixed 1 _ (Or.inr (Or.inr rfl)))
  change endpointBoundary H hH e n (x, squareRetract (orient e t, 1)) = _
  rw [hs]
  dsimp only [endpointBoundary]
  erw [squareBoundary_right]
  change endpointStage H hH e (n + 1) (H (orient e (orient e t), x)) = _
  rw [orient_involutive]

private theorem trackOutStrip_bottom (e : Bool) (n : ℕ) (x : A) (t : I) :
    trackOutStrip H hH e n (x, orient e 0, t) = seqStrip (endpointBond H hH e) n (x, t) := by
  change endpointBoundary H hH e n (x, squareRetract (orient e (orient e 0), t)) = _
  rw [orient_involutive]
  have hs : squareRetract (0, t) = ⟨(0, t), Or.inl rfl⟩ :=
    Subtype.ext (squareSqueeze_fixed 1 _ (Or.inl rfl))
  rw [hs]
  exact squareBoundary_bottom _ _ _ _ _ _ _ _

private theorem trackOutStrip_mark (e : Bool) (n : ℕ) (t s : I) :
    trackOutStrip H hH e n (a, t, s) = sequentialPoint (endpointBond H hH e) := by
  change endpointBoundary H hH e n (a, squareRetract (orient e t, s)) = _
  generalize squareRetract (orient e t, s) = p
  rcases p with ⟨⟨t, s⟩, ht | hs | hs⟩
  · change t = 0 at ht
    subst t
    dsimp only [endpointBoundary]
    erw [squareBoundary_bottom, seqStrip_mark]
  · change s = 0 at hs
    subst s
    dsimp only [endpointBoundary]
    erw [squareBoundary_left]
    exact seqStrip_mark (endpointBond H hH e) n 0
  · change s = 1 at hs
    subst s
    dsimp only [endpointBoundary]
    erw [squareBoundary_right]
    change seqStrip (endpointBond H hH e) (n + 1) (H (orient e t, a), 0) = _
    rw [hH, seqStrip_mark]

private def trackOut (e : Bool) :
    PointedMap (Track H a) (Sequential (endpointBond H hH e)) (trackPoint H)
      (sequentialPoint (endpointBond H hH e)) :=
  ⟨trackDescend H (endpointStage H hH e) (trackOutStrip H hH e) _
      (trackOutStrip_left H hH e) (trackOutStrip_right H hH e)
      (fun n => seqStrip_mark (endpointBond H hH e) n 0) (trackOutStrip_mark H hH e),
    seqStrip_mark (endpointBond H hH e) 0 0⟩

private def trackDeformStrip (e : Bool) (n : ℕ) : C(I × (A × (I × I)), Track H a) :=
  (trackStrip H n).comp ⟨fun p =>
      let q := squareSqueeze (p.1, orient e p.2.2.1, p.2.2.2)
      (p.2.1, orient e q.1, q.2), by
    have hc : Continuous (fun p : I × (A × (I × I)) =>
        squareSqueeze (p.1, orient e p.2.2.1, p.2.2.2)) :=
      squareSqueeze.continuous.comp (continuous_fst.prodMk
        (((orient e).continuous.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    exact (continuous_fst.comp continuous_snd).prodMk
      (((orient e).continuous.comp (continuous_fst.comp hc)).prodMk (continuous_snd.comp hc))⟩

private theorem trackDeformStrip_end (e : Bool) (n : ℕ) (x : A) (t s u : I)
    (hu : u = 0 ∨ s = 0 ∨ s = 1) :
    trackDeformStrip (a := a) H e n (t, x, orient e u, s) = trackStrip H n (x, orient e u, s) := by
  change trackStrip H n (x, orient e (squareSqueeze (t, orient e (orient e u), s)).1,
    (squareSqueeze (t, orient e (orient e u), s)).2) = _
  rw [orient_involutive, squareSqueeze_fixed t (u, s) hu]

private theorem trackDeformStrip_retract (e : Bool) (n : ℕ) (p : A × (I × I)) :
    trackDeformStrip H e n (1, p) =
      (trackIn H hH e).map (trackOutStrip H hH e n p) := by
  rcases p with ⟨x, t, s⟩
  change trackStrip H n (x, orient e (squareRetract (orient e t, s)).1.1,
    (squareRetract (orient e t, s)).1.2) =
      (trackIn H hH e).map (endpointBoundary H hH e n (x, squareRetract (orient e t, s)))
  generalize squareRetract (orient e t, s) = p
  rcases p with ⟨⟨t, s⟩, ht | hs | hs⟩
  · change t = 0 at ht
    subst t
    dsimp only [endpointBoundary]
    erw [squareBoundary_bottom, trackIn_strip]
  · change s = 0 at hs
    subst s
    dsimp only [endpointBoundary]
    erw [squareBoundary_left]
    change trackStrip H n (x, orient e t, 0) =
      (trackIn H hH e).map (seqStrip (endpointBond H hH e) n (x, 0))
    rw [trackIn_strip, trackStrip_bottom, trackStrip_bottom]
  · change s = 1 at hs
    subst s
    dsimp only [endpointBoundary]
    erw [squareBoundary_right]
    change trackStrip H n (x, orient e t, 1) =
      (trackIn H hH e).map (seqStrip (endpointBond H hH e) (n + 1) (H (orient e t, x), 0))
    rw [trackIn_strip, trackStrip_top, trackStrip_bottom]

private def trackDeformation (e : Bool) :
    (PointedMap.id (trackPoint H)).BasedHomotopy ((trackIn H hH e).comp (trackOut H hH e)) :=
  trackHomotopy H (fun n => (trackStage H n).comp ContinuousMap.snd) (trackDeformStrip H e)
    (fun n x t s => by
      have hh := trackDeformStrip_end (a := a) H e n x s 0 (orient e t) (Or.inr (Or.inl rfl))
      rw [orient_involutive] at hh
      exact hh.trans (trackStrip_bottom H n x t))
    (fun n x t s => by
      have hh := trackDeformStrip_end (a := a) H e n x s 1 (orient e t) (Or.inr (Or.inr rfl))
      rw [orient_involutive] at hh
      exact hh.trans (trackStrip_top H n x t))
    (fun n _ => trackStage_mark H n)
    (fun n t s u => trackStrip_mark H n _ _)
    (fun _ _ => rfl)
    (fun n x => by
      change trackStage H n x =
        (trackIn H hH e).map (seqStrip (endpointBond H hH e) n (x, 0))
      rw [trackIn_strip, trackStrip_bottom])
    (by
      rintro n ⟨x, t, s⟩
      change trackStrip H n (x, orient e (squareSqueeze (0, orient e t, s)).1,
        (squareSqueeze (0, orient e t, s)).2) = _
      rw [squareSqueeze_start, orient_involutive]; rfl)
    (trackDeformStrip_retract H hH e)

private def trackEquivalence (e : Bool) :
    PointedHomotopyEquivalence (Sequential (endpointBond H hH e)) (Track H a)
      (sequentialPoint (endpointBond H hH e)) (trackPoint H) :=
  ⟨trackIn H hH e, trackOut H hH e,
    markedHomotopy _ _ (fun n => (seqStrip (endpointBond H hH e) n).comp ContinuousMap.snd)
      (fun n x _ => seqStrip_one (endpointBond H hH e) n x)
      (fun n _ t => seqStrip_mark (endpointBond H hH e) n t)
      (by
        rintro n ⟨x, t⟩
        change seqStrip (endpointBond H hH e) n (x, t) =
          (trackOut H hH e).map ((trackIn H hH e).map (seqStrip (endpointBond H hH e) n (x, t)))
        rw [trackIn_strip]
        exact (trackOutStrip_bottom H hH e n x t).symm)
      (fun _ _ => rfl), (trackDeformation H hH e).symm⟩

private theorem eq_pointedMap {C D : Type u} [TopologicalSpace C] [TopologicalSpace D]
    {c : C} {d : D} {f g : PointedMap C D c d} (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Pointed homotopies of the bonding maps preserve the pointed homotopy
type of the telescope with its marked ray collapsed. -/
private def replaceBond {f g : PointedMap A A a a} (K : f.BasedHomotopy g) :
    PointedHomotopyEquivalence (Sequential f) (Sequential g)
      (sequentialPoint f) (sequentialPoint g) := by
  let H : C(I × A, A) := K.toHomotopy.toContinuousMap
  have hH (t : I) : H (t, a) = a := (K.prop' t a (mem_singleton a)).trans f.point
  have hl : endpointBond H hH false = f := eq_pointedMap
    (ContinuousMap.ext fun x => K.toHomotopy.apply_zero x)
  have hr : endpointBond H hH true = g := eq_pointedMap (ContinuousMap.ext fun x => by
    change H (unitInterval.symm 0, x) = g.map x
    rw [unitInterval.symm_zero]
    exact K.toHomotopy.apply_one x)
  rw [← hl, ← hr]
  exact composeEquivalence (trackEquivalence H hH false)
    (reverseEquivalence (trackEquivalence H hH true))

end Track
section Unreduced

open P202.Topology
open scoped Classical

variable {A : Type u} [TopologicalSpace A] (e : C(A, A))

private abbrev Telescope := Space (s := Nat.succ) (fun _ : ℕ => e)
private abbrev tile (n : ℕ) : C(A × I, Telescope e) := strip (fun _ : ℕ => e) n

@[simp] private theorem tile_one (n : ℕ) (x : A) :
    tile e n (x, 1) = tile e (n + 1) (e x, 0) :=
  strip_one (fun _ : ℕ => e) n x

private def chart (n : ℕ) : C(MappingCylinder.Space e, Telescope e) :=
  MappingCylinder.descend e (tile e n)
    ((tile e (n + 1)).comp ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩)
    (tile_one e n)

@[simp] private theorem chart_cylinder (n) (p : A × I) :
    chart e n (MappingCylinder.cylinder e p) = tile e n p := rfl

@[simp] private theorem chart_top (n) (x : A) :
    chart e n (MappingCylinder.top e x) = tile e (n + 1) (x, 0) := rfl

@[simp] private theorem chart_bottom (n) (x : A) :
    chart e n (MappingCylinder.bottom e x) = tile e n (x, 0) := rfl

private def coordinates : Telescope e → ℕ × (A × I) :=
  Quot.lift (fun p => if p.2.2 = 1 then (p.1 + 1, e p.2.1, 0) else (p.1, p.2)) (by
    intro p q h
    cases h with | step n x => simp [zero_ne_one])

@[simp] private theorem coordinates_tile (n : ℕ) (p : A × I) (hp : p.2 ≠ 1) :
    coordinates e (tile e n p) = (n, p) := ite_eq_right hp

@[simp] private theorem coordinates_tile_one (n : ℕ) (x : A) :
    coordinates e (tile e n (x, 1)) = (n + 1, e x, 0) := ite_eq_left rfl

/-- A point of a strip can only have a second chart representative at an
end. The two exceptional charts are exactly its immediate neighbours. -/
private theorem tile_eq_chart (n j : ℕ) (p : A × I) (q : MappingCylinder.Space e) :
    tile e n p = chart e j q ↔
      (n = j ∧ q = MappingCylinder.cylinder e p) ∨
      (n + 1 = j ∧ p.2 = 1 ∧ q = MappingCylinder.bottom e (e p.1)) ∨
      (j + 1 = n ∧ p.2 = 0 ∧ q = MappingCylinder.top e p.1) := by
  constructor
  · intro h
    have hc := congrArg (coordinates e) h
    obtain ⟨v, rfl⟩ | ⟨x, rfl⟩ := MappingCylinder.lower_or_top e q
    · change tile e n p = chart e j (MappingCylinder.cylinder e v.1) at h
      change coordinates e (tile e n p) =
        coordinates e (chart e j (MappingCylinder.cylinder e v.1)) at hc
      rw [chart_cylinder, coordinates_tile e j v.1 v.2] at hc
      rcases p with ⟨y, t⟩
      by_cases ht : t = 1
      · subst t
        rw [coordinates_tile_one] at hc
        have hn : n + 1 = j := congrArg Prod.fst hc
        have hv : v.1 = (e y, 0) := (congrArg Prod.snd hc).symm
        exact Or.inr (Or.inl ⟨hn, rfl, congrArg (MappingCylinder.cylinder e) hv⟩)
      · rw [coordinates_tile e n (y, t) ht] at hc
        exact Or.inl ⟨congrArg Prod.fst hc,
          congrArg (MappingCylinder.cylinder e) (congrArg Prod.snd hc).symm⟩
    · rw [chart_top, coordinates_tile e (j + 1) (x, 0) zero_ne_one] at hc
      rcases p with ⟨y, t⟩
      by_cases ht : t = 1
      · subst t
        rw [coordinates_tile_one] at hc
        have hn : n = j := Nat.succ.inj (congrArg Prod.fst hc)
        have hy : e y = x := congrArg (Prod.fst ∘ Prod.snd) hc
        exact Or.inl ⟨hn, by rw [MappingCylinder.cylinder_one, hy]⟩
      · rw [coordinates_tile e n (y, t) ht] at hc
        exact Or.inr (Or.inr ⟨(congrArg Prod.fst hc).symm,
          congrArg (Prod.snd ∘ Prod.snd) hc, congrArg (MappingCylinder.top e)
            (congrArg (Prod.fst ∘ Prod.snd) hc).symm⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, ht, rfl⟩ | ⟨rfl, ht, rfl⟩)
    · exact (chart_cylinder e _ _).symm
    · rcases p with ⟨x, t⟩
      change t = 1 at ht
      subst t
      exact tile_one e n x
    · rcases p with ⟨x, t⟩
      change t = 0 at ht
      subst t
      rfl

private theorem chart_injective (n : ℕ) : Function.Injective (chart e n) := by
  intro p q hpq
  obtain ⟨v, rfl⟩ | ⟨x, rfl⟩ := MappingCylinder.lower_or_top e p
  · have h : tile e n v.1 = chart e n q := hpq
    rcases (tile_eq_chart e n n v.1 q).mp h with hh | hh | hh
    · exact hh.2.symm
    · exact (Nat.succ_ne_self n hh.1).elim
    · exact (Nat.succ_ne_self n hh.1).elim
  · have h : tile e (n + 1) (x, 0) = chart e n q := hpq
    rcases (tile_eq_chart e (n + 1) n (x, 0) q).mp h with hh | hh | hh
    · exact (Nat.succ_ne_self n hh.1).elim
    · omega
    · exact hh.2.2.symm

private def chartProjection : (Σ _ : ℕ, MappingCylinder.Space e) → Telescope e :=
  fun p => chart e p.1 p.2

private theorem chartProjection_surjective : Function.Surjective (chartProjection e) := by
  intro z
  refine Quot.inductionOn z ?_
  rintro ⟨n, p⟩
  exact ⟨⟨n, MappingCylinder.cylinder e p⟩, rfl⟩

private theorem tile_mem_chartImage (S : Set (Σ _ : ℕ, MappingCylinder.Space e))
    (n : ℕ) (p : A × I) :
    tile e n p ∈ chartProjection e '' S ↔
      (⟨n, MappingCylinder.cylinder e p⟩ : Σ _ : ℕ, MappingCylinder.Space e) ∈ S ∨
      (p.2 = 1 ∧ (⟨n + 1, MappingCylinder.bottom e (e p.1)⟩ :
        Σ _ : ℕ, MappingCylinder.Space e) ∈ S) ∨
      (0 < n ∧ p.2 = 0 ∧ (⟨n - 1, MappingCylinder.top e p.1⟩ :
        Σ _ : ℕ, MappingCylinder.Space e) ∈ S) := by
  constructor
  · rintro ⟨⟨j, q⟩, hp, hh⟩
    rcases (tile_eq_chart e n j p q).mp hh.symm with ⟨rfl, rfl⟩ |
      ⟨rfl, ht, rfl⟩ | ⟨hj, ht, rfl⟩
    · exact Or.inl hp
    · exact Or.inr (Or.inl ⟨ht, hp⟩)
    · exact Or.inr (Or.inr ⟨by omega, ht, by rwa [← hj, Nat.add_sub_cancel]⟩)
  · rintro (hp | ⟨ht, hp⟩ | ⟨hn, ht, hp⟩)
    · exact ⟨_, hp, rfl⟩
    · exact ⟨_, hp, ((tile_eq_chart e n _ p _).mpr (Or.inr (Or.inl ⟨rfl, ht, rfl⟩))).symm⟩
    · exact ⟨_, hp, ((tile_eq_chart e n _ p _).mpr (Or.inr (Or.inr ⟨by change n - 1 + 1 = n; omega, ht, rfl⟩))).symm⟩

private theorem chartProjection_closed : IsClosedMap (chartProjection e) := by
  intro S hS
  have hquot : IsQuotientMap (Quot.mk (Glue (s := Nat.succ) (fun _ : ℕ => e))) :=
    isQuotientMap_quot_mk
  apply hquot.isClosed_preimage.mp
  rw [isClosed_sigma_iff]
  intro n
  let SAt (j : ℕ) : Set (MappingCylinder.Space e) := (@Sigma.mk ℕ (fun _ => MappingCylinder.Space e) j) ⁻¹' S
  have hex (j : ℕ) : IsClosed (SAt j) := hS.preimage continuous_sigmaMk
  have hmid : IsClosed ((MappingCylinder.cylinder e) ⁻¹' SAt n) :=
    (hex n).preimage (MappingCylinder.cylinder e).continuous
  have hnext : IsClosed ({p : A × I | p.2 = 1} ∩
      (fun p => MappingCylinder.bottom e (e p.1)) ⁻¹' SAt (n + 1)) :=
    (isClosed_eq continuous_snd continuous_const).inter ((hex (n + 1)).preimage
      ((MappingCylinder.bottom e).continuous.comp (e.continuous.comp continuous_fst)))
  have hprev : IsClosed (({p : A × I | 0 < n} ∩ {p : A × I | p.2 = 0}) ∩
      (fun p => MappingCylinder.top e p.1) ⁻¹' SAt (n - 1)) :=
    (isClosed_const.inter (isClosed_eq continuous_snd continuous_const)).inter
      ((hex (n - 1)).preimage ((MappingCylinder.top e).continuous.comp continuous_fst))
  convert hmid.union (hnext.union hprev) using 1
  ext p
  exact (tile_mem_chartImage e S n p).trans (by simp only [SAt, mem_union, mem_inter_iff,
    mem_preimage, mem_ofPred_eq, and_assoc])

private theorem chart_closedEmbedding (n : ℕ) : IsClosedEmbedding (chart e n) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (chart e n).continuous (chart_injective e n)
    ((chartProjection_closed e).comp isClosedMap_sigmaMk)

private theorem chart_fiber_finite (z : Telescope e) : (chartProjection e ⁻¹' {z}).Finite := by
  refine Quot.inductionOn z ?_
  rintro ⟨n, p⟩
  let q₀ : Σ _ : ℕ, MappingCylinder.Space e := ⟨n, MappingCylinder.cylinder e p⟩
  let q₁ : Σ _ : ℕ, MappingCylinder.Space e := ⟨n + 1, MappingCylinder.bottom e (e p.1)⟩
  let q₂ : Σ _ : ℕ, MappingCylinder.Space e := ⟨n - 1, MappingCylinder.top e p.1⟩
  refine ((Set.finite_singleton q₀).insert q₁ |>.insert q₂).subset ?_
  rintro ⟨j, q⟩ h
  change chart e j q = tile e n p at h
  rcases (tile_eq_chart e n j p q).mp h.symm with ⟨rfl, rfl⟩ |
    ⟨rfl, ht, rfl⟩ | ⟨hh, ht, rfl⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (by dsimp [q₂]; rw [← hh, Nat.add_sub_cancel])

private theorem telescope_t2 [T2Space A] : T2Space (Telescope e) := by
  constructor
  intro x y hxy
  let q := chartProjection e
  have hd : Disjoint (q ⁻¹' {x}) (q ⁻¹' {y}) :=
    (disjoint_singleton.mpr hxy).preimage _
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    ((chart_fiber_finite e x).isCompact) ((chart_fiber_finite e y).isCompact) hd
  let U' := (q '' Uᶜ)ᶜ
  let V' := (q '' Vᶜ)ᶜ
  refine ⟨U', V', ((chartProjection_closed e) _ hU.isClosed_compl).isOpen_compl,
    ((chartProjection_closed e) _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨p, hp, hpx⟩
    exact hp (hxU hpx)
  · rintro ⟨p, hp, hpy⟩
    exact hp (hyV hpy)
  · apply Set.disjoint_left.mpr
    intro z hzU hzV
    obtain ⟨p, rfl⟩ := chartProjection_surjective e z
    exact Set.disjoint_left.mp hUV (by
      by_contra hp
      exact hzU ⟨p, hp, rfl⟩) (by
      by_contra hp
      exact hzV ⟨p, hp, rfl⟩)


section Cells

variable [CWStructure A]

private inductive TelescopeCell (A : Type u) [TopologicalSpace A] [CellStructure A] :
    ℕ → Type u
  | stage (j : ℕ) {n : ℕ} : Cell A n → TelescopeCell A n
  | prism (j : ℕ) {n : ℕ} : Cell A n → TelescopeCell A (n + 1)

@[reducible] private def telescopeCells : CellStructure (Telescope e) where
  Cell := TelescopeCell A
  characteristic _ c := match c with
    | .stage j c => (chart e j).comp
        (@characteristic (MappingCylinder.Space e) _ (MappingCylinder.cellStructure e) _
          (MappingCylinder.CellLabel.bottom c))
    | .prism j c => (chart e j).comp
        (@characteristic (MappingCylinder.Space e) _ (MappingCylinder.cellStructure e) _
          (MappingCylinder.CellLabel.prism c))

@[reducible] local instance : CellStructure (Telescope e) := telescopeCells e
@[reducible] local instance : CellStructure (MappingCylinder.Space e) :=
  MappingCylinder.cellStructure e

private def chartCell (j : ℕ) {n : ℕ} (c : Cell (MappingCylinder.Space e) n) :
    Cell (Telescope e) n := match c with
  | .bottom c => TelescopeCell.stage j c
  | .top c => TelescopeCell.stage (j + 1) c
  | .prism c => TelescopeCell.prism j c

private theorem chart_characteristic (j n : ℕ) (c : Cell (MappingCylinder.Space e) n)
    (p : Disk n) :
    characteristic (Telescope e) n (chartCell e j c) p =
      chart e j (characteristic (MappingCylinder.Space e) n c p) := by
  cases c <;> rfl

private theorem chart_openCell (j n : ℕ) (c : Cell (MappingCylinder.Space e) n) :
    openCell (Telescope e) n (chartCell e j c) =
      chart e j '' openCell (MappingCylinder.Space e) n c := by
  unfold openCell interiorMap
  rw [← range_comp]
  congr 1
  funext p
  exact chart_characteristic e j n c (interiorInclusion n p)

private theorem chart_skeleton (j n : ℕ) {p : MappingCylinder.Space e}
    (hp : p ∈ skeletonLT (MappingCylinder.Space e) n) :
    chart e j p ∈ skeletonLT (Telescope e) n := by
  obtain ⟨m, hm⟩ := mem_iUnion.mp hp
  obtain ⟨hm, hc⟩ := mem_iUnion.mp hm
  obtain ⟨c, hc⟩ := mem_iUnion.mp hc
  refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, mem_iUnion.mpr ⟨chartCell e j c, ?_⟩⟩⟩
  rw [chart_openCell]
  exact ⟨p, hc, rfl⟩

private theorem telescope_interior_embedding (n : ℕ) (c : Cell (Telescope e) n) :
    IsEmbedding (interiorMap (Telescope e) n c) := by
  cases c with
  | stage j c =>
    exact (chart_closedEmbedding e j).isEmbedding.comp
      (MappingCylinder.Cells.interior_embedding e n (.bottom c))
  | @prism j n c =>
    exact (chart_closedEmbedding e j).isEmbedding.comp
      (MappingCylinder.Cells.interior_embedding e (n + 1) (.prism c))

private theorem telescope_cover :
    ⋃ (n : ℕ) (c : Cell (Telescope e) n), openCell (Telescope e) n c = univ := by
  apply Set.eq_univ_of_forall
  intro p
  obtain ⟨⟨j, q⟩, rfl⟩ := chartProjection_surjective e p
  have hq : q ∈ ⋃ (n : ℕ) (c : Cell (MappingCylinder.Space e) n),
      openCell (MappingCylinder.Space e) n c := by
    rw [MappingCylinder.Cells.cover]
    trivial
  obtain ⟨n, c, hc⟩ := mem_iUnion₂.mp hq
  refine mem_iUnion₂.mpr ⟨n, chartCell e j c, ?_⟩
  rw [chart_openCell]
  exact ⟨q, hc, rfl⟩

private def cellStage {n : ℕ} : TelescopeCell A n → ℕ
  | .stage j _ | .prism j _ => j

private def cellInChart {n : ℕ} : TelescopeCell A n → Cell (MappingCylinder.Space e) n
  | .stage _ c => .bottom c
  | .prism _ c => .prism c

private theorem chartCell_inChart {n : ℕ} (c : Cell (Telescope e) n) :
    chartCell e (cellStage c) (cellInChart e c) = c := by cases c <;> rfl

private theorem telescope_openCell_coordinates {n : ℕ} (c : Cell (Telescope e) n)
    {p : Telescope e} (hp : p ∈ openCell (Telescope e) n c) :
    (coordinates e p).1 = cellStage c := by
  cases c with
  | stage j c =>
    change p ∈ openCell (Telescope e) n (chartCell e j (.bottom c)) at hp
    rw [chart_openCell, MappingCylinder.Cells.openCell_bottom, image_image] at hp
    obtain ⟨x, _, rfl⟩ := hp
    exact congrArg Prod.fst (coordinates_tile e j (x, 0) zero_ne_one)
  | @prism j n c =>
    change p ∈ openCell (Telescope e) (n + 1) (chartCell e j (.prism c)) at hp
    rw [chart_openCell, MappingCylinder.Cells.openCell_prism, image_image] at hp
    obtain ⟨⟨x, t⟩, ht, rfl⟩ := hp
    exact congrArg Prod.fst (coordinates_tile e j (x, t) (ne_of_lt ht.2.2))

private theorem telescope_cell_unique {n m : ℕ} (c : Cell (Telescope e) n)
    (d : Cell (Telescope e) m) {p : Telescope e}
    (hc : p ∈ openCell (Telescope e) n c) (hd : p ∈ openCell (Telescope e) m d) :
    (⟨n, c⟩ : Σ n, Cell (Telescope e) n) = ⟨m, d⟩ := by
  have hj : cellStage c = cellStage d :=
    (telescope_openCell_coordinates e c hc).symm.trans (telescope_openCell_coordinates e d hd)
  have hc' := hc
  have hd' := hd
  rw [← chartCell_inChart e c, chart_openCell] at hc'
  rw [← chartCell_inChart e d, chart_openCell, ← hj] at hd'
  obtain ⟨x, hx, rfl⟩ := hc'
  obtain ⟨y, hy, he⟩ := hd'
  have hxy := chart_injective e (cellStage c) he
  subst y
  have hh := MappingCylinder.Cells.cell_unique e (cellInChart e c) (cellInChart e d) hx hy
  apply_fun (fun p : Σ k, Cell (MappingCylinder.Space e) k =>
    (⟨p.1, chartCell e (cellStage c) p.2⟩ : Σ k, Cell (Telescope e) k)) at hh
  change (⟨n, chartCell e (cellStage c) (cellInChart e c)⟩ : Σ k, Cell (Telescope e) k) =
    ⟨m, chartCell e (cellStage c) (cellInChart e d)⟩ at hh
  rw [chartCell_inChart e c, hj, chartCell_inChart e d] at hh
  exact hh

private theorem telescope_disjoint :
    (univ : Set (Σ n, Cell (Telescope e) n)).PairwiseDisjoint
      (fun c => openCell (Telescope e) c.1 c.2) := by
  rintro ⟨n, c⟩ _ ⟨m, d⟩ _ h
  exact Set.disjoint_left.mpr fun _ hc hd => h (telescope_cell_unique e c d hc hd)

variable (he : IsCellular e)

include he in
private theorem telescope_boundary (n : ℕ) (c : Cell (Telescope e) n) :
    MapsTo (boundaryMap (Telescope e) n c) univ (skeletonLT (Telescope e) n) := by
  intro p _
  rw [← chartCell_inChart e c]
  simp only [boundaryMap, Function.comp_apply, chart_characteristic]
  exact chart_skeleton e _ n ((MappingCylinder.Cells.boundary_lands e he n (cellInChart e c))
    (mem_univ p))

private theorem telescope_closure_finite (n : ℕ) (c : Cell (Telescope e) n) :
    ∃ F : Finset (Σ k, Cell (Telescope e) k),
      closedCell (Telescope e) n c ⊆ ⋃ d ∈ F, openCell (Telescope e) d.1 d.2 := by
  let j := cellStage c
  let liftCell : (Σ k, Cell (MappingCylinder.Space e) k) → Σ k, Cell (Telescope e) k :=
    fun d => ⟨d.1, chartCell e j d.2⟩
  obtain ⟨F, hF⟩ := MappingCylinder.Cells.closure_finite e n (cellInChart e c)
  refine ⟨F.image liftCell, ?_⟩
  rintro p ⟨x, rfl⟩
  let q := characteristic (MappingCylinder.Space e) n (cellInChart e c) x
  obtain ⟨d, hd, hq⟩ := mem_iUnion₂.mp (hF (mem_range_self x))
  refine mem_iUnion₂.mpr ⟨liftCell d, Finset.mem_image.mpr ⟨d, hd, rfl⟩, ?_⟩
  change characteristic (Telescope e) n c x ∈ openCell (Telescope e) d.1 (chartCell e j d.2)
  rw [chart_openCell, ← chartCell_inChart e c, chart_characteristic]
  exact ⟨q, hq, rfl⟩

private theorem telescope_weak_topology (S : Set (Telescope e)) :
    IsClosed S ↔ ∀ n (c : Cell (Telescope e) n),
      IsClosed (characteristic (Telescope e) n c ⁻¹' S) := by
  constructor
  · exact fun h n c => h.preimage (characteristic (Telescope e) n c).continuous
  · intro h
    have hc (j : ℕ) : IsClosed (chart e j ⁻¹' S) := by
      rw [MappingCylinder.Cells.weak_topology]
      intro n c
      convert h n (chartCell e j c) using 1
      ext p
      change chart e j (characteristic (MappingCylinder.Space e) n c p) ∈ S ↔ _
      rw [← chart_characteristic]
      rfl
    have hquot : IsQuotientMap (Quot.mk (Glue (s := Nat.succ) (fun _ : ℕ => e))) :=
      isQuotientMap_quot_mk
    apply hquot.isClosed_preimage.mp
    rw [isClosed_sigma_iff]
    intro n
    exact (hc n).preimage (MappingCylinder.cylinder e).continuous

@[reducible] private def telescopeCW : CWStructure (Telescope e) :=
  letI : T2Space (Telescope e) := telescope_t2 e
  cwStructureOfWeak (telescope_interior_embedding e) (telescope_disjoint e)
    (telescope_cover e) (telescope_boundary e he) (telescope_closure_finite e)
    (telescope_weak_topology e)


section Ray

variable {a : A} (f : PointedMap A A a a)

private abbrev telescopePoint := tile f.map 0 (a, 0)

private def height : C(Telescope e, ℝ≥0) :=
  descend (fun _ : ℕ => e) (fun n : ℕ => ⟨
    fun p => ⟨(n : ℝ) + (p.2 : ℝ), add_nonneg (Nat.cast_nonneg _) p.2.2.1⟩,
    ((continuous_const (y := (n : ℝ))).add
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩)
    (fun n _ => by
      apply Subtype.ext
      change (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) + 0
      simp)

@[simp] private theorem height_tile (n : ℕ) (x : A) (t : I) :
    height e (tile e n (x, t)) = ⟨(n : ℝ) + (t : ℝ), add_nonneg (Nat.cast_nonneg _) t.2.1⟩ :=
  rfl

private def rayStrips (n : ℕ) : C(PUnit.{1} × I, Telescope f.map) :=
  (tile f.map n).comp ⟨fun p => (a, p.2), continuous_const.prodMk continuous_snd⟩

private theorem rayStrips_glue (n : ℕ) (x : PUnit.{1}) :
    rayStrips f n (x, 1) = rayStrips f (n + 1) (x, 0) := by
  change tile f.map n (a, 1) = tile f.map (n + 1) (a, 0)
  rw [tile_one, f.point]

private def ray : C(ℝ≥0, Telescope f.map) :=
  (pasteAlongRay (rayStrips f) (rayStrips_glue f)).comp
    ⟨fun t => (PUnit.unit, t), continuous_const.prodMk continuous_id⟩

private theorem ray_at (n : ℕ) (t : I) :
    ray f ⟨(n : ℝ) + (t : ℝ), add_nonneg (Nat.cast_nonneg _) t.2.1⟩ = tile f.map n (a, t) :=
  pasteAlongRay_apply (rayStrips f) (rayStrips_glue f) n PUnit.unit t

@[simp] private theorem ray_zero : ray f 0 = telescopePoint f := by
  have eq : (0 : ℝ≥0) =
      ⟨((0 : ℕ) : ℝ) + ((0 : I) : ℝ), add_nonneg (Nat.cast_nonneg _) ((0 : I).2.1)⟩ := by
    apply Subtype.ext
    simp
  exact (congrArg (ray f) eq).trans (ray_at f 0 0)

private theorem tile_mem_ray (n : ℕ) (t : I) : tile f.map n (a, t) ∈ range (ray f) :=
  ⟨_, ray_at f n t⟩

private theorem ray_mem_tile {z : Telescope f.map} (hz : z ∈ range (ray f)) :
    ∃ n t, z = tile f.map n (a, t) := by
  obtain ⟨t, rfl⟩ := hz
  let n := Nat.floor t.val
  have spec := self_floor_mem_segment t
  have ht : (t : ℝ) - (n : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr spec.1, by
    dsimp [raySegment] at spec
    dsimp [n]
    linarith [spec.2]⟩
  let s : I := ⟨(t : ℝ) - (n : ℝ), ht⟩
  refine ⟨n, s, ?_⟩
  have heq : (⟨(n : ℝ) + (s : ℝ), add_nonneg (Nat.cast_nonneg _) s.2.1⟩ : ℝ≥0) = t := by
    apply Subtype.ext
    change (n : ℝ) + ((t : ℝ) - (n : ℝ)) = (t : ℝ)
    ring
  simpa only [heq] using ray_at f n s

private theorem ray_height {z : Telescope f.map} (hz : z ∈ range (ray f)) :
    ray f (height f.map z) = z := by
  obtain ⟨n, t, rfl⟩ := ray_mem_tile f hz
  rw [height_tile, ray_at]

private theorem zero_characteristic (b : Cell A 0) (hb : a ∈ openCell A 0 b) (x : Disk 0) :
    characteristic A 0 b x = a := by
  obtain ⟨y, hy⟩ := hb
  rw [Subsingleton.elim x (interiorInclusion 0 y)]
  exact hy

private theorem ray_stage_closed (b : Cell A 0) (hb : a ∈ openCell A 0 b) (n : ℕ) :
    closedCell (Telescope f.map) 0 (.stage n b) ⊆ range (ray f) := by
  rintro z ⟨x, rfl⟩
  change tile f.map n (characteristic A 0 b x, 0) ∈ _
  rw [zero_characteristic b hb]
  exact tile_mem_ray f n 0

private theorem ray_prism_closed (b : Cell A 0) (hb : a ∈ openCell A 0 b) (n : ℕ) :
    closedCell (Telescope f.map) 1 (.prism n b) ⊆ range (ray f) := by
  rintro z ⟨x, rfl⟩
  let p := DiskCylinder.parametrization 0 x
  change tile f.map n (characteristic A 0 b p.1, p.2) ∈ _
  rw [zero_characteristic b hb]
  exact tile_mem_ray f n p.2

private theorem ray_stage_open (b : Cell A 0) (hb : a ∈ openCell A 0 b) (n : ℕ) :
    tile f.map n (a, 0) ∈ openCell (Telescope f.map) 0 (.stage n b) := by
  obtain ⟨p, hp⟩ := hb
  exact ⟨p, congrArg (fun y => tile f.map n (y, 0)) hp⟩

private theorem ray_prism_open (b : Cell A 0) (hb : a ∈ openCell A 0 b) (n : ℕ)
    (t : I) (ht : t ∈ Ioo (0 : I) 1) :
    tile f.map n (a, t) ∈ openCell (Telescope f.map) 1 (.prism n b) := by
  change tile f.map n (a, t) ∈ openCell _ _ (chartCell f.map n (.prism b))
  rw [chart_openCell, MappingCylinder.Cells.openCell_prism, image_image]
  exact ⟨(a, t), ⟨hb, ht⟩, rfl⟩

private theorem ray_covered (b : Cell A 0) (hb : a ∈ openCell A 0 b) :
    range (ray f) ⊆ ⋃ (n : ℕ) (c : {c : Cell (Telescope f.map) n //
        closedCell (Telescope f.map) n c ⊆ range (ray f)}), openCell (Telescope f.map) n c.1 := by
  intro z hz
  obtain ⟨n, t, rfl⟩ := ray_mem_tile f hz
  by_cases h0 : t = 0
  · subst t
    exact mem_iUnion₂.mpr ⟨0, ⟨.stage n b, ray_stage_closed f b hb n⟩, ray_stage_open f b hb n⟩
  by_cases h1 : t = 1
  · subst t
    rw [tile_one, f.point]
    exact mem_iUnion₂.mpr ⟨0, ⟨.stage (n + 1) b, ray_stage_closed f b hb (n + 1)⟩,
      ray_stage_open f b hb (n + 1)⟩
  exact mem_iUnion₂.mpr ⟨1, ⟨.prism n b, ray_prism_closed f b hb n⟩,
    ray_prism_open f b hb n t ⟨lt_of_le_of_ne bot_le (Ne.symm h0), lt_of_le_of_ne le_top h1⟩⟩

private def raySubcomplex (hf : IsCellular f.map) (b : Cell A 0) (hb : a ∈ openCell A 0 b) :
    @Subcomplex (Telescope f.map) _ (telescopeCW f.map hf) :=
  letI := telescopeCW f.map hf
  { cells := fun n => {c | closedCell (Telescope f.map) n c ⊆ range (ray f)}
    contains_closures := by
      intro n c hc
      rw [closureOpenCell n c]
      exact hc.trans (ray_covered f b hb) }

private theorem raySubcomplex_carrier (hf : IsCellular f.map) (b : Cell A 0)
    (hb : a ∈ openCell A 0 b) :
    @Subcomplex.carrier (Telescope f.map) _ (telescopeCW f.map hf) (raySubcomplex f hf b hb)
      = range (ray f) := by
  letI := telescopeCW f.map hf
  apply Subset.antisymm
  · intro z hz
    obtain ⟨n, c, p, rfl⟩ := mem_iUnion₂.mp hz
    exact c.2 (mem_range_self (interiorInclusion n p))
  · exact ray_covered f b hb


private def shrinkHeight : C(I × Telescope e, ℝ≥0) :=
  ⟨fun p => ⟨(1 - (p.1 : ℝ)) * (height e p.2).val,
    mul_nonneg (sub_nonneg.mpr p.1.2.2) (height e p.2).2⟩,
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
      (NNReal.continuous_coe.comp ((height e).continuous.comp continuous_snd))).subtype_mk _⟩

@[simp] private theorem shrinkHeight_zero (x : Telescope e) :
    shrinkHeight e (0, x) = height e x := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) * (height e x).val = (height e x).val
  rw [sub_zero, one_mul]

@[simp] private theorem shrinkHeight_one (x : Telescope e) : shrinkHeight e (1, x) = 0 := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) * (height e x).val = 0
  rw [sub_self, zero_mul]

@[simp] private theorem shrinkHeight_mark (t : I) : shrinkHeight f.map (t, telescopePoint f) = 0 := by
  have h : (height f.map (telescopePoint f)).val = 0 := by
    change ((0 : ℕ) : ℝ) + ((0 : I) : ℝ) = 0
    simp
  apply Subtype.ext
  change (1 - (t : ℝ)) * (height f.map (telescopePoint f)).val = 0
  rw [h, mul_zero]

private def collapseRay : PointedMap (Telescope f.map) (Sequential f)
    (telescopePoint f) (sequentialPoint f) :=
  ⟨descend _ (seqStrip f) (seqStrip_one f), rfl⟩

@[simp] private theorem collapseRay_tile (n : ℕ) (p : A × I) :
    (collapseRay f).map (tile f.map n p) = seqStrip f n p := rfl

private theorem collapseRay_mark {z : Telescope f.map} (hz : z ∈ range (ray f)) :
    (collapseRay f).map z = sequentialPoint f := by
  obtain ⟨n, t, rfl⟩ := ray_mem_tile f hz
  rw [collapseRay_tile, seqStrip_mark]

/-- The marked ray is a CW subcomplex. Extending its contraction and
descending the extension gives a pointed inverse to the ray collapse. -/
private theorem rayCollapseEquivalence (hf : IsCellular f.map) (b : Cell A 0)
    (hb : a ∈ openCell A 0 b) :
    Nonempty (PointedHomotopyEquivalence (Telescope f.map) (Sequential f)
      (telescopePoint f) (sequentialPoint f)) := by
  letI := telescopeCW f.map hf
  let R := raySubcomplex f hf b hb
  have hasMark (n : ℕ) (t : I) : tile f.map n (a, t) ∈ R.carrier := by
    rw [show R.carrier = range (ray f) from raySubcomplex_carrier f hf b hb]
    exact tile_mem_ray f n t
  let H : ((ContinuousMap.id (Telescope f.map)).comp
        (P202Specs.Topology.HomotopyExtension.subcomplexInclusion R)).Homotopy
      (ContinuousMap.const R (telescopePoint f)) :=
    { toFun := fun p => ray f (shrinkHeight f.map (p.1, p.2.1))
      continuous_toFun := (ray f).continuous.comp ((shrinkHeight f.map).continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      map_zero_left := fun x => by
        rw [shrinkHeight_zero]
        exact ray_height f ((raySubcomplex_carrier f hf b hb) ▸ x.2)
      map_one_left := fun x => by rw [shrinkHeight_one, ray_zero]; rfl }
  obtain ⟨G, K, hK⟩ := cwHomotopyExtensionSelf (Telescope f.map) (Telescope f.map) R
    (ContinuousMap.id _) (ContinuousMap.const R (telescopePoint f)) H
  have K_ray (n : ℕ) (t s : I) :
      K (t, tile f.map n (a, s)) = ray f (shrinkHeight f.map (t, tile f.map n (a, s))) :=
    hK t ⟨tile f.map n (a, s), hasMark n s⟩
  have G_ray (n : ℕ) (s : I) : G (tile f.map n (a, s)) = telescopePoint f := by
    rw [← K.apply_one, K_ray, shrinkHeight_one, ray_zero]
  let Q : PointedMap (Sequential f) (Telescope f.map) (sequentialPoint f) (telescopePoint f) :=
    pointedDescend _ _ 0 _ (fun n => G.comp (tile f.map n))
      (fun n x => congrArg G (tile_one f.map n x)) G_ray
  have Q_tile (n : ℕ) (p : A × I) : Q.map (seqStrip f n p) = G (tile f.map n p) := rfl
  have left : (PointedMap.id (telescopePoint f)).BasedHomotopy (Q.comp (collapseRay f)) :=
    { toHomotopy := K.cast rfl (by
        ext z
        refine Quot.inductionOn z ?_
        rintro ⟨n, p⟩
        change G (tile f.map n p) = Q.map ((collapseRay f).map (tile f.map n p))
        rw [collapseRay_tile, Q_tile])
      prop' := by
        intro t z hz
        have hz' : z = telescopePoint f := mem_singleton_iff.mp hz
        subst z
        change K (t, tile f.map 0 (a, 0)) = telescopePoint f
        rw [K_ray]
        exact (congrArg (ray f) (shrinkHeight_mark f t)).trans (ray_zero f) }
  have right : (PointedMap.id (sequentialPoint f)).BasedHomotopy ((collapseRay f).comp Q) :=
    markedHomotopy _ _ (fun n => ⟨
      fun p => (collapseRay f).map (K (p.1, tile f.map n p.2)),
      (collapseRay f).map.continuous.comp (K.continuous.comp
        (continuous_fst.prodMk ((tile f.map n).continuous.comp continuous_snd)))⟩)
      (fun n x t => by
        change (collapseRay f).map (K (t, tile f.map n (x, 1))) =
          (collapseRay f).map (K (t, tile f.map (n + 1) (f.map x, 0)))
        rw [tile_one])
      (fun n t s => by
        change (collapseRay f).map (K (t, tile f.map n (a, s))) = _
        rw [K_ray]
        exact collapseRay_mark f (mem_range_self _))
      (fun n p => by
        change (collapseRay f).map (K (0, tile f.map n p)) = seqStrip f n p
        rw [K.apply_zero]
        exact collapseRay_tile f n p)
      (fun n p => by
        change (collapseRay f).map (K (1, tile f.map n p)) = (collapseRay f).map (Q.map (seqStrip f n p))
        rw [K.apply_one, Q_tile])
  exact ⟨⟨collapseRay f, Q, left.symm, right.symm⟩⟩

end Ray
end Cells
end Unreduced

end PointedTelescope

open PointedTelescope in
/-- Pointed CW domination, including a vertex in the resulting CW model. -/
theorem pointedCWDominance : TopologyPointedCWDominanceSpec.pointedCWDominance.{u} := by
  intro Z _ z hdom
  obtain ⟨W, t, c, w, ⟨b, hb⟩, f, g, ⟨H⟩⟩ := hdom
  letI : TopologicalSpace W := t
  letI : CWStructure W := c
  have hw : w ∈ skeleton W 0 :=
    mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨by norm_num, mem_iUnion.mpr ⟨b, hb⟩⟩⟩
  obtain ⟨e, he, hpoint, ⟨K⟩⟩ :=
    P202.Topology.basedCellularApproximation (f.comp g).map w w hw hw (f.comp g).point
  let k : PointedMap W W w w := ⟨e, hpoint⟩
  have K' : (f.comp g).BasedHomotopy k := K
  obtain ⟨E⟩ := rayCollapseEquivalence k he b hb
  exact ⟨Telescope e, inferInstance, telescopeCW e he, telescopePoint k,
    ⟨TelescopeCell.stage 0 b, ray_stage_open k b hb 0⟩,
    ⟨composeEquivalence (reverseEquivalence (identityEquivalence z))
      (composeEquivalence (reverseEquivalence (replaceBond H))
        (composeEquivalence (swapEquivalence f g)
          (composeEquivalence (replaceBond K') (reverseEquivalence E))))⟩⟩

end KTheoryFoundations.Topology
