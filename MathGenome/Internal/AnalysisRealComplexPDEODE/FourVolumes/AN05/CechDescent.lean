import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CechDescent
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.LongExact
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CechRows
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CechLift

noncomputable section
open CategoryTheory TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05.Cech
open Godement
variable {X : TopCat.{u}} {U V : Cover X} {A B : AbSheaf X} {k : ℕ}

/-- The augmented alternating row is exact for every finite open cover. -/
theorem rows : rowType.{u} := Rows.exactRows

lemma Fits.map {W : Opens X} {l} (h : Fits V W l) (r : Refinement V U) :
    Fits U W (l.map r.idx) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact (h j hj).trans (r.le j)

lemma Good.pull {a : Raw U A} (h : Good k a) (r : Refinement V U) :
    Good k (Cech.pull r a) where
  natural _ _ p _ hl := h.natural _ _ p _ (hl.map r)
  support _ _ hl hn := h.support _ _ (hl.map r) (by simpa)
  repeat_zero _ _ hl hn := h.repeat_zero _ _ (hl.map r) (fun e => hn (List.Nodup.of_map _ e))
  swap W s i j t hl := by
    have e := hl.map r
    simp only [Cech.pull, List.map_append, List.map_cons] at e ⊢
    exact h.swap _ _ _ _ _ e

lemma boundary_map {ι κ G : Type*} [AddCommGroup G] (f : List ι → G) (r : κ → ι)
    (l : List κ) : boundary f (l.map r) = boundary (fun t => f (t.map r)) l := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, boundary, ih]

lemma pull_δ (r : Refinement V U) (a : Raw U A) :
    pull r (δ a) = δ (pull r a) :=
  funext fun W => funext fun l => boundary_map (a W) r.idx l

lemma Agree.pull {a b : Raw U A} (h : Agree a b) (r : Refinement V U) :
    Agree (Cech.pull r a) (Cech.pull r b) := fun W _ hl => h W _ (hl.map r)

lemma Steps.pull {n : ℕ} {c : Raw U (I A n)} {z : Raw U A}
    (h : Steps U A n k c z) (r : Refinement V U) :
    Steps V A n k (Cech.pull r c) (Cech.pull r z) := by
  induction n generalizing k with
  | zero =>
    rw [Steps] at h ⊢
    exact h.pull r
  | succ n ih =>
    rw [Steps] at h ⊢
    obtain ⟨a,ha,e,h⟩ := h
    exact ⟨_, ha.pull r, e.pull r, by rw [← pull_δ]; exact ih h⟩

lemma res_push (f : A ⟶ B) {W T : Opens X} (h : T ≤ W) (s : Sec A W) :
    res B h (f.hom.app (op W) s) = f.hom.app (op T) (res A h s) :=
  ConcreteCategory.congr_hom (f.hom.naturality (homOfLE h).op).symm s

lemma Good.push {a : Raw U A} (h : Good k a) (f : A ⟶ B) :
    Good k (Cech.push f a) where
  natural W T p l hl := by rw [Cech.push, res_push, h.natural W T p l hl]; rfl
  support W l hl hn := by rw [Cech.push, h.support W l hl hn]; exact map_zero (f.hom.app _).hom
  repeat_zero W l hl hn := by rw [Cech.push, h.repeat_zero W l hl hn]; exact map_zero (f.hom.app _).hom
  swap W s i j t hl := by
    rw [Cech.push, h.swap W s i j t hl]
    exact map_neg (f.hom.app _).hom _

lemma push_δ (f : A ⟶ B) (a : Raw U A) : push f (δ a) = δ (push f a) :=
  funext fun W => funext fun l => Rows.boundary_hom (f.hom.app _).hom (a W) l

lemma push_zero_comp {D : AbSheaf X} {f : A ⟶ B} {g : B ⟶ D} (e : f ≫ g = 0)
    (a : Raw U A) : Agree (push g (push f a)) 0 := by
  intro W l _
  exact ConcreteCategory.congr_hom (congrArg (fun p : A ⟶ D => p.hom.app (op W)) e) (a W l)

lemma correct {n : ℕ} {a y : Raw U (I A n)} {c : Raw U (I A (n+1))}
    (ha : Good k a) (hy : Good k y) (he : Agree (push (d A n) a) c)
    (hz : Agree (push (d A n) y) 0) (hδ : Agree (δ y) (δ a)) :
    Good k (a-y) ∧ Agree (δ (a-y)) 0 ∧ Agree (push (d A n) (a-y)) c := by
  refine ⟨Rows.goodSub ha hy, ?_, ?_⟩
  · intro W l hl
    exact (Rows.boundary_sub (a W) (y W) l).trans (sub_eq_zero.mpr (hδ W l hl).symm)
  · intro W l hl
    refine (map_sub ((d A n).hom.app (op W)).hom (a W l) (y W l)).trans ?_
    change push (d A n) a W l - push (d A n) y W l = _
    rw [he W l hl, hz W l hl]
    exact sub_zero _

/-- Starting from a Čech primitive of the last entry, work back through the
descent equations. At each stage the correction is vertically closed. -/
lemma correction {n : ℕ} {c : Raw U (I A n)} {z b : Raw U A}
    (h : Steps U A n (k+1) c z) (hb : Good (k+n) b) (e : Agree (δ b) z) :
    ∃ y : Raw U (I A n), Good k y ∧ Agree (push (d A n) y) 0 ∧ Agree (δ y) c := by
  induction n generalizing k with
  | zero =>
    rw [Steps] at h
    obtain ⟨w,_⟩ := (augmented A).2.1
    rw [complex_d] at w
    refine ⟨push ((germs X).app A) b, hb.push _, push_zero_comp w b, ?_⟩
    erw [← push_δ]
    intro W l hl
    exact (congrArg (fun s => ((germs X).app A).hom.app (op W) s) (e W l hl)).trans (h W l hl)
  | succ n ih =>
    rw [Steps] at h
    obtain ⟨a,ha,he,h⟩ := h
    obtain ⟨y,hy,hy0,hyδ⟩ := ih h (by rwa [Nat.add_right_comm k 1 n])
    obtain ⟨hg,h0,hc⟩ := correct ha hy he hy0 hyδ
    obtain ⟨t,ht,et⟩ := (rows U (I A n) (flabby_C _)).2.2 k _ hg h0
    refine ⟨push (d A n) t, ht.push _, push_zero_comp (square (germs X) A n) t, ?_⟩
    rw [← push_δ]
    intro W l hl
    exact (congrArg (fun s => (d A n).hom.app (op W) s) (et W l hl)).trans (hc W l hl)

lemma pull_aug (r : Refinement V U) (s : Sec A ⊤) : pull r (aug U s) = aug V s := by
  funext W l
  cases l <;> simp [pull, aug]

/-- A coboundary on any further refinement gives a global Godement primitive. -/
theorem primitive : primitiveType.{u} := by
  intro X A n c U z _ h V r b hb e
  have hs := h.pull r
  rw [pull_δ, pull_aug, Steps] at hs
  obtain ⟨a,ha,he,h'⟩ := hs
  obtain ⟨y,hy,hy0,hyδ⟩ := correction h' (by rwa [Nat.add_comm 1 n]) e
  obtain ⟨hg,h0,hc⟩ := correct ha hy he hy0 hyδ
  obtain ⟨t,ht,et⟩ := (rows V (I A n) (flabby_C _)).2.2 0 _ hg h0
  refine ⟨t ⊤ [], ?_⟩
  have cov : (⊤ : Opens X) ≤ iSup V.sets := by
    intro x _
    exact Opens.mem_iSup.mpr (V.covers x)
  apply TopCat.Sheaf.eq_of_locally_eq' (I A (n+1)) V.sets ⊤ (fun _ => homOfLE le_top) cov
  intro i
  have fit : Fits V (V.sets i) [i] := Rows.fitCons (by simp [Fits]) le_rfl
  have h1 := et _ _ fit
  have h2 := hc _ _ fit
  change res _ le_top ((d A n).hom.app (op ⊤) (t ⊤ [])) = res _ le_top c
  rw [res_push, ht.natural ⊤ _ le_top [] (by simp [Fits])]
  simp only [δ, boundary, sub_zero, aug, ite_true, push] at h1 h2
  rw [h1]
  exact h2

lemma Fits.smaller {W T : Opens X} {l} (h : Fits U W l) (p : T ≤ W) : Fits U T l :=
  fun i hi => p.trans (h i hi)

lemma Fits.swap {W : Opens X} {s i j t}
    (h : Fits U W (s ++ i :: j :: t)) : Fits U W (s ++ j :: i :: t) := by
  intro x hx
  apply h x
  simp only [List.mem_append, List.mem_cons] at *
  tauto

lemma kernel_lift {a : Raw U ((C X).obj A)} (ha : Good k a)
    (hz : Agree (push (d A 0) a) 0) :
    ∃ z : Raw U A, Good k z ∧ Agree (push ((germs X).app A) z) a := by
  classical
  obtain ⟨hm,⟨w,he⟩,_⟩ := augmented A
  have lift (W : Opens X) (l : List (Idx U)) :
      ∃ s : Sec A W, Fits U W l → ((germs X).app A).hom.app (op W) s = a W l := by
    by_cases hl : Fits U W l
    · have : Limits.PreservesFiniteLimits (onOpen W) :=
        inferInstanceAs (Limits.PreservesFiniteLimits
          (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
            (evaluation _ _).obj (op W)))
      have hex := he.map_of_mono_of_preservesKernel (onOpen W) hm (by infer_instance)
      obtain ⟨s,hs⟩ := (ShortComplex.ab_exact_iff _).mp hex (a W l) (by
        change (((complex X).obj A).d 0 1).hom.app (op W) (a W l) = 0
        rw [complex_d]
        exact hz W l hl)
      exact ⟨s, fun _ => hs⟩
    exact ⟨0, fun h => (hl h).elim⟩
  choose z ez using lift
  refine ⟨z, ⟨?_,?_,?_,?_⟩, ez⟩
  · intro W T p l hl
    apply germs_injective A T
    erw [← res_push, ez W l hl, ha.natural W T p l hl, ez T l (hl.smaller p)]
  · intro W l hl hn
    apply germs_injective A W
    rw [ez W l hl, ha.support W l hl hn]
    exact (map_zero (((germs X).app A).hom.app _).hom).symm
  · intro W l hl hn
    apply germs_injective A W
    rw [ez W l hl, ha.repeat_zero W l hl hn]
    exact (map_zero (((germs X).app A).hom.app _).hom).symm
  · intro W s i j t hl
    apply germs_injective A W
    rw [ez W _ hl, ha.swap W s i j t hl, ← ez W _ hl.swap]
    exact (map_neg (((germs X).app A).hom.app _).hom _).symm

lemma Agree.δ {a b : Raw U A} (e : Agree a b) : Agree (Cech.δ a) (Cech.δ b) :=
  fun W l hl => Rows.congrB (a W) (b W) l fun t ht => e W t (Rows.fitSub hl ht)

lemma δ_zero : δ (0 : Raw U A) = 0 :=
  funext fun W => funext fun l => Rows.zeroB (fun _ => (0 : Sec A W)) l fun _ _ _ => rfl

/-- A closed entry in positive degree comes from the next cokernel.
Lift through the quotient projection on one common refinement. -/
lemma lift_cycle [CompactSpace X] [MetrizableSpace X]
    {n : ℕ} {a : Raw U (I A (n+1))} (ha : Good k a) (hk : 0 < k)
    (hz : Agree (push (d A (n+1)) a) 0) :
    ∃ (V : Cover X) (r : Refinement V U) (b : Raw V (I A n)),
      Good k b ∧ Agree (push (d A n) b) (pull r a) := by
  let D := (stage (germs X) n).obj A
  let B := (quotient (germs X)).obj D
  obtain ⟨z,hz',e⟩ := kernel_lift (A := B) ha hz
  let f : I A n ⟶ B := Limits.cokernel.π ((germs X).app D)
  have hf : abEpi f := by
    intro x
    have hm : Mono ((germs X).app D) := germsMono D
    have he : (ShortComplex.mk _ _ (Limits.cokernel.condition ((germs X).app D))).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) hm (by dsimp; infer_instance)
    exact (AddCommGrpCat.epi_iff_surjective _).mp (he.map (atPoint x)).epi_g
  obtain ⟨V,r,b,hb,eb⟩ := Lifting.lift f hf U k z hz' hk
  refine ⟨V,r,b,hb,fun W l h => ?_⟩
  exact (congrArg (fun s => ((germs X).app B).hom.app (op W) s) (eb W l h)).trans
    (e W _ (h.map r))

def Refinement.comp {T : Cover X} (s : Refinement T V) (r : Refinement V U) :
    Refinement T U := ⟨r.idx ∘ s.idx, fun i => (s.le i).trans (r.le _)⟩

lemma pull_comp {T : Cover X} (s : Refinement T V) (r : Refinement V U) (a : Raw U A) :
    pull (s.comp r) a = pull s (pull r a) := by
  funext W l
  simp [pull, Refinement.comp]

/-- Induct down the resolution, pulling all the earlier entries to the final cover. -/
lemma staircase [CompactSpace X] [MetrizableSpace X]
    {n : ℕ} {a : Raw U (I A n)} (ha : Good k a) (hk : 0 < k)
    (hz : Agree (push (d A n) a) 0) (hc : Agree (δ a) 0) :
    ∃ (V : Cover X) (r : Refinement V U) (z : Raw V A), Good (k+n) z ∧
      Agree (δ z) 0 ∧ Steps V A n k (pull r a) z := by
  induction n generalizing U k with
  | zero =>
    obtain ⟨z,hz',e⟩ := kernel_lift ha hz
    refine ⟨U, ⟨id,fun _ => le_rfl⟩, z, hz', ?_, ?_⟩
    · have eq := e.δ
      erw [← push_δ] at eq
      intro W l h
      apply germs_injective A W
      exact ((eq W l h).trans (hc W l h)).trans (map_zero (((germs X).app A).hom.app _).hom).symm
    · rw [Steps]
      intro W l h
      simpa only [pull, List.map_id] using (show push ((germs X).app A) z W l = a W l from e W l h)
  | succ n ih =>
    obtain ⟨V,r,b,hb,eb⟩ := lift_cycle ha hk hz
    obtain ⟨hg,h0⟩ := (rows V (I A n) (flabby_C _)).2.1 k b hb
    have hv : Agree (push (d A n) (δ b)) 0 := by
      rw [push_δ]
      have e := eb.δ
      rw [← pull_δ] at e
      exact fun W l h => (e W l h).trans (hc W _ (h.map r))
    obtain ⟨T,s,z,hz',hδ,hs⟩ := ih hg (Nat.succ_pos _) hv h0
    refine ⟨T,s.comp r,z,by rwa [Nat.add_right_comm k 1 n] at hz',hδ,?_⟩
    rw [Steps, pull_comp]
    exact ⟨_,hb.pull s,eb.pull s,by rwa [pull_δ] at hs⟩

lemma good_aug (U : Cover X) (c : Sec A ⊤) : Good 0 (aug U c) where
  natural W T p l _ := by
    cases l with
    | nil => exact (A.obj.map_comp_apply (homOfLE (show W ≤ ⊤ from le_top)).op
        (homOfLE p).op c).symm
    | cons => exact map_zero (res A p)
  support W l _ hn := by cases l <;> simp_all [aug]
  repeat_zero W l _ hn := by cases l <;> simp_all [aug]
  swap W s i j t _ := by simp [aug]

/-- Descend a positive global cocycle, starting from an arbitrary finite cover. -/
theorem descent : descentType.{u} := by
  intro X _ _ A n c hc U
  obtain ⟨hg,h0⟩ := (rows U (I A (n+1)) (flabby_C _)).2.1 0 _ (good_aug U c)
  have h : Agree (push (d A (n+1)) (aug U c)) 0 := by
    intro W l _
    cases l with
    | nil =>
      change (d A (n+1)).hom.app (op W) (res _ le_top c) = 0
      rw [← res_push, hc, map_zero]
    | cons => exact map_zero ((d A (n+1)).hom.app _).hom
  have hv := h.δ
  rw [δ_zero, ← push_δ] at hv
  obtain ⟨V,r,z,hz,hδ,hs⟩ := staircase hg (by decide) hv h0
  rw [pull_δ, pull_aug] at hs
  exact ⟨V,⟨r⟩,z,by rwa [Nat.add_comm 1] at hz,hδ,hs⟩

end FourVolumes.AN05.Cech
