import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SUnitAngularOrientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_2

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
namespace JointTopology.AngularOrientation
open Incidence
open CategoryTheory HomologicalComplex Topology Set HandleData SurgeryData LayerData DiskCopies DiskSpec
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation LocalDegree ChartSignSpec
open P202Specs.RelativeFundamentalClass.Triple
open Real Filter P202Specs.SingularChains

private def turn (a : ℝ) (z : E 2) : E 2 :=
  !₂[cos a * z 0 - sin a * z 1, sin a * z 0 + cos a * z 1]

private lemma norm_turn (a : ℝ) (z : E 2) : ‖turn a z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  change (cos a * z 0 - sin a * z 1)^2 + (sin a * z 0 + cos a * z 1)^2 = _
  linear_combination ((z 0)^2 + (z 1)^2) * cos_sq_add_sin_sq a

private def rot (a : ℝ) (x : Surface 1) : Surface 1 :=
  ⟨⟨turn a x.val.val, by
    rw [Metric.mem_closedBall,dist_zero_right,norm_turn]
    exact le_of_eq x.property⟩, show ‖turn a x.val.val‖ = 1 by rw [norm_turn]; exact x.property⟩

private lemma rot_inj (a : ℝ) : Function.Injective (rot a) := by
  have h (x : Surface 1) : rot (-a) (rot a x) = x := by
    apply Subtype.ext
    apply Subtype.ext
    change turn (-a) (turn a x.val.val) = x.val.val
    generalize x.val.val = z
    ext i
    fin_cases i <;> simp [turn]
    · linear_combination z 0 * cos_sq_add_sin_sq a
    · linear_combination z 1 * cos_sq_add_sin_sq a
  exact Function.LeftInverse.injective (g := rot (-a)) h

private lemma rot_cont {X : Type} [TopologicalSpace X] {a : X → ℝ} {x : X → Surface 1}
    (ha : Continuous a) (hx : Continuous x) : Continuous (fun p => rot (a p) (x p)) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have hz : Continuous (fun p => (x p).val.val : X → E 2) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp hx)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun p => (turn (a p) (x p).val.val).ofLp) ?_
  apply continuous_pi
  have hc (j : Fin 2) : Continuous (fun p => (x p).val.val j) := (PiLp.continuous_apply _ _ j).comp hz
  intro i
  fin_cases i <;> simp [turn] <;> fun_prop

private def rotation (a : ℝ) (x : Surface 1) :
    localPair (Surface 1) x ⟶ localPair (Surface 1) (rot a x) :=
  ⟨TopCat.ofHom ⟨rot a,rot_cont continuous_const continuous_id⟩,
    fun _ hz e => hz (rot_inj a e)⟩

private def isotopy (a : ℝ) (x : Surface 1) :
    TopCat.Homotopy (𝟙 _) (rotation a x).map where
  toFun := fun p : unitInterval × Surface 1 => rot (p.1.val * a) p.2
  continuous_toFun := rot_cont (by fun_prop) continuous_snd
  map_zero_left := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    change turn ((0 : unitInterval).val * a) z.val.val = z.val.val
    ext i
    fin_cases i <;> simp [turn]
  map_one_left := by
    intro z
    change rot ((1 : unitInterval).val * a) z = rot a z
    simp

private abbrev F := relativeHomologyFunctor.{0,0,0} ℤ ℤ 1
private abbrev Abs := P202Specs.SingularChains.homology ℤ ℤ (Surface 1) 1
private def loc (v : Abs) (x : Surface 1) :=
  restrictPoint ℤ (mem_univ x) 1 (absoluteToSupported ℤ (Surface 1) 1 v)

private lemma loc_eq (v : Abs) (x : Surface 1) :
    loc v x = homologyMap (projection HandleBoundary.K (localPair (Surface 1) x)) 1 v := by
  let c := pointMap (mem_univ x)
  change homologyMap (relativeMap HandleBoundary.K c) 1
    (homologyMap (projection HandleBoundary.K _) 1 v) = _
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, projection_map,
    show c.map = 𝟙 _ from rfl, HandleBoundary.K.map_id, Category.id_comp]
  rfl

/- The boundary of the disk class is an absolute class. Homotopy invariance
therefore applies before restricting it at the two centers. -/
private lemma transport (v : Abs) (a : ℝ) (x : Surface 1) :
    F.map (rotation a x) (loc v x) = loc v (rot a x) := by
  rw [loc_eq,loc_eq]
  have he := (P202.PrismHomotopy.homology ℤ ℤ (isotopy a x) 1).1
  rw [CategoryTheory.Functor.map_id] at he
  change 𝟙 _ = homologyMap (HandleBoundary.K.map (rotation a x).map) 1 at he
  change homologyMap (relativeMap HandleBoundary.K (rotation a x)) 1 _ = _
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, projection_map,
    homologyMap_comp, ← he, Category.id_comp]
  rfl

private def Angular {x : Surface 1} (p : Chart 1 x) :=
  ∃ θ : ℝ, ∀ᶠ z : E 1 in 𝓝 0,
    (p.e z).val.val = !₂[cos (θ + z 0), sin (θ + z 0)]

private lemma align {x y : Surface 1} (p : Chart 1 x) (q : Chart 1 y)
    (hp : Angular p) (hq : Angular q) :
    ∃ a : ℝ, ∀ᶠ z : E 1 in 𝓝 0, rot a (p.e z) = q.e z := by
  obtain ⟨b,hb⟩ := hp
  obtain ⟨c,hc⟩ := hq
  refine ⟨c-b, ?_⟩
  filter_upwards [hb,hc] with z hz hk
  apply Subtype.ext
  apply Subtype.ext
  change turn (c-b) (p.e z).val.val = (q.e z).val.val
  rw [hz,hk]
  have e : c + z 0 = c-b + (b + z 0) := by ring
  rw [e,cos_add (c-b),sin_add (c-b)]
  ext i
  fin_cases i <;> simp [turn]

private lemma generated {X : Type} [TopologicalSpace X] [T1Space X]
    {x : X} {p : Chart 1 x} {s : ℤˣ} {v : LocalGroup ℤ X x 1}
    (h : Signed ℤ p s v) : IsGenerator ℤ v := by
  obtain ⟨u,⟨⟨z,hz,rfl⟩,hu⟩,_⟩ := LocalDegree.generator ℤ 1 X x p s
  obtain ⟨w,hw,rfl⟩ := h
  have hi := DChartSign.patchIso ℤ p.domain 1
  have e : w = z := (ModuleCat.mono_iff_injective _).mp (inferInstanceAs
    (Mono ((relativeHomologyFunctor ℤ ℤ 1).map p.domain.cut.inclusion)))
    ((DLinearSign.oriented_eq ℤ _ _ hw).trans (DLinearSign.oriented_eq ℤ _ _ hz).symm)
  rw [e]
  exact hu

private lemma sameSign {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {x : X} {y : Y} (p : Chart 1 x) (q : Chart 1 y)
    (g : localPair X x ⟶ localPair Y y)
    (h : ∀ᶠ z in 𝓝 (0 : E 1), g.map (p.e z) = q.e z)
    {s t : ℤˣ} {v : LocalGroup ℤ X x 1} {w : LocalGroup ℤ Y y 1}
    (hs : Signed ℤ p s v) (ht : Signed ℤ q t w) (he : F.map g v = w) :
    s.val * t.val = 1 := by
  have hg := generated ht
  obtain ⟨u,hu,eu⟩ := hs
  obtain ⟨r,hr,er⟩ := ht
  have germ : Germ (id : E 1 → E 1) (frame 1) := ⟨rfl,contDiffAt_id,hasFDerivAt_id _⟩
  have tr := (DChartSign.transition ℤ 1 _ _ id (frame 1) germ p.domain q.domain Y y
    (p.param p.domain Subset.rfl ≫ g) (q.param q.domain Subset.rfl)
    (by
      filter_upwards [h] with z hz
      intro a ha b hb
      change g.map (p.e a.val) = q.e b.val
      rw [ha,hb]
      exact hz)
    (frame 1) (frame 1) s t u r hu hr).1
  have sig : LinearSignSpec.sign (((frame 1).trans (frame 1)).trans (frame 1).symm) = 1 := by
    change (if 0 < (LinearEquiv.det (LinearEquiv.refl ℝ (E 1))).val then (1 : ℤ) else -1) = 1
    simp
  rw [CategoryTheory.Functor.map_comp, ModuleCat.comp_apply, eu, er, sig, mul_one] at tr
  change F.map g v = _ at tr
  rw [he] at tr
  have cancel {V : Type} [AddCommGroup V] [Module ℤ V] (b : V) (hb : IsGenerator ℤ b)
      (m : ℤ) (hm : m • b = b) : m = 1 := by
    have conv (R : Type) [CommRing R] [Module R V] (n : ℤ) :
        (n : R) • b = n • b := Int.cast_smul_eq_zsmul R n b
    apply hb.1
    simpa only [Int.cast_id, one_smul] using
      ((conv ℤ m).trans (hm.trans ((one_smul ℤ b).symm.trans (conv ℤ 1).symm)))
  exact cancel w hg _ tr.symm

private lemma angular_product (v : Abs) {x y : Surface 1} (p : Chart 1 x)
    (q : Chart 1 y) (hp : Angular p) (hq : Angular q) {s t : ℤˣ}
    (hs : Signed ℤ p s (loc v x)) (ht : Signed ℤ q t (loc v y)) :
    s.val * t.val = 1 := by
  obtain ⟨a,ha⟩ := align p q hp hq
  have hy : rot a x = y := by simpa only [p.center,q.center] using ha.self_of_nhds
  subst y
  letI : T2Space (Surface 1) := (P202.SpheresDisks.diskBoundaryHomeomorph 2).symm.t2Space
  exact sameSign p q (rotation a x) ha hs ht (transport v a x)

private abbrev ExactDisk := DegreewiseShortExact (sequence HandleBoundary.K (diskPair 2))

theorem agreement : statement := by
  obtain ⟨f,hf⟩ := DiskProduct.radial 2
  obtain ⟨w,_,hw⟩ := ((DiskProduct.comparison ℤ 2).2.2 f hf).1
  let bd (e : ExactDisk) : Abs := connecting e 2 1 (by simp) w
  let Occurs (s : ℤˣ) := ∃ (e : ExactDisk) (x : Surface 1) (p : Chart 1 x),
    Angular p ∧ Signed ℤ p s (loc (bd e) x)
  -- Compare any two signs that occur. Proof irrelevance identifies their LES data.
  have common : ∃ r : ℤˣ, ∀ s, Occurs s → s.val * r.val = 1 := by
    by_cases ex : ∃ s, Occurs s
    · obtain ⟨r,e,y,q,hq,hr⟩ := ex
      refine ⟨r, ?_⟩
      rintro s ⟨e',x,p,hp,hs⟩
      have he : e' = e := Subsingleton.elim _ _
      subst e'
      exact angular_product (bd e) p q hp hq hs hr
    · exact ⟨1,fun s h => (ex ⟨s,h⟩).elim⟩
  obtain ⟨r,hr⟩ := common
  let q := BeltCount.standard 1
  obtain ⟨o,⟨ho,go⟩,_⟩ := LocalDegree.generator ℤ 1 (E 1) 0 q r
  refine ⟨w,o,hw,go,?_⟩
  intro e v x p hp s t ht hs
  have hsr := hr s ⟨e,x,p,hp,hs⟩
  have htr := sameSign q q (𝟙 _) (Eventually.of_forall fun _ => rfl) ht ho (by
    rw [CategoryTheory.Functor.map_id]; rfl)
  have he : s.val = t.val := mul_right_cancel₀ r.ne_zero (hsr.trans htr.symm)
  rw [he]
  rcases Int.units_eq_one_or t with h|h <;> simp [h]

end JointTopology.AngularOrientation
