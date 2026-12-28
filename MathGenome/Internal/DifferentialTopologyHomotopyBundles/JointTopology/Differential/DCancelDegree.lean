import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCancelDegree
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_2
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.PoincareDuality

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
open CategoryTheory HomologicalComplex
open P202Specs.LocalOrientation P202Specs.CompactOrientation
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.SpheresDisks P202Specs.PrismHomotopy P202Specs.ChainLES
namespace JointTopology.CancelDegree
open DiskSpec LinearSignSpec ChartSignSpec Homotopy.C1_1.Spec Homotopy.HDiskClass.Spec
open scoped ContDiff
variable {n : ℕ}

abbrev F (n : ℕ) := relativeHomologyFunctor.{0,0,0} ℤ ℤ (n : ℤ)

def recenter (a : E n) : localPair (E n) a ⟶ punctured n where
  map := TopCat.ofHom ⟨fun x : E n => x - a, by fun_prop⟩
  mapsTo := fun _ h e => h (sub_eq_zero.mp e)

lemma recenter_inj (a : E n) : Function.Injective ((F n).map (recenter a)) := by
  let l : punctured n ⟶ localPair (E n) a :=
    ⟨TopCat.ofHom ⟨fun x : E n => x + a, by fun_prop⟩, fun x h e =>
      h (add_right_cancel (e.trans (zero_add a).symm))⟩
  have he : recenter a ≫ l = 𝟙 _ := by
    apply PairMap.ext
    ext x
    exact sub_add_cancel (id (α := E n) x) a
  have hl : Function.LeftInverse ((F n).map l) ((F n).map (recenter a)) := by
    intro x
    rw [← ModuleCat.comp_apply, ← Functor.map_comp, he, CategoryTheory.Functor.map_id]
    rfl
  exact hl.injective

def outer {P : Set (E n)} {ρ : ℝ} (hp : 0 < ρ) (hs : ∀ x ∈ P, ‖x‖ < ρ) :
    diskPair n ⟶ supportedPair (E n) P where
  map := TopCat.ofHom ⟨fun x : P202.Cellular.Disk n => ρ • x.val, by fun_prop⟩
  mapsTo := by
    intro x hx h
    change ‖x.val‖ = 1 at hx
    have ht := hs (ρ • x.val) h
    simp [norm_smul,Real.norm_of_nonneg hp.le,hx] at ht

lemma outer_coord {P : Set (E n)} {ρ : ℝ} (hp : 0 < ρ)
    (hs : ∀ x ∈ P, ‖x‖ < ρ) {a : E n} (ha : a ∈ P) :
    (F n).map (outer hp hs ≫ pointMap ha ≫ recenter a) = (F n).map (intoLocal n) := by
  let h : PairHomotopy (intoLocal n) (outer hp hs ≫ pointMap ha ≫ recenter a) := {
    homotopy := {
      toFun := fun z : unitInterval × P202.Cellular.Disk n =>
        (1 - z.1.val + z.1.val * ρ) • z.2.val - z.1.val • a
      continuous_toFun := by fun_prop
      map_zero_left := by
        intro x
        change (1 - (0 : ℝ) + 0 * ρ) • x.val - (0 : ℝ) • a = x.val
        simp
      map_one_left := by
        intro x
        change (1 - (1 : ℝ) + 1 * ρ) • x.val - (1 : ℝ) • a = ρ • x.val - a
        simp }
    preserves := by
      intro t x e
      change (1 - t.val + t.val * ρ) • x.val.val - t.val • a = 0 at e
      have eq := congrArg norm (sub_eq_zero.mp e)
      have hx : ‖x.val.val‖ = 1 := x.property
      rw [norm_smul, norm_smul, Real.norm_of_nonneg t.property.1,
        Real.norm_of_nonneg (add_nonneg (sub_nonneg.mpr t.property.2)
          (mul_nonneg t.property.1 hp.le)), hx, mul_one] at eq
      rcases t.property.1.eq_or_lt with ht|ht
      · simp [← ht] at eq
      linarith [mul_lt_mul_of_pos_left (hs a ha) ht, t.property.2] }
  exact (P202.PrismHomotopy.relativeHomology ℤ ℤ h n).1.symm



lemma contribution {P : Set (E n)} (g : supportedPair (E n) P ⟶ punctured n)
    {a b : E n} (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b)
    (hP : ∀ x ∈ P, x = a ∨ x = b)
    (A : E n ≃L[ℝ] E n) (hg : Germ (W := E n) (fun z : E n => (g.map (z+a) : E n)) A)
    (x : LocalGroup ℤ (E n) 0 n)
    (hx : Oriented ℤ (LocalDegree.frame n) 1 x) :
    ∃ y : SupportedGroup ℤ (E n) P n,
      (F n).map (pointMap ha ≫ recenter a) y = x ∧
      (F n).map (pointMap hb) y = 0 ∧
      (F n).map g y = sign A • x := by
  let U : Patch (E n) := ⟨{z | z + a ≠ b},
    isOpen_ne_fun (continuous_id.add continuous_const) continuous_const, by simpa using hab⟩
  have avoid (z : U.cut.excised.space) : id (α := E n) z.val + a ≠ b := not_not.mp z.property
  let j : U.cut.excised ⟶ supportedPair (E n) P := {
    map := TopCat.ofHom ⟨fun z => id (α := E n) z.val + a, continuous_subtype_val.add continuous_const⟩
    mapsTo := by
      intro z hz h
      rcases hP (id (α := E n) z.val + a) h with e|e
      · exact hz (add_right_cancel (e.trans (zero_add a).symm))
      · exact avoid z e }
  obtain ⟨hi,he⟩ := DChartSign.linearization ℤ (E n) (E n) (fun z : E n => (g.map (z+a) : E n)) A
    hg U (j ≫ g) (fun _ => rfl) n
  obtain ⟨w,hw⟩ := (ModuleCat.epi_iff_surjective ((F n).map U.cut.inclusion)).mp
    (by infer_instance) x
  refine ⟨(F n).map j w, ?_, ?_, ?_⟩
  · have eq : j ≫ pointMap ha ≫ recenter a = U.cut.inclusion := by
      apply PairMap.ext
      ext z
      exact add_sub_cancel_right (id (α := E n) z.val) a
    rw [← ModuleCat.comp_apply, ← Functor.map_comp, eq]
    exact hw
  · let i : U.cut.excised ⟶ supportedPair U.cut.excised.space ∅ :=
      ⟨𝟙 _, fun _ _ => Set.notMem_empty _⟩
    let q : supportedPair U.cut.excised.space ∅ ⟶ localPair (E n) b :=
      ⟨j.map, fun z _ => avoid z⟩
    have hz : (F n).map i w = 0 :=
      (ModuleCat.isZero_iff_subsingleton.mp
        (P202.CompactOrientation.emptySupport_isZero ℤ (M := U.cut.excised.space) n)).elim _ _
    rw [← ModuleCat.comp_apply, ← Functor.map_comp, show j ≫ pointMap hb = i ≫ q from rfl,
      Functor.map_comp, ModuleCat.comp_apply, hz, map_zero]
  · rw [← ModuleCat.comp_apply, ← Functor.map_comp, he, ModuleCat.comp_apply, hw]
    have ht := DLinearSign.action ℤ n _ _ (LocalDegree.frame n) (LocalDegree.frame n)
      A 1 1 x x hx hx
    simp only [Units.val_one,one_mul] at ht
    exact ht

lemma cast_sign (A : E n ≃L[ℝ] E n) :
    (sign A : ℝ) = Real.sign (LinearEquiv.det A.toLinearEquiv).val := by
  unfold sign
  split_ifs with h
  · rw [Real.sign_of_pos h, Int.cast_one]
  · rw [Real.sign_of_neg (lt_of_le_of_ne (le_of_not_gt h) (Units.ne_zero _)), Int.cast_neg, Int.cast_one]

lemma relative_zero {a b : E n} (hab : a ≠ b)
    (g : supportedPair (E n) {a,b} ⟶ punctured n)
    (A B : E n ≃L[ℝ] E n)
    (ha : Germ (W := E n) (fun z : E n => g.map (z+a)) A)
    (hb : Germ (W := E n) (fun z : E n => g.map (z+b)) B)
    (hop : Real.sign (LinearEquiv.det A.toLinearEquiv).val =
      -Real.sign (LinearEquiv.det B.toLinearEquiv).val)
    {ρ : ℝ} (hp : 0 < ρ) (hs : ∀ x ∈ ({a,b} : Set (E n)), ‖x‖ < ρ) :
    ∃ c : (F n).obj (diskPair n), c ≠ 0 ∧ (F n).map (outer hp hs ≫ g) c = 0 := by
  obtain ⟨x,⟨hx,hgen⟩,_⟩ := DLinearSign.generators ℤ n _ (LocalDegree.frame n) 1
  have hi : IsIso ((F n).map (intoLocal n)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp
      ((quasiIso_iff _).mp (DiskProduct.diskToLocal ℤ n) n)
  obtain ⟨c,hc⟩ := (ModuleCat.epi_iff_surjective ((F n).map (intoLocal n))).mp
    inferInstance x
  refine ⟨c, fun e => ?_, ?_⟩
  · rw [e,map_zero] at hc
    exact zero_ne_one (hgen.1 (a₁ := 0) (a₂ := 1) (by simp [← hc]))
  have ma : a ∈ ({a,b} : Set (E n)) := by simp
  have mb : b ∈ ({a,b} : Set (E n)) := by simp
  obtain ⟨u,ua,ub,hu⟩ := contribution g ma mb hab (fun _ h => h) A ha x hx
  obtain ⟨v,vb,va,hv⟩ := contribution g mb ma hab.symm (fun _ h => Or.symm h) B hb x hx
  have e : (F n).map (outer hp hs) c = u + v := by
    apply (FiniteSupport.finite_bijective ℤ n {a,b} (by simp)).1
    funext z
    obtain ⟨z,hz⟩ := z
    change (F n).map (pointMap hz) _ = (F n).map (pointMap hz) _
    rcases (show z = a ∨ z = b from hz) with rfl|rfl
    · apply recenter_inj _
      rw [map_add, va, add_zero, ← ModuleCat.comp_apply, ← Functor.map_comp,
        ← ModuleCat.comp_apply, ← Functor.map_comp, ← ModuleCat.comp_apply,
        ← Functor.map_comp, outer_coord, hc, ua]
    · apply recenter_inj _
      rw [map_add, ub, zero_add, ← ModuleCat.comp_apply, ← Functor.map_comp,
        ← ModuleCat.comp_apply, ← Functor.map_comp, ← ModuleCat.comp_apply,
        ← Functor.map_comp, outer_coord, hc, vb]
  have hsign : sign A = -sign B := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_neg,cast_sign,cast_sign,hop]
  rw [Functor.map_comp,ModuleCat.comp_apply,e,map_add,hu,hv,hsign]
  change (-sign B) • x + sign B • x = (0 : LocalGroup ℤ (E n) 0 n)
  exact (congrArg (fun y => y + sign B • x) (neg_zsmul x (sign B))).trans (neg_add_cancel _)


variable {d : ℕ}

def onSphere (d : ℕ) : (diskPair (d+1)).sub ⟶ TopCat.of (Sphere d) :=
  TopCat.ofHom ⟨fun z => ⟨z.val.val, by
    rw [Metric.mem_sphere,dist_zero_right]
    exact z.property⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def fromSphere (d : ℕ) : TopCat.of (Sphere d) ⟶ (diskPair (d+1)).sub :=
  TopCat.ofHom ⟨fun z => ⟨⟨z.val, Metric.sphere_subset_closedBall z.property⟩,
    by change ‖z.val‖ = 1; exact mem_sphere_zero_iff_norm.mp z.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

abbrev Deleted (n : ℕ) := {z : E n // z ≠ 0}

def normalize (d : ℕ) : (punctured (d+1)).sub ⟶ TopCat.of (Sphere d) :=
  TopCat.ofHom ⟨fun z : Deleted (d+1) => ⟨‖z.val‖⁻¹ • z.val, by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.property)]⟩,
    ((continuous_subtype_val.norm.inv₀ (fun z : Deleted (d+1) =>
      norm_ne_zero_iff.mpr z.property)).smul continuous_subtype_val).subtype_mk _⟩

lemma boundary_zero (hd : 1 ≤ d) (p : diskPair (d+1) ⟶ punctured (d+1))
    (c : (F (d+1)).obj (diskPair (d+1))) (hc : c ≠ 0) (hz : (F (d+1)).map p c = 0) :
    ∃ b : (H d).obj (TopCat.of (Sphere d)), b ≠ 0 ∧
      (H d).map (fromSphere d ≫ p.restrict ≫ normalize d) b = 0 := by
  obtain ⟨h,_,hn⟩ := P202.RelativeSingularChains.ordinary_les.{0,0,0} ℤ ℤ
  let P := diskPair (d+1)
  let Q := punctured (d+1)
  have hrel : (ComplexShape.down ℤ).Rel ((d+1 : ℕ) : ℤ) (d : ℤ) := by simp
  let δ (X : Pair.{0}) : (F (d+1)).obj X ⟶ (H d).obj X.sub := connecting (h X) _ _ hrel
  have : ContractibleSpace P.space := P202.SpheresDisks.disk_contractible _
  have : Nonempty P.space := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let e := (shortExact_of_degreewise_shortExact _ (h P)).δIso _ _ hrel
    (P202.PoincareDuality.ordinary_contractible_other ℤ P.space _ (by omega))
    (P202.PoincareDuality.ordinary_contractible_other ℤ P.space _ (by omega))
  have hi : IsIso (δ P) := show IsIso e.hom from inferInstance
  have he : (H d).map p.restrict (δ P c) = 0 := by
    have eq : δ P ≫ (H d).map p.restrict = (F (d+1)).map p ≫ δ Q :=
      (hn P Q p).2.2 _ _ hrel
    rw [← ModuleCat.comp_apply, eq, ModuleCat.comp_apply, hz, map_zero]
  have retract : (H d).map (fromSphere d) ((H d).map (onSphere d) (δ P c)) = δ P c := by
    rw [← ModuleCat.comp_apply, ← Functor.map_comp,
      show onSphere d ≫ fromSphere d = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
    rfl
  refine ⟨(H d).map (onSphere d) (δ P c), ?_, ?_⟩
  · intro h0
    rw [h0,map_zero] at retract
    apply hc
    apply (ModuleCat.mono_iff_injective (δ P)).mp inferInstance
    rw [map_zero]
    exact retract.symm
  rw [Functor.map_comp,ModuleCat.comp_apply,retract,Functor.map_comp,
    ModuleCat.comp_apply,he,map_zero]


def clamp (z : E n) := (max 1 ‖z‖)⁻¹ • z

lemma clamp_cont : Continuous (clamp (n := n)) :=
  ((continuous_const.max continuous_norm).inv₀ (fun z =>
    (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ‖z‖)).ne')).smul continuous_id

lemma clamp_eq {z : E n} (h : ‖z‖ ≤ 1) : clamp z = z := by
  simp [clamp,max_eq_left h]

lemma clamp_norm {z : E n} (h : 1 ≤ ‖z‖) : ‖clamp z‖ = 1 := by
  rw [clamp,max_eq_right h,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one h).ne']

lemma clamp_mem (z : E n) : clamp z ∈ Metric.closedBall (0 : E n) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases le_total ‖z‖ 1 with h|h
  · rwa [clamp_eq h]
  exact (clamp_norm h).le

open Filter Topology in
lemma clamp_germ {g : E n → E n} {a : E n} (ha : ‖a‖ < 1)
    (hz : g a = 0) (hs : ContDiffAt ℝ ∞ g a)
    {A : E n ≃L[ℝ] E n} (hd : HasFDerivAt g A.toContinuousLinearMap a) :
    Germ (fun z => g (clamp (z+a))) A := by
  have he : (fun z => g (clamp (z+a))) =ᶠ[𝓝 (0 : E n)] (fun z => g (z+a)) := by
    have ht : ContinuousAt (fun z : E n => ‖z+a‖) 0 := by fun_prop
    filter_upwards [ht.eventually (gt_mem_nhds (by simpa using ha))] with z h
    exact congrArg g (clamp_eq (le_of_lt h))
  rw [← zero_add a] at hs hd
  refine ⟨by simp [clamp_eq ha.le,hz], ?_, ?_⟩
  · exact ((hs.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp 0
      (show ContDiffAt ℝ 1 (fun z : E n => z+a) 0 by fun_prop)).congr_of_eventuallyEq he
  · have ht : HasFDerivAt (fun z : E n => z+a) (ContinuousLinearMap.id ℝ (E n)) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) (0 : E n)).add_const a
    exact (hd.comp 0 ht).congr_of_eventuallyEq he


theorem degree : degreeType := by
  intro d hd g hs a b hab hz A B hA hB hop ρ hp hr ha hb
  let P : Set (E (d+1)) := {a,b}
  have hP : ∀ x ∈ P, ‖x‖ < ρ := by
    intro x hx
    rcases (show x = a ∨ x = b from hx) with rfl|rfl
    · exact ha
    · exact hb
  have hm (x : E (d+1)) (h : ‖x‖ < ρ) : x ∈ Metric.closedBall (0 : E (d+1)) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (h.trans hr).le
  let G : supportedPair (E (d+1)) P ⟶ punctured (d+1) := {
    map := TopCat.ofHom ⟨fun z : E (d+1) => g (clamp z), by
      apply continuous_iff_continuousAt.mpr
      intro z
      exact (hs _ (clamp_mem z)).continuousAt.comp clamp_cont.continuousAt⟩
    mapsTo := by
      intro z h e
      change E (d+1) at z
      have hc : clamp z ∈ P := (hz _ (clamp_mem z)).mp e
      rcases le_total ‖z‖ 1 with hl|hl
      · rw [clamp_eq hl] at hc
        exact h hc
      exact (clamp_norm hl).not_lt ((hP _ hc).trans hr) }
  have ga := clamp_germ (ha.trans hr) ((hz a (hm a ha)).mpr (.inl rfl)) (hs a (hm a ha)) hA
  have gb := clamp_germ (hb.trans hr) ((hz b (hm b hb)).mpr (.inr rfl)) (hs b (hm b hb)) hB
  obtain ⟨c,hc,he⟩ := relative_zero hab G A B ga gb hop hp hP
  let p := outer hp hP ≫ G
  obtain ⟨u,hu,hu'⟩ := boundary_zero hd p c hc he
  refine ⟨(fromSphere d ≫ p.restrict ≫ normalize d).hom, ?_, u, hu, hu'⟩
  intro z
  change ‖g (clamp (ρ • z.val))‖⁻¹ • g (clamp (ρ • z.val)) = _
  have h : ‖ρ • z.val‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hp.le, mem_sphere_zero_iff_norm.mp z.property, mul_one]
    exact hr.le
  rw [clamp_eq h]

end JointTopology.CancelDegree
