import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ConeDual
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StarStep
import Mathlib.Tactic.Ring

noncomputable section
namespace GeoVolumeTwo.StarStep
open Toric ConeDual
universe u
variable {N : Type u} [AddCommGroup N] {Δ : Set (Set (RealSpace N))}
  {A B C D S F τ : Set (RealSpace N)} {w : N}

lemma overCons {r : ℕ} (v : Fin r → N) (w : N) :
    coneOver w (positiveSpan v) = positiveSpan (Fin.cons w v) := by
  ext x
  constructor
  · rintro ⟨t,ht,y,⟨a,ha,rfl⟩,rfl⟩
    refine ⟨Fin.cons t a, ?_, by simp [Fin.sum_univ_succ]⟩
    intro i; cases i using Fin.cases with
    | zero => simpa using ht
    | succ j => simpa using ha j
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a 0,ha 0,_,⟨fun i => a i.succ,fun i => ha _,rfl⟩,by simp [Fin.sum_univ_succ]⟩

lemma overRat (h : RationalPolyhedral F) : RationalPolyhedral (coneOver w F) := by
  obtain ⟨r,v,rfl⟩ := h
  exact ⟨_,_,overCons v w⟩

lemma overSub (h : RationalPolyhedral S) (hw : toReal N w ∈ S) (hi : F ⊆ S) :
    coneOver w F ⊆ S := by
  rintro _ ⟨t,ht,y,hy,rfl⟩
  have hc := (genPrimal h).closed
  exact hc.add (hc.scale ht hw) (hi hy)

lemma nested (h : IsFan Δ) (ha : A ∈ Δ) (hb : B ∈ Δ) (hi : A ⊆ B) : FaceOf A B := by
  simpa only [Set.inter_eq_self_of_subset_left hi] using (h.2.1.2.2.2 A ha B hb).2

lemma avoiding (h : FaceOf F S) (hw : toReal N w ∈ S) (hn : toReal N w ∉ F) :
    ∃ m : RealDual N, m (toReal N w) = 1 ∧ ∀ x ∈ F, m x = 0 := by
  obtain ⟨m,hm,rfl⟩ := h
  have ne : m (toReal N w) ≠ 0 := fun e => hn ⟨hw,e⟩
  refine ⟨(m (toReal N w))⁻¹ • m,by simp [ne],fun x hx => ?_⟩
  simp [show m x = 0 from hx.2]

lemma extendFace (h : FaceOf A F) (sep : ∃ m : RealDual N,
    m (toReal N w) = 1 ∧ ∀ x ∈ F, m x = 0) :
    FaceOf (coneOver w A) (coneOver w F) ∧ FaceOf A (coneOver w F) := by
  obtain ⟨m,hm,hz⟩ := sep
  obtain ⟨f,hf,rfl⟩ := h
  let g (a : ℝ) := f + (a - f (toReal N w)) • m
  have ev (a t : ℝ) (x) (hx : x ∈ F) :
      pairing (g a) (t • toReal N w + x) = t*a + f x := by
    simp [pairing,g,hm,hz x hx]
    ring
  have nn (a : ℝ) (ha : 0 ≤ a) : g a ∈ dualCone (coneOver w F) := by
    rintro _ ⟨t,ht,x,hx,rfl⟩
    rw [ev _ _ _ hx]
    exact add_nonneg (mul_nonneg ht ha) (hf x hx)
  constructor
  · refine ⟨_,nn 0 le_rfl,Set.ext fun x => ⟨?_,?_⟩⟩
    · rintro ⟨t,ht,y,⟨hy,he⟩,rfl⟩
      exact ⟨⟨t,ht,y,hy,rfl⟩,by simpa [ev _ _ _ hy] using (show f y = 0 from he)⟩
    · rintro ⟨⟨t,ht,y,hy,rfl⟩,he⟩
      exact ⟨t,ht,y,⟨hy,
        (show f y = 0 by simpa [ev _ _ _ hy] using he)⟩,rfl⟩
  · refine ⟨_,nn 1 zero_le_one,Set.ext fun x => ⟨?_,?_⟩⟩
    · rintro ⟨hx,he⟩
      exact ⟨⟨0,le_rfl,x,hx,by simp⟩,by simpa [show f x = 0 from he] using ev 1 0 x hx⟩
    · rintro ⟨⟨t,ht,y,hy,rfl⟩,he⟩
      rw [ev _ _ _ hy,mul_one] at he
      have hn : 0 ≤ f y := hf y hy
      have : t = 0 := by linarith
      simpa [this] using (show y ∈ {x ∈ F | pairing f x = 0} from ⟨hy,by unfold pairing; linarith⟩)

lemma splitFace (h : FaceOf A (coneOver w F)) (hr : RationalPolyhedral F) :
    ∃ B, FaceOf B F ∧ (A = B ∨ A = coneOver w B) := by
  obtain ⟨f,hf,rfl⟩ := h
  have hn : f ∈ dualCone F := fun x hx => hf x ⟨0,le_rfl,x,hx,by simp⟩
  have hw : 0 ≤ f (toReal N w) :=
    hf _ ⟨1,zero_le_one,0,(genPrimal hr).closed.zero,by simp⟩
  refine ⟨_,⟨f,hn,rfl⟩,?_⟩
  rcases hw.eq_or_lt with hz|hp
  · right
    ext x
    constructor
    · rintro ⟨⟨t,ht,y,hy,rfl⟩,he⟩
      exact ⟨t,ht,y,⟨hy,by simpa [pairing,hz.symm] using he⟩,rfl⟩
    · rintro ⟨t,ht,y,⟨hy,he⟩,rfl⟩
      exact ⟨⟨t,ht,y,hy,rfl⟩,by simpa [pairing,hz.symm] using he⟩
  · left
    ext x
    refine ⟨?_,fun hx => ⟨⟨0,le_rfl,x,hx.1,by simp⟩,hx.2⟩⟩
    rintro ⟨⟨t,ht,y,hy,rfl⟩,he⟩
    have ht0 : t = 0 := by
      by_contra hh
      exact (add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ht (Ne.symm hh)) hp)
        (show 0 ≤ f y from hn y hy)).ne' (by simpa [pairing] using he)
    exact ⟨by simpa [ht0] using hy,he⟩

lemma coeffLE (h : IsFan Δ) (hs : S ∈ Δ) (hw : toReal N w ∈ S)
    (hb : B ∈ Δ) (hn : toReal N w ∉ B) {x y} (hx : x ∈ S) (hy : y ∈ B)
    {t s : ℝ} (he : t • toReal N w + x = s • toReal N w + y) : t ≤ s := by
  by_contra! ht
  have hp : 0 < t-s := sub_pos.mpr ht
  have hc := (genPrimal (h.2.1.2.1 S hs).1).closed
  have eq : (t-s) • toReal N w + x = y := by
    rw [sub_smul,sub_add_eq_add_sub,he,add_sub_cancel_left]
  have hm := faceAdd (h.2.1.2.2.2 S hs B hb).1 (hc.scale hp.le hw) hx
    ⟨hc.add (hc.scale hp.le hw) hx,eq.symm ▸ hy⟩
  apply hn
  simpa [smul_smul,hp.ne'] using
    (genPrimal (h.2.1.2.1 B hb).1).closed.scale (inv_nonneg.mpr hp.le) hm.2

lemma mixed (h : IsFan Δ) (ha : A ∈ Δ) (hb : B ∈ Δ) (hn : toReal N w ∉ A)
    (hb' : toReal N w ∉ B) (hs : S ∈ Δ) (hw : toReal N w ∈ S) (hi : A ⊆ S) :
    FaceOf (coneOver w A ∩ B) (coneOver w A) ∧ FaceOf (coneOver w A ∩ B) B := by
  have eq : coneOver w A ∩ B = A ∩ B := by
    ext x
    refine ⟨?_,fun hx => ⟨⟨0,le_rfl,x,hx.1,by simp⟩,hx.2⟩⟩
    rintro ⟨⟨t,ht,y,hy,rfl⟩,hz⟩
    have he := coeffLE h hs hw hb hb' (hi hy) hz (t := t) (s := 0) (by simp)
    exact ⟨by simpa [le_antisymm he ht] using hy,hz⟩
  rw [eq]
  have hf := h.2.1.2.2.2 A ha B hb
  exact ⟨(extendFace hf.1 (avoiding (nested h ha hs hi) hw hn)).2,hf.2⟩

lemma both (h : IsFan Δ) (ha : A ∈ Δ) (hb : B ∈ Δ) (hn : toReal N w ∉ A)
    (hb' : toReal N w ∉ B) (hs : S ∈ Δ) (hw : toReal N w ∈ S) (hi : A ⊆ S)
    (hd : D ∈ Δ) (hw' : toReal N w ∈ D) (hj : B ⊆ D) :
    FaceOf (coneOver w A ∩ coneOver w B) (coneOver w A) ∧
    FaceOf (coneOver w A ∩ coneOver w B) (coneOver w B) := by
  have eq : coneOver w A ∩ coneOver w B = coneOver w (A ∩ B) := by
    ext x
    constructor
    · rintro ⟨⟨t,ht,y,hy,rfl⟩,⟨s,hs',z,hz,he⟩⟩
      have eq := le_antisymm (coeffLE h hs hw hb hb' (hi hy) hz he)
        (coeffLE h hd hw' ha hn (hj hz) hy he.symm)
      subst s
      obtain rfl := add_left_cancel he
      exact ⟨t,ht,y,⟨hy,hz⟩,rfl⟩
    · rintro ⟨t,ht,y,⟨hy,hz⟩,rfl⟩
      exact ⟨⟨t,ht,y,hy,rfl⟩,⟨t,ht,y,hz,rfl⟩⟩
  rw [eq]
  have hf := h.2.1.2.2.2 A ha B hb
  exact ⟨(extendFace hf.1 (avoiding (nested h ha hs hi) hw hn)).1,
    (extendFace hf.2 (avoiding (nested h hb hd hj) hw' hb')).1⟩

lemma newFan (h : IsFan Δ) (hw0 : toReal N w ≠ 0) : IsFan (starSubdivision Δ w) := by
  have hf := h.2.1
  refine ⟨h.1,⟨?_,?_,?_,?_⟩,Or.inl ⟨h.2.2,hw0⟩⟩
  · apply (hf.1.union (hf.1.image (coneOver w))).subset
    rintro C (⟨hc,_⟩|⟨F,hf,_,_,rfl⟩)
    · exact Or.inl hc
    · exact Or.inr ⟨F,hf,rfl⟩
  · rintro C (⟨hc,_⟩|⟨F,hF,_,⟨S,hs,hw,hi⟩,rfl⟩)
    · exact hf.2.1 C hc
    have hi' := overSub (hf.2.1 S hs).1 hw hi
    exact ⟨overRat (hf.2.1 F hF).1,fun x hx hn => (hf.2.1 S hs).2 x (hi' hx) (hi' hn)⟩
  · rintro C (⟨hc,hn⟩|⟨F,hF,hn,⟨S,hs,hw,hi⟩,rfl⟩) A ha
    · exact Or.inl ⟨hf.2.2.1 C hc A ha,fun hw => hn (faceSub ha hw)⟩
    obtain ⟨B,hb,he⟩ := splitFace ha (hf.2.1 F hF).1
    have hm := hf.2.2.1 F hF B hb
    have hn' : toReal N w ∉ B := fun hh => hn (faceSub hb hh)
    rcases he with rfl|rfl
    · exact Or.inl ⟨hm,hn'⟩
    · exact Or.inr ⟨B,hm,hn',⟨S,hs,hw,(faceSub hb).trans hi⟩,rfl⟩
  · rintro C (⟨hc,hn⟩|⟨A,ha,hn,⟨S,hs,hw,hi⟩,rfl⟩)
      D (⟨hd,hn'⟩|⟨B,hb,hn',⟨T,ht,hw',hj⟩,rfl⟩)
    · exact hf.2.2.2 C hc D hd
    · rw [Set.inter_comm]
      exact (mixed h hb hc hn' hn ht hw' hj).symm
    · exact mixed h ha hd hn hn' hs hw hi
    · exact both h ha hb hn hn' hs hw hi ht hw' hj

lemma latticeNe (hl : IsLattice N) (hw : w ≠ 0) : toReal N w ≠ 0 := by
  let := hl.2
  obtain ⟨m,hm⟩ := Module.Projective.exists_dual_ne_zero ℤ hw
  intro he
  have hh := pairing_lattice m w
  rw [he,pairing,map_zero] at hh
  exact hm (by exact_mod_cast hh.symm)

lemma coverFacet (hl : IsLattice N) (hs : IsCone S)
    (hw : toReal N w ∈ S) (hne : toReal N w ≠ 0) {x} (hx : x ∈ S) :
    ∃ F, FacetOf F S ∧ toReal N w ∉ F ∧ x ∈ coneOver w F := by
  classical
  obtain ⟨T,hf,he⟩ := facets hl hs.1
  let v := toReal N w
  let f := extendCharacter N
  have iffS (y) : y ∈ S ↔ y ∈ Submodule.span ℝ S ∧ ∀ i ∈ T, 0 ≤ f i y :=
    Set.ext_iff.mp he y
  let U := T.filter fun i => 0 < f i v
  have hu : U.Nonempty := by
    by_contra hh
    apply hne
    apply hs.2 v hw
    apply (iffS _).mpr
    refine ⟨(Submodule.span ℝ S).neg_mem (Submodule.subset_span hw),fun i hi => ?_⟩
    rw [map_neg]
    exact neg_nonneg.mpr (le_of_not_gt fun hp => hh ⟨i,Finset.mem_filter.mpr ⟨hi,hp⟩⟩)
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image U (fun i => f i x / f i v) hu
  obtain ⟨hit,hp⟩ := Finset.mem_filter.mp hi
  let t := f i x / f i v
  have ht : 0 ≤ t := div_nonneg ((iffS x).mp hx |>.2 i hit) hp.le
  have hy : x - t • v ∈ S := by
    apply (iffS _).mpr
    let hm := Submodule.span ℝ S
    refine ⟨hm.sub_mem (Submodule.subset_span hx)
      (hm.smul_mem _ (Submodule.subset_span hw)),fun j hj => ?_⟩
    rw [map_sub,map_smul,smul_eq_mul,sub_nonneg]
    rcases ((iffS v).mp hw |>.2 j hj).eq_or_lt with hz|hj'
    · rw [← hz,mul_zero]
      exact ((iffS x).mp hx).2 j hj
    exact (le_div_iff₀ hj').mp (hmin j (Finset.mem_filter.mpr ⟨hj,hj'⟩))
  refine ⟨_,hf i hit,fun h => hp.ne' h.2,t,ht,_,⟨hy,?_⟩,by simp [v]⟩
  change f i (x - t • v) = 0
  rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp.ne',sub_self]

open Filter Topology
lemma relintFace {x} (hx : x ∈ relint S)
    (ha : FaceOf A S) (hm : x ∈ A) : S ⊆ A := by
  let := moduleTopology ℝ (RealSpace N)
  obtain ⟨f,hf,rfl⟩ := ha
  obtain ⟨a,ha,rfl⟩ := mem_intrinsicInterior.mp hx
  intro y hy
  let g : ℝ → affineSpan ℝ S := fun t =>
    ⟨AffineMap.lineMap a.val y t,AffineMap.lineMap_mem t a.property (subset_affineSpan ℝ S hy)⟩
  have hc : Continuous g := by
    apply Continuous.subtype_mk
    change Continuous (fun t : ℝ => AffineMap.lineMap a.val y t)
    simp only [AffineMap.lineMap_apply_module]
    let := ModuleTopology.continuousAdd ℝ (RealSpace N)
    fun_prop
  have h0 : g 0 = a := Subtype.ext (by simp [g])
  have hh : ∀ᶠ t in 𝓝[<] (0 : ℝ), (g t).val ∈ S :=
    (hc.continuousAt.continuousWithinAt (s := Set.Iio 0)).eventually
      (show ∀ᶠ z in 𝓝 (g 0), z.val ∈ S by rw [h0]; exact mem_interior_iff_mem_nhds.mp ha)
  obtain ⟨t,ht,ht'⟩ := (hh.and self_mem_nhdsWithin).exists
  have he : 0 ≤ f (g t).val := hf _ ht
  simp [g,AffineMap.lineMap_apply_module,show f a.val = 0 from hm.2] at he
  refine ⟨hy,le_antisymm ?_ (hf y hy)⟩
  exact le_of_not_gt fun hp => (mul_neg_of_neg_of_pos (show t < 0 from ht') hp).not_ge he

lemma centers (h : IsFan Δ) (ht : τ ∈ Δ) (hi : toReal N w ∈ relint τ)
    (hs : S ∈ Δ) : toReal N w ∈ S ↔ τ ⊆ S := by
  let := moduleTopology ℝ (RealSpace N)
  have hw := intrinsicInterior_subset (𝕜 := ℝ) hi
  exact ⟨fun hh => (relintFace hi (h.2.1.2.2.2 τ ht S hs).1 ⟨hw,hh⟩).trans
    Set.inter_subset_right,fun hh => hh hw⟩

lemma refineStep (h : IsFan Δ) (hne : toReal N w ≠ 0) :
    Subdivides (starSubdivision Δ w) Δ := by
  constructor
  · rintro C (⟨hc,_⟩|⟨F,_,_,⟨S,hs,hw,hi⟩,rfl⟩)
    · exact ⟨C,hc,Set.Subset.rfl⟩
    exact ⟨S,hs,overSub (h.2.1.2.1 S hs).1 hw hi⟩
  intro S hs x hx
  by_cases hw : toReal N w ∈ S
  · obtain ⟨F,hf,hn,hm⟩ := coverFacet h.1 (h.2.1.2.1 S hs) hw hne hx
    have hi := faceSub hf.1
    exact ⟨_,Or.inr ⟨F,h.2.1.2.2.1 S hs F hf.1,hn,⟨S,hs,hw,hi⟩,rfl⟩,
      overSub (h.2.1.2.1 S hs).1 hw hi,hm⟩
  exact ⟨S,Or.inl ⟨hs,hw⟩,Set.Subset.rfl,hx⟩

theorem single : StarStepSpec.single.{u} := by
  intro N _ Δ h τ ht w hp hi
  have ne := latticeNe h.1 hp.1
  have hn := newFan h ne
  have hd := refineStep h ne
  refine ⟨hn,hd,hd.support_eq,fun _ hs => centers h ht hi hs,fun C => ⟨?_,?_⟩⟩
  · rintro (hc|⟨A,ha,hw,⟨S,hs,hm,hsub⟩,rfl⟩)
    · exact Or.inl hc
    obtain ⟨a,ham,he⟩ := sumPoint (genPrimal (h.2.1.2.1 A ha).1)
    obtain ⟨F,hf,hmiss,t,ht',y,hy,eq⟩ :=
      coverFacet h.1 (h.2.1.2.1 S hs) hm ne (hsub ham)
    have ht0 := coeffLE h hs hm ha hw (faceSub hf.1 hy) ham (s := 0) (t := t)
      (by simpa using eq.symm)
    have hay : toReal N a ∈ F := by rw [eq,le_antisymm ht0 ht',zero_smul,zero_add]; exact hy
    have haf : A ⊆ F := by
      obtain ⟨f,hf',ef⟩ := hf.1
      rw [ef] at hay ⊢
      exact fun x hx => ⟨hsub hx,(he f (fun x hx => hf' x (hsub hx))).mp hay.2 x hx⟩
    have hf' := h.2.1.2.2.1 S hs F hf.1
    exact Or.inr ⟨S,hs,(centers h ht hi hs).mp hm,F,hf,hmiss,
      (extendFace (nested h ha hf' haf) (avoiding hf.1 hm hmiss)).1⟩
  · rintro (hc|⟨S,hs,hsub,F,hf,hw,hface⟩)
    · exact Or.inl hc
    exact hn.2.1.2.2.1 _ (Or.inr ⟨F,h.2.1.2.2.1 S hs F hf.1,hw,
      ⟨S,hs,(centers h ht hi hs).mpr hsub,faceSub hf.1⟩,rfl⟩) C hface

lemma simpleOver (ha : Simplicial A) (sep : ∃ m : RealDual N,
    m (toReal N w) = 1 ∧ ∀ x ∈ A, m x = 0) : Simplicial (coneOver w A) := by
  obtain ⟨r,v,rfl,hl⟩ := ha
  obtain ⟨m,hm,hz⟩ := sep
  refine ⟨_,_,overCons v w,?_⟩
  have he : toReal N ∘ (Fin.cons w v : Fin (r+1) → N) =
      Fin.cons (toReal N w) (toReal N ∘ v) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [he]
  apply hl.finCons
  have hk : Submodule.span ℝ (Set.range (toReal N ∘ v)) ≤ LinearMap.ker m := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hz _ (combMem (toReal N ∘ v) i)
  intro hi
  exact one_ne_zero (hm.symm.trans (LinearMap.mem_ker.mp (hk hi)))

lemma simpleFace (hs : Simplicial S) (hf : FaceOf F S) : Simplicial F := by
  classical
  obtain ⟨r,v,rfl,hl⟩ := hs
  obtain ⟨m,hm,rfl⟩ := hf
  let b := toReal N ∘ v
  let p := fun i => m (b i) = 0
  let e := (Fintype.equivFin {i // p i}).symm
  let j := fun i => (e i).val
  have inj : Function.Injective j := Subtype.val_injective.comp e.injective
  refine ⟨_,v ∘ j,Set.Subset.antisymm ?_ ?_,hl.comp j inj⟩
  · rintro x ⟨⟨a,ha,rfl⟩,he⟩
    change m (∑ i, a i • b i) = 0 at he
    rw [map_sum] at he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun i => m (a i • b i)) (fun i _ => by
        rw [map_smul,smul_eq_mul]
        exact mul_nonneg (ha i) (hm _ (combMem b i)))).mp he
    refine ⟨a ∘ j,fun i => ha _,?_⟩
    change ∑ i, a i • b i = ∑ i, a (j i) • b (j i)
    rw [← Fintype.sum_subtype_add_sum_subtype p (fun i => a i • b i)]
    have h0 : ∑ i : {i // ¬ p i}, a i.val • b i.val = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hh := hz i.val (Finset.mem_univ _)
      rw [map_smul,smul_eq_mul] at hh
      rw [(mul_eq_zero.mp hh).resolve_right i.property,zero_smul]
    rw [h0,add_zero]
    exact (e.sum_comp (fun i => a i.val • b i.val)).symm
  · apply combSubset (genPrimal (faceGen ⟨r,v,rfl⟩ ⟨m,hm,rfl⟩)).closed
    exact fun i => ⟨combMem b (j i),(e i).property⟩

lemma primitiveFactor (hl : IsLattice N) {v : N} (hv : v ≠ 0) :
    ∃ w : N, Primitive w ∧ ∃ d : ℕ, 0 < d ∧ v = d • w := by
  classical
  let := hl.2
  obtain ⟨m,hm⟩ := Module.Projective.exists_dual_ne_zero ℤ hv
  let p := fun n : ℕ => ∃ w : N, (m w).natAbs = n ∧ ∃ d : ℕ, v = d • w
  have hp : ∃ n, p n := ⟨_,v,rfl,1,by simp⟩
  obtain ⟨w,hw,d,hd⟩ := Nat.find_spec hp
  have hn : m w ≠ 0 := by
    intro he
    exact hm (by rw [hd,map_nsmul,he,smul_zero])
  have hw0 : w ≠ 0 := fun he => hn (by rw [he,map_zero])
  refine ⟨w,⟨hw0,?_⟩,d,Nat.pos_of_ne_zero fun he => hv (by rw [hd,he,zero_smul]),hd⟩
  intro k z he
  have hle := Nat.find_min' hp (m := (m z).natAbs)
    ⟨z,rfl,d*k,by rw [hd,he,mul_smul]⟩
  rw [← hw,he,map_nsmul,nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast] at hle
  have hz : m z ≠ 0 := fun hh => hn (by rw [he,map_nsmul,hh,smul_zero])
  have hk : k ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa using hle)
    (Int.natAbs_pos.mpr hz)
  exact le_antisymm hk (Nat.pos_of_ne_zero fun hh => hw0 (by rw [he,hh,zero_smul]))

lemma centerExists (hl : IsLattice N) (hs : IsCone S) (hb : ¬ Simplicial S) :
    ∃ w : N, Primitive w ∧ toReal N w ∈ relint S := by
  obtain ⟨v,hv,hz⟩ := sumPoint (genPrimal hs.1)
  have hn : v ≠ 0 := by
    intro he
    obtain ⟨m,hm,hp⟩ := positiveModLines hl hs.1
    have ha := (hz _ hm).mp (by rw [he,map_zero,map_zero])
    apply hb
    refine ⟨0,Fin.elim0,Set.Subset.antisymm ?_ ?_,linearIndependent_empty_type⟩
    · intro x hx
      exact ⟨fun _ => 0,fun _ => le_rfl,by simpa using hs.2 x hx (hp x hx (ha x hx))⟩
    rintro _ ⟨a,_,rfl⟩
    simpa using (genPrimal hs.1).closed.zero
  obtain ⟨w,hw,d,hd,rfl⟩ := primitiveFactor hl hn
  have hpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have he : toReal N (d • w) = (d : ℝ) • toReal N w := by rw [map_nsmul,Nat.cast_smul_eq_nsmul]
  rw [he] at hv hz
  have hm : toReal N w ∈ S := by
    simpa [smul_smul,hpos.ne'] using (genPrimal hs.1).closed.scale (inv_nonneg.mpr hpos.le) hv
  refine ⟨w,hw,relintOfZero hl hs.1 hm fun f hf h0 => ?_⟩
  exact (hz f hf).mp (by rw [map_smul,h0,smul_zero])

lemma strictDim (hl : IsLattice N) (hf : FaceOf A S) (hne : A ≠ S) :
    coneDim A < coneDim S := by
  obtain ⟨hfin,hfree⟩ := hl
  have : FiniteDimensional ℝ (RealSpace N) :=
    Module.Finite.of_basis ((Module.Free.chooseBasis ℤ N).baseChange ℝ)
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (Submodule.span_mono (faceSub hf)) fun hi => hne ?_
  refine Set.Subset.antisymm (faceSub hf) ?_
  obtain ⟨m,hm,rfl⟩ := hf
  have hk : Submodule.span ℝ {x ∈ S | pairing m x = 0} ≤ LinearMap.ker m :=
    Submodule.span_le.mpr fun _ hx => hx.2
  exact fun x hx => ⟨hx,hk (hi (Submodule.subset_span hx))⟩

lemma transSub {Γ Λ : Set (Set (RealSpace N))} (h : Subdivides Λ Γ)
    (g : Subdivides Γ Δ) : Subdivides Λ Δ := by
  constructor
  · intro A ha
    obtain ⟨B,hb,hi⟩ := h.1 A ha
    obtain ⟨C,hc,hj⟩ := g.1 B hb
    exact ⟨C,hc,hi.trans hj⟩
  intro C hc x hx
  obtain ⟨B,hb,hi,hy⟩ := g.2 C hc x hx
  obtain ⟨A,ha,hj,hz⟩ := h.2 B hb x hy
  exact ⟨A,ha,hj.trans hi,hz⟩

/-- Each nonsimplicial cone contains a pending center. A new join which
is nonsimplicial already has a nonsimplicial base, disjoint from the
inserted point, so the invariant survives removal of the center. -/
lemma run {Δ : Set (Set (RealSpace N))} (R : Set (Set (RealSpace N))) (h : IsFan Δ) (hr : R ⊆ Δ)
    (hb : ∀ A ∈ R, ¬ Simplicial A)
    (inv : ∀ A ∈ Δ, ¬ Simplicial A → ∃ B ∈ R, B ⊆ A) :
    ∃ Γ, StarRun R Δ Γ ∧ IsFan Γ ∧ Subdivides Γ Δ ∧
      (∀ C ∈ Γ, Simplicial C) ∧ ∀ S ∈ Δ, Simplicial S → S ∈ Γ := by
  classical
  have fin := h.2.1.1.subset hr
  rcases R.eq_empty_or_nonempty with he|hne
  · subst R
    refine ⟨Δ,.done _,h,⟨fun A ha => ⟨A,ha,Set.Subset.rfl⟩,
      fun A ha _ hx => ⟨A,ha,Set.Subset.rfl,hx⟩⟩,?_,fun _ hs _ => hs⟩
    intro C hc
    by_contra hn
    obtain ⟨B,hB,_⟩ := inv C hc hn
    exact hB
  obtain ⟨τ,ht,hmax⟩ := Finset.exists_max_image fin.toFinset coneDim
    (by simpa using hne)
  have ht' := fin.mem_toFinset.mp ht
  have largest : ∀ S ∈ R, coneDim S ≤ coneDim τ :=
    fun S hs => hmax S (fin.mem_toFinset.mpr hs)
  have hm := hr ht'
  obtain ⟨w,hp,hi⟩ := centerExists h.1 (h.2.1.2.1 τ hm) (hb τ ht')
  have hw := (centers h hm hi hm).mpr Set.Subset.rfl
  have ne := latticeNe h.1 hp.1
  have hr' : R \ {τ} ⊆ starSubdivision Δ w := by
    rintro A ⟨ha,hne'⟩
    refine Or.inl ⟨hr ha,fun hh => ?_⟩
    have hf := nested h hm (hr ha) ((centers h hm hi (hr ha)).mp hh)
    exact (strictDim h.1 hf (Ne.symm (show A ≠ τ from hne'))).not_ge (largest A ha)
  have base (A) (ha : A ∈ Δ) (hn : toReal N w ∉ A) (bad : ¬ Simplicial A) :
      ∃ B ∈ R \ {τ}, B ⊆ A := by
    obtain ⟨B,hB,hsub⟩ := inv A ha bad
    refine ⟨B,⟨hB,?_⟩,hsub⟩
    rintro (rfl : B = τ)
    exact hn (hsub hw)
  have inv' : ∀ C ∈ starSubdivision Δ w, ¬ Simplicial C → ∃ B ∈ R \ {τ}, B ⊆ C := by
    rintro C (⟨hc,hn⟩|⟨A,ha,hn,⟨S,hs,hws,hsub⟩,rfl⟩) bad
    · exact base C hc hn bad
    have sep := avoiding (nested h ha hs hsub) hws hn
    obtain ⟨B,hB,hba⟩ := base A ha hn (fun hh => bad (simpleOver hh sep))
    exact ⟨B,hB,fun x hx => ⟨0,le_rfl,x,hba hx,by simp⟩⟩
  obtain ⟨Γ,seq,hg,hd,sim,keep⟩ := run (R \ {τ}) (newFan h ne) hr'
    (fun A ha => hb A ha.1) inv'
  refine ⟨Γ,.step ht' largest hm hp hi seq,hg,transSub hd (refineStep h ne),sim,?_⟩
  intro S hs hsim
  refine keep S (Or.inl ⟨hs,fun hh => ?_⟩) hsim
  exact hb τ ht' (simpleFace hsim (nested h hm hs ((centers h hm hi hs).mp hh)))
termination_by R.ncard
decreasing_by exact Set.ncard_sdiff_singleton_lt_of_mem ht' fin

theorem simplicialize : StarStepSpec.simplicialize.{u} := by
  intro N _ Δ h
  obtain ⟨Γ,seq,hg,hd,sim,keep⟩ := run {S ∈ Δ | ¬ Simplicial S} h
    (fun _ hs => hs.1) (fun _ hs => hs.2)
    (fun A ha hn => ⟨A,⟨ha,hn⟩,Set.Subset.rfl⟩)
  exact ⟨Γ,seq,hg,hd,hd.support_eq,sim,keep⟩

end GeoVolumeTwo.StarStep
