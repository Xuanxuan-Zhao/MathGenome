import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.NilAffine
import Mathlib.Tactic.Ring

open AlgebraicGeometry CategoryTheory
universe u
namespace GeoVolumeTwo.NilAffine
set_option backward.isDefEq.respectTransparency false

-- Clear denominators even when the multiplier differs from the denominator
-- by a nilpotent. The numerator can be chosen divisible by the denominator.
private lemma clearNil {A C : Type u} [CommRing A] [CommRing C] (p : A →+* C)
    (a : A) (loc : ∀ z : C, ∃ n : ℕ, ∃ x, z * p a ^ n = p x)
    (c : C) (hn : IsNilpotent (c - p a)) :
    ∃ n : ℕ, ∃ x, c ^ n = p (a * x) := by
  obtain ⟨k,hk⟩ := hn
  suffices ∀ z : C, (c - p a) ^ k * z = 0 →
      ∃ n : ℕ, ∀ l : ℕ, ∃ x, c ^ (n+l) * z = p (a * x) by
    obtain ⟨n,h⟩ := this 1 (by simp [hk])
    exact ⟨n, by simpa using h 0⟩
  clear hk
  induction k with
  | zero =>
    intro z hz
    simp at hz
    exact ⟨0, fun l => ⟨0, by simp [hz]⟩⟩
  | succ k ih =>
    intro z hz
    obtain ⟨n,h⟩ := ih ((c - p a) * z) (by rwa [← mul_assoc, ← pow_succ])
    obtain ⟨m,y,hy⟩ := loc (c ^ n * z)
    have step (l : ℕ) : ∃ x, c ^ (n+l) * z = c ^ n * z * p a ^ l + p (a * x) := by
      induction l with
      | zero => exact ⟨0, by simp⟩
      | succ l ih =>
        obtain ⟨x,hx⟩ := ih
        obtain ⟨w,hw⟩ := h l
        refine ⟨a*x+w, ?_⟩
        rw [← Nat.add_assoc, pow_succ, pow_succ]
        simp only [map_mul, map_add] at hx hw ⊢
        linear_combination p a * hx + hw
    refine ⟨n + (m+1), fun l => ?_⟩
    obtain ⟨x,hx⟩ := step (m+1+l)
    refine ⟨y * a ^ l + x, ?_⟩
    rw [Nat.add_assoc n, hx, pow_add, pow_succ, ← mul_assoc, ← mul_assoc, hy]
    simp only [map_mul, map_add, map_pow]
    ring

variable {X Y : Scheme.{u}}

private lemma glue {U V W : Y.Opens} (h : W = U ⊔ V)
    (a : Γ(Y,U)) (b : Γ(Y,V))
    (hab : Y.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a =
      Y.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b) :
    ∃ s : Γ(Y,W), Y.presheaf.map (homOfLE (show U ≤ W by rw [h]; exact le_sup_left)).op s = a ∧
      Y.presheaf.map (homOfLE (show V ≤ W by rw [h]; exact le_sup_right)).op s = b := by
  subst W
  let F : Bool → Y.Opens := fun i => cond i V U
  let t : ∀ i, Γ(Y,F i) := fun i => match i with | false => a | true => b
  have j : ∀ i, F i ⟶ U ⊔ V := fun i => homOfLE (by cases i; exact le_sup_left; exact le_sup_right)
  obtain ⟨s,hs,_⟩ := Y.sheaf.existsUnique_gluing' F _ j
    (sup_le (le_iSup F false) (le_iSup F true)) t (by
      intro i k
      cases i <;> cases k
      · rfl
      · exact hab
      · change Y.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op b =
          Y.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op a
        have aux (T : Y.Opens) (e : T = U ⊓ V) (l : T ≤ V) (r : T ≤ U) :
            Y.presheaf.map (homOfLE l).op b = Y.presheaf.map (homOfLE r).op a := by
          subst T
          exact hab.symm
        exact aux _ (inf_comm _ _) _ _
      · rfl)
  exact ⟨s, hs false, hs true⟩

private lemma nilApp (i : X ⟶ Y) [IsClosedImmersion i] (hn : IsNilpotent i.ker)
    {U : Y.Opens} (hU : IsAffineOpen U) (z : Γ(Y,U)) (hz : i.app U z = 0) :
    IsNilpotent z := by
  obtain ⟨n,hn⟩ := hn
  have hz' : z ∈ i.ker.ideal ⟨U,hU⟩ := by rw [i.ker_apply]; exact hz
  have h : z ^ n ∈ (i.ker ^ n).ideal ⟨U,hU⟩ := Ideal.pow_mem_pow hz' n
  rw [hn, show (0 : Y.IdealSheafData) = ⊥ from rfl, Scheme.IdealSheafData.ideal_bot] at h
  exact ⟨n,h⟩

private lemma surj (i : X ⟶ Y) [IsClosedImmersion i] (hn : IsNilpotent i.ker) :
    Function.Surjective i := by
  obtain ⟨n,h⟩ := hn
  have e : (i.ker ^ (n+1)).support = ⊤ := by
    rw [pow_succ,h,zero_mul]; rfl
  rw [Scheme.IdealSheafData.support_pow_succ] at e
  have r := i.support_ker
  rw [e, i.isClosedEmbedding.isClosed_range.closure_eq] at r
  exact Set.range_eq_univ.mp r.symm

private lemma affinePair {U V W : Y.Opens} (h : W = U ⊔ V)
    (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (a : Γ(Y,U)) (b : Γ(Y,V))
    (ha : Y.basicOpen a = U ⊓ V) (hb : Y.basicOpen b = U ⊓ V)
    (hn : IsNilpotent (1 - Y.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a -
      Y.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b)) : IsAffineOpen W := by
  let p := (Y.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom
  let q := (Y.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom
  let := q.toAlgebra
  have : IsLocalization.Away b Γ(Y,U ⊓ V) :=
    hv.isLocalization_of_eq_basicOpen b (homOfLE inf_le_right) hb.symm
  obtain ⟨n,x,hx⟩ := clearNil q b (IsLocalization.Away.surj b) (1 - p a) hn
  obtain ⟨s,hs,ht⟩ := glue h ((1-a)^n) (b*x) (by
    change p _ = q _
    rw [map_pow,map_sub,map_one,hx])
  have l : U ≤ W := by rw [h]; exact le_sup_left
  have r : V ≤ W := by rw [h]; exact le_sup_right
  have hsU : Y.basicOpen s ≤ U := by
    have e : V ⊓ Y.basicOpen s ≤ U := by
      rw [← Y.basicOpen_res s (homOfLE r).op, ht, Y.basicOpen_mul, hb]
      exact inf_le_left.trans inf_le_left
    exact fun y hy => (show y ∈ U ⊔ V from h ▸ Y.basicOpen_le s hy).elim id
      (fun hyV => e ⟨hyV,hy⟩)
  have htV : Y.basicOpen (1-s) ≤ V := by
    have e : U ⊓ Y.basicOpen (1-s) ≤ V := by
      obtain ⟨z,hz⟩ := sub_dvd_pow_sub_pow (1 : Γ(Y,U)) (1-a) n
      rw [one_pow,sub_sub_cancel] at hz
      rw [← Y.basicOpen_res (1-s) (homOfLE l).op, map_sub, map_one,hs,hz,Y.basicOpen_mul,ha]
      exact inf_le_left.trans inf_le_right
    exact fun y hy => (show y ∈ U ⊔ V from h ▸ Y.basicOpen_le (1-s) hy).elim
      (fun hyU => e ⟨hyU,hy⟩) id
  apply isAffineOpen_of_isAffineOpen_basicOpen W {s,1-s}
  · apply (Ideal.eq_top_iff_one _).mpr
    simpa using Ideal.add_mem (Ideal.span ({s,1-s} : Set Γ(Y,W)))
      (Ideal.subset_span (show s ∈ ({s,1-s} : Set Γ(Y,W)) by simp))
      (Ideal.subset_span (show 1-s ∈ ({s,1-s} : Set Γ(Y,W)) by simp))
  · rintro t (he|ht')
    · subst t
      simpa only [Scheme.basicOpen_res,inf_eq_right.mpr hsU] using
        hu.basicOpen (Y.presheaf.map (homOfLE l).op s)
    · rw [Set.mem_singleton_iff.mp ht']
      simpa only [Scheme.basicOpen_res,inf_eq_right.mpr htV] using
        hv.basicOpen (Y.presheaf.map (homOfLE r).op (1-s))

private abbrev res {Z : Scheme.{u}} {U V : Z.Opens} (h : V ≤ U) :=
  (Z.presheaf.map (homOfLE h).op).hom

private lemma res_res {Z : Scheme.{u}} {U V W : Z.Opens} (h : V ≤ U) (k : W ≤ V)
    (s : Γ(Z,U)) : res k (res h s) = res (k.trans h) s := by
  change Z.presheaf.map _ (Z.presheaf.map _ s) = Z.presheaf.map _ s
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private lemma app_res (i : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) (s : Γ(Y,U)) :
    i.app V (res h s) = res (i.preimage_mono h) (i.app U s) := by
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (i.naturality (homOfLE h).op)) s

private lemma reflectLe (i : X ⟶ Y) (hi : Function.Surjective i) {U V : Y.Opens}
    (h : i ⁻¹ᵁ U ≤ i ⁻¹ᵁ V) : U ≤ V := by
  intro y hy
  obtain ⟨x,rfl⟩ := hi y
  exact h (show x ∈ i ⁻¹ᵁ U from hy)

private lemma reflectEq (i : X ⟶ Y) (hi : Function.Surjective i) {U V : Y.Opens}
    (h : i ⁻¹ᵁ U = i ⁻¹ᵁ V) : U = V :=
  le_antisymm (reflectLe i hi h.le) (reflectLe i hi h.ge)

private lemma combine (i : X ⟶ Y) [IsClosedImmersion i] (hn : IsNilpotent i.ker)
    {U V W : Y.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (f g : Γ(X,i ⁻¹ᵁ W)) (hfg : f + g = 1)
    (hf : i ⁻¹ᵁ U = X.basicOpen f) (hg : i ⁻¹ᵁ V = X.basicOpen g) :
    IsAffineOpen W := by
  have hi := surj i hn
  have l : U ≤ W := reflectLe i hi (hf.trans_le (X.basicOpen_le _))
  have r : V ≤ W := reflectLe i hi (hg.trans_le (X.basicOpen_le _))
  have h : W = U ⊔ V := by
    refine le_antisymm (reflectLe i hi ?_) (sup_le l r)
    rw [i.preimage_sup,hf,hg]
    simpa only [hfg, Scheme.basicOpen_one] using X.basicOpen_add_le f g
  obtain ⟨a,ea⟩ := i.app_surjective U hu (res (i.preimage_mono l) g)
  obtain ⟨b,eb⟩ := i.app_surjective V hv (res (i.preimage_mono r) f)
  have ha : Y.basicOpen a = U ⊓ V := by
    apply reflectEq i hi
    rw [Scheme.preimage_basicOpen, ea, i.preimage_inf]
    exact (X.basicOpen_res g _).trans (by rw [hg])
  have hb : Y.basicOpen b = U ⊓ V := by
    apply reflectEq i hi
    rw [Scheme.preimage_basicOpen, eb, i.preimage_inf]
    exact (X.basicOpen_res f _).trans (by rw [hf, inf_comm])
  apply affinePair h hu hv a b ha hb
  apply nilApp i hn (ha ▸ hu.basicOpen a)
  change i.app (U ⊓ V) (1 - res inf_le_left a - res inf_le_right b) = 0
  rw [map_sub,map_sub,map_one,app_res,app_res,ea,eb,res_res,res_res]
  rw [sub_eq_zero,sub_eq_iff_eq_add,← map_add,hfg,map_one]

private def good (i : X ⟶ Y) (f : Γ(X,⊤)) : Prop :=
  ∃ U : Y.Opens, IsAffineOpen U ∧ i ⁻¹ᵁ U = X.basicOpen f

private lemma shrink (i : X ⟶ Y) [IsClosedImmersion i] {U : Y.Opens}
    (hu : IsAffineOpen U) (s : Γ(X,⊤)) :
    ∃ V : Y.Opens, IsAffineOpen V ∧ i ⁻¹ᵁ V = (i ⁻¹ᵁ U) ⊓ X.basicOpen s := by
  obtain ⟨a,ha⟩ := i.app_surjective U hu
    (res (show i ⁻¹ᵁ U ≤ ⊤ from le_top) s)
  refine ⟨_,hu.basicOpen a,?_⟩
  rw [Scheme.preimage_basicOpen,ha]
  exact X.basicOpen_res s _

private lemma unitRes {U : X.Opens} (s : Γ(X,⊤)) (h : U = X.basicOpen s) :
    IsUnit (res (show U ≤ ⊤ from le_top) s) := by
  subst U
  exact X.toRingedSpace.isUnit_res_basicOpen s

private lemma goodAdd (i : X ⟶ Y) [IsClosedImmersion i] (hn : IsNilpotent i.ker)
    (f g : Γ(X,⊤)) (hf : good i f) (hg : good i g) : good i (f+g) := by
  obtain ⟨U,hu,eu⟩ := hf
  obtain ⟨V,hv,ev⟩ := hg
  obtain ⟨w,hw,ew⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp (X.basicOpen (f+g)).isOpen
  let W : Y.Opens := ⟨w,hw⟩
  have e : i ⁻¹ᵁ W = X.basicOpen (f+g) := SetLike.coe_injective ew
  obtain ⟨A,ha,ea⟩ := shrink i hu (f+g)
  obtain ⟨B,hb,eb⟩ := shrink i hv (f+g)
  let p := res (show i ⁻¹ᵁ W ≤ ⊤ from le_top)
  obtain ⟨u,he⟩ := unitRes (f+g) e
  change ↑u = p (f+g) at he
  refine ⟨W, combine i hn ha hb (↑u⁻¹ * p f) (↑u⁻¹ * p g) ?_ ?_ ?_, e⟩
  · rw [← mul_add, ← map_add, ← he, Units.inv_mul]
  · rw [ea,eu,Scheme.basicOpen_mul,X.basicOpen_of_isUnit u⁻¹.isUnit]
    change _ = _ ⊓ X.basicOpen (X.presheaf.map (homOfLE le_top).op f)
    rw [Scheme.basicOpen_res,e,← inf_assoc,inf_idem,inf_comm]
  · rw [eb,ev,Scheme.basicOpen_mul,X.basicOpen_of_isUnit u⁻¹.isUnit]
    change _ = _ ⊓ X.basicOpen (X.presheaf.map (homOfLE le_top).op g)
    rw [Scheme.basicOpen_res,e,← inf_assoc,inf_idem,inf_comm]

-- The functions on X whose principal opens have affine thickenings form
-- an ideal. Affine neighborhoods in Y show this ideal has empty zero locus.
private lemma goodOne (i : X ⟶ Y) [IsClosedImmersion i] (hn : IsNilpotent i.ker)
    [IsAffine X] : good i 1 := by
  let S : Set Γ(X,⊤) := {f | good i f}
  have span : Ideal.span S = ⊤ := by
    rw [← (isAffineOpen_top X).self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨U,hu,hxU,_⟩ := exists_isAffineOpen_mem_and_subset
      (show i x ∈ (⊤ : Y.Opens) from trivial)
    obtain ⟨f,hf,hxf⟩ := (isAffineOpen_top X).exists_basicOpen_le
      (V := i ⁻¹ᵁ U) ⟨x,hxU⟩ hx
    obtain ⟨V,hv,ev⟩ := shrink i hu f
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨f, V,hv,ev.trans (inf_eq_right.mpr hf)⟩, hxf⟩
  have h1 := (Ideal.eq_top_iff_one _).mp span
  refine Submodule.span_induction (R := Γ(X,⊤)) (s := S) (p := fun f _ => good i f)
    (fun _ h => h) ?_ (fun f g _ _ => goodAdd i hn f g) ?_ h1
  · exact ⟨⊥, isAffineOpen_bot Y, by simp⟩
  · intro a f _ hf
    obtain ⟨U,hu,eu⟩ := hf
    obtain ⟨V,hv,ev⟩ := shrink i hu a
    exact ⟨V,hv,by rw [smul_eq_mul, Scheme.basicOpen_mul, ev, eu, inf_comm]⟩

theorem affine_iff : Specs.GeoVolumeTwo.NilAffine.affine_iff.{u} := by
  intro X Y i hi hn
  constructor
  · intro hX
    obtain ⟨U,hU,e⟩ := goodOne i hn
    have he : U = ⊤ := reflectEq i (surj i hn) (by rw [e, Scheme.basicOpen_one, i.preimage_top])
    subst U
    exact (IsAffine.iff_of_isIso Y.topIso.hom).mp hU
  · intro hY
    exact (IsClosedImmersion.isAffine_surjective_of_isAffine i).1

end GeoVolumeTwo.NilAffine
