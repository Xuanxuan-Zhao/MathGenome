import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.StarStep
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StarSupport
import Mathlib.Order.Filter.Finite

noncomputable section
namespace GeoVolumeTwo.StarSupport
open Toric ConeDual StarStep Filter
universe u
variable {N : Type u} [AddCommGroup N] {Δ Γ Λ : Set (Set (RealSpace N))}
  {A B C D S F : Set (RealSpace N)} {w : N} {x y : RealSpace N} {t : ℝ}

lemma heightLE (h : IsFan Δ) (hf : F ∈ Δ) (hn : toReal N w ∉ F)
    (ht : 0 ≤ t) (hy : y ∈ F) :
    ∀ s ∈ insert (0 : ℝ) {s : ℝ | 0 ≤ s ∧ ∃ S ∈ Δ, toReal N w ∈ S ∧
      t • toReal N w + y - s • toReal N w ∈ S}, s ≤ t := by
  rintro s (rfl|⟨_,S,hs,hw,hx⟩)
  · exact ht
  exact coeffLE h hs hw hf hn hx hy (by simp)

lemma off (h : IsFan Δ) (hs : S ∈ Δ) (hn : toReal N w ∉ S) (hx : x ∈ S) :
    starHeight Δ w x = 0 := by
  unfold starHeight
  apply IsGreatest.csSup_eq
  refine ⟨Or.inl rfl,?_⟩
  intro s hs'
  apply heightLE h hs hn (le_refl 0) hx s
  simpa using hs'

lemma along (h : IsFan Δ) (hs : S ∈ Δ) (hw : toReal N w ∈ S)
    (hf : F ∈ Δ) (hn : toReal N w ∉ F) (hi : F ⊆ S)
    (ht : 0 ≤ t) (hy : y ∈ F) : starHeight Δ w (t • toReal N w + y) = t := by
  unfold starHeight
  apply IsGreatest.csSup_eq
  exact ⟨Or.inr ⟨ht,S,hs,hw,by simpa using hi hy⟩, fun _ => heightLE h hf hn ht hy _⟩

lemma greatest (h : IsFan Δ) (hp : Primitive w) (hs : S ∈ Δ)
    (hw : toReal N w ∈ S) (hx : x ∈ S) :
    IsGreatest {s : ℝ | 0 ≤ s ∧ x - s • toReal N w ∈ S} (starHeight Δ w x) := by
  obtain ⟨F,hf,hn,t,ht,y,hy,rfl⟩ :=
    coverFacet h.1 (h.2.1.2.1 S hs) hw (latticeNe h.1 hp.1) hx
  have hm := h.2.1.2.2.1 S hs F hf.1
  rw [along h hs hw hm hn (faceSub hf.1) ht hy]
  exact ⟨⟨ht,by simpa using faceSub hf.1 hy⟩,fun s h' =>
    heightLE h hm hn ht hy s (Or.inr ⟨h'.1,S,hs,hw,h'.2⟩)⟩

theorem height : StarSupportSpec.height.{u} := by
  intro N _ Δ h w hp S hs x hx
  refine ⟨fun hn => off h hs hn hx,fun hw => ?_⟩
  have hg := greatest h hp hs hw hx
  have eq (m) (hm : m ∈ facetForms S w) :
      starHeight Δ w x = m x / m (toReal N w) ↔ x ∈ coneOver w {y ∈ S | m y = 0} := by
    rw [eq_div_iff hm.2.1.ne']
    constructor
    · intro e
      refine ⟨_,hg.1.1,_,⟨hg.1.2,?_⟩,by simp⟩
      rw [map_sub,map_smul,smul_eq_mul,e,sub_self]
    rintro ⟨t,ht,y,hy,rfl⟩
    rw [along h hs hw (h.2.1.2.2.1 S hs _ hm.2.2.1)
      (fun hh => hm.2.1.ne' hh.2) (faceSub hm.2.2.1) ht hy,
      map_add,map_smul,smul_eq_mul,hy.2,add_zero]
  refine ⟨hg,⟨?_,?_⟩,eq⟩
  · obtain ⟨F,⟨⟨m,hm,rfl⟩,hd⟩,hn,hx'⟩ :=
      coverFacet h.1 (h.2.1.2.1 S hs) hw (latticeNe h.1 hp.1) hx
    have hf : m ∈ facetForms S w :=
      ⟨hm,lt_of_le_of_ne (hm _ hw) (fun e => hn ⟨hw,e.symm⟩),⟨m,hm,rfl⟩,hd⟩
    exact ⟨m,hf,((eq m hf).mpr hx').symm⟩
  rintro _ ⟨m,hm,rfl⟩
  apply (le_div_iff₀ hm.2.1).mpr
  have he := hm.1 _ hg.1.2
  rwa [pairing,map_sub,map_smul,smul_eq_mul,sub_nonneg] at he

lemma evalScale (n : ℕ) (m : Character N) (x : RealSpace N) :
    extendCharacter N (n • m) x = (n : ℝ) * extendCharacter N m x := by
  simp [map_nsmul, nsmul_eq_mul]

lemma evalNat (m : Character N) (hw : 0 < extendCharacter N m (toReal N w)) :
    ∃ a : ℕ, 0 < a ∧ extendCharacter N m (toReal N w) = (a : ℝ) := by
  have he : extendCharacter N m (toReal N w) = (m w : ℝ) := pairing_lattice m w
  rw [he] at hw ⊢
  have hp : 0 < m w := by exact_mod_cast hw
  exact ⟨(m w).toNat,by omega,by exact_mod_cast (Int.toNat_of_nonneg hp.le).symm⟩

lemma unchanged (h : IsFan Δ) (hp : Primitive w) (hs : S ∈ Δ)
    (hc : C ∈ Δ) (hn : toReal N w ∉ C) (hi : C ⊆ S) (d : ℕ) :
    ∃ m : Character N, ∀ x ∈ S, (d : ℝ) * starHeight Δ w x ≤ extendCharacter N m x ∧
      ((d : ℝ) * starHeight Δ w x = extendCharacter N m x ↔ x ∈ C) := by
  obtain ⟨_,m,hm,hz,hpos⟩ := expose h.1 (h.2.1.2.1 S hs).1 (nested h hc hs hi)
  refine ⟨(d+1) • m,fun x hx => ?_⟩
  rw [evalScale,Nat.cast_add,Nat.cast_one]
  by_cases hh : x ∈ C
  · simp [off h hc hn hh,hz x hh,hh]
  have px := hpos x ⟨hx,hh⟩
  have le : starHeight Δ w x ≤ extendCharacter N m x := by
    by_cases hw : toReal N w ∈ S
    · obtain ⟨a,ha,he⟩ := evalNat m (hpos _ ⟨hw,hn⟩)
      have hg := greatest h hp hs hw hx
      have hy : 0 ≤ extendCharacter N m (x - starHeight Δ w x • toReal N w) := hm _ hg.1.2
      rw [map_sub,map_smul,smul_eq_mul,he,sub_nonneg] at hy
      exact (le_mul_of_one_le_right hg.1.1 (by exact_mod_cast ha : (1 : ℝ) ≤ a)).trans hy
    rw [off h hs hw hx]
    exact px.le
  have lt := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) d)
  rw [add_mul,one_mul]
  have lt' := lt.trans_lt (lt_add_of_pos_right _ px)
  exact ⟨lt'.le,iff_of_false lt'.ne hh⟩

lemma joined (h : IsFan Δ) (hp : Primitive w) (hs : S ∈ Δ)
    (hf : F ∈ Δ) (hn : toReal N w ∉ F) (hi : coneOver w F ⊆ S) :
    ∀ᶠ n : ℕ in atTop, ∃ m : Character N, ∀ x ∈ S,
      (n.factorial : ℝ) * starHeight Δ w x ≤ extendCharacter N m x ∧
      ((n.factorial : ℝ) * starHeight Δ w x = extendCharacter N m x ↔ x ∈ coneOver w F) := by
  have hi' : F ⊆ S := fun y hy => hi ⟨0,le_rfl,y,hy,by simp⟩
  have hw : toReal N w ∈ S :=
    hi ⟨1,zero_le_one,0,(genPrimal (h.2.1.2.1 F hf).1).closed.zero,by simp⟩
  obtain ⟨_,m,hm,hz,hpos⟩ := expose h.1 (h.2.1.2.1 S hs).1 (nested h hf hs hi')
  obtain ⟨a,ha,he⟩ := evalNat m (hpos _ ⟨hw,hn⟩)
  filter_upwards [eventually_ge_atTop a] with n hna
  obtain ⟨b,hb⟩ := Nat.dvd_factorial ha hna
  have pb : 0 < (b : ℝ) := by
    have hh := Nat.factorial_pos n
    rw [hb] at hh
    exact_mod_cast Nat.pos_of_ne_zero (show b ≠ 0 by intro e; simp [e] at hh)
  refine ⟨b • m,fun x hx => ?_⟩
  rw [evalScale,hb,Nat.cast_mul]
  have hg := greatest h hp hs hw hx
  have hy : 0 ≤ extendCharacter N m (x - starHeight Δ w x • toReal N w) := hm _ hg.1.2
  rw [map_sub,map_smul,smul_eq_mul,he,sub_nonneg] at hy
  rw [show (a : ℝ) * b * starHeight Δ w x = b * (starHeight Δ w x * a) by ring]
  refine ⟨mul_le_mul_of_nonneg_left hy pb.le,?_⟩
  rw [mul_right_inj' pb.ne']
  constructor
  · intro e
    refine ⟨_,hg.1.1,x - starHeight Δ w x • toReal N w,?_,by simp⟩
    by_contra hmiss
    have hh := hpos _ ⟨hg.1.2,hmiss⟩
    rw [map_sub,map_smul,smul_eq_mul,he,e,sub_self] at hh
    exact lt_irrefl _ hh
  rintro ⟨t,ht,y,hy',rfl⟩
  rw [along h hs hw hf hn hi' ht hy',map_add,map_smul,smul_eq_mul,he,hz _ hy',add_zero]

theorem integral : StarSupportSpec.integral.{u} := by
  intro N _ Δ h w hp
  have ev : ∀ᶠ n : ℕ in atTop,
      IntegralSupport Δ (starSubdivision Δ w) (fun x => (n.factorial : ℝ) * starHeight Δ w x) := by
    unfold IntegralSupport
    apply (eventually_all_finite h.2.1.1).mpr
    intro S hs
    apply (eventually_all_finite (newFan h (latticeNe h.1 hp.1)).2.1.1).mpr
    intro C hc
    by_cases hi : C ⊆ S
    · rcases hc with ⟨hc,hn⟩|⟨F,hf,hn,_,rfl⟩
      · exact Eventually.of_forall fun n _ => unchanged h hp hs hc hn hi n.factorial
      exact (joined h hp hs hf hn hi).mono fun _ he _ => he
    exact Eventually.of_forall fun _ ha => (hi ha).elim
  obtain ⟨n,hn⟩ := ev.exists
  exact ⟨_,Nat.factorial_pos n,hn⟩

/-- Test strictness away from C on finitely many generators. -/
lemma testGenerators (hd : RationalPolyhedral D) (hc : RationalPolyhedral C)
    (L : ℕ → RealDual N)
    (test : ∀ x ∈ D, ∀ᶠ n in atTop, 0 ≤ L n x ∧ (L n x = 0 → x ∈ C)) :
    ∀ᶠ n in atTop, ∀ x ∈ D, 0 ≤ L n x ∧ (L n x = 0 → x ∈ C) := by
  obtain ⟨r,v,rfl⟩ := hd
  let u := toReal N ∘ v
  have ev : ∀ᶠ n in atTop, ∀ i, 0 ≤ L n (u i) ∧ (L n (u i) = 0 → u i ∈ C) :=
    eventually_all.mpr fun i => test _ (combMem u i)
  have cl := (genPrimal hc).closed
  filter_upwards [ev] with n hn x hx
  refine combInd (v := u) (p := fun z => 0 ≤ L n z ∧ (L n z = 0 → z ∈ C))
    ⟨by simp,fun _ => cl.zero⟩ ?_ ?_ hn hx
  · intro a b ha hb
    rw [map_add]
    exact ⟨add_nonneg ha.1 hb.1,fun he =>
      cl.add (ha.2 (by linarith [ha.1,hb.1])) (hb.2 (by linarith [ha.1,hb.1]))⟩
  intro a b ha hb
  rw [map_smul,smul_eq_mul]
  refine ⟨mul_nonneg ha hb.1,fun he => ?_⟩
  rcases mul_eq_zero.mp he with rfl|hz
  · simpa using cl.zero
  exact cl.scale ha (hb.2 hz)

lemma dominates {a b : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * a + b := by
  obtain ⟨k,hk⟩ := exists_nat_gt (-b / a)
  filter_upwards [eventually_ge_atTop k] with n hn
  have h := (div_lt_iff₀ ha).mp (hk.trans_le (Nat.cast_le.mpr hn))
  linarith

lemma localLinear {f : RealSpace N → ℝ} (hf : IntegralSupport Δ Γ f)
    (hs : Subdivides Γ Δ) (hc : C ∈ Γ) :
    ∃ m : RealDual N, ∀ x ∈ C, f x = m x := by
  obtain ⟨S,hS,hi⟩ := hs.1 C hc
  obtain ⟨m,hm⟩ := hf S hS C hc hi
  exact ⟨_,fun x hx => (hm x (hi hx)).2.mpr hx⟩

lemma supportOn (hl : IsFan Λ) (hs : Subdivides Γ Δ) (ht : Subdivides Λ Γ)
    {f g : RealSpace N → ℝ} (hf : IntegralSupport Δ Γ f) (hg : IntegralSupport Γ Λ g)
    (hc : C ∈ Λ) (hi : C ⊆ B) (hd : D ∈ Λ) (hj : D ⊆ S)
    (m p : RealDual N)
    (hm : ∀ x ∈ S, f x ≤ m x ∧ (f x = m x ↔ x ∈ B))
    (hp : ∀ x ∈ B, g x ≤ p x ∧ (g x = p x ↔ x ∈ C)) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ D,
      (n : ℝ) * f x + g x ≤ n * m x + p x ∧
      ((n : ℝ) * f x + g x = n * m x + p x ↔ x ∈ C) := by
  obtain ⟨A,ha,hda⟩ := ht.1 D hd
  obtain ⟨a,ea⟩ := localLinear hf hs ha
  obtain ⟨b,eb⟩ := localLinear hg ht hd
  let L : ℕ → RealDual N := fun n => (n : ℝ) • (m - a) + (p - b)
  have eq (n : ℕ) (x) (hx : x ∈ D) :
      L n x = n * (m x - f x) + (p x - g x) := by
    simp [L,ea x (hda hx),eb x hx]
  have ev : ∀ᶠ n in atTop, ∀ x ∈ D, 0 ≤ L n x ∧ (L n x = 0 → x ∈ C) := by
    apply testGenerators (hl.2.1.2.1 D hd).1 (hl.2.1.2.1 C hc).1
    intro x hx
    obtain ⟨hle,he⟩ := hm x (hj hx)
    by_cases h : x ∈ B
    · obtain ⟨hle',he'⟩ := hp x h
      apply Eventually.of_forall
      intro n
      rw [eq n x hx,he.mpr h,sub_self,mul_zero,zero_add]
      exact ⟨sub_nonneg.mpr hle',fun e => he'.mp (sub_eq_zero.mp e).symm⟩
    have lt := lt_of_le_of_ne hle (fun e => h (he.mp e))
    filter_upwards [dominates (b := p x - g x) (sub_pos.mpr lt)] with n hn
    rw [eq n x hx]
    exact ⟨hn.le,fun e => (hn.ne' e).elim⟩
  filter_upwards [ev] with n hn x hx
  have hh := hn x hx
  rw [eq n x hx] at hh
  refine ⟨by linarith [hh.1],fun e => hh.2 (by linarith),fun h => ?_⟩
  rw [(hm x (hj hx)).2.mpr (hi h),(hp x (hi h)).2.mpr h]

lemma intermediate (h : IsFan Δ) (k : IsFan Γ) (hs : Subdivides Γ Δ)
    (ht : Subdivides Λ Γ) (hS : S ∈ Δ) (hc : C ∈ Λ) (hi : C ⊆ S) :
    ∃ B ∈ Γ, C ⊆ B ∧ B ⊆ S := by
  obtain ⟨A,ha,hca⟩ := ht.1 C hc
  obtain ⟨D,hd,had⟩ := hs.1 A ha
  obtain ⟨m,hm,he⟩ := (h.2.1.2.2.2 D hd S hS).1
  refine ⟨A ∩ S,k.2.1.2.2.1 A ha _ ?_,Set.subset_inter hca hi,Set.inter_subset_right⟩
  refine ⟨m,fun x hx => hm x (had hx),?_⟩
  ext x
  constructor
  · intro hx
    have hh : x ∈ D ∩ S := ⟨had hx.1,hx.2⟩
    rw [he] at hh
    exact ⟨hx.1,hh.2⟩
  intro hx
  have hh : x ∈ D ∩ S := by rw [he]; exact ⟨had hx.1,hx.2⟩
  exact ⟨hx.1,hh.2⟩

theorem combine : StarSupportSpec.combine.{u} := by
  intro N _ Δ Γ Λ h k l hs ht f g hf hg
  apply eventually_atTop.mp
  unfold IntegralSupport
  apply (eventually_all_finite h.2.1.1).mpr
  intro S hS
  apply (eventually_all_finite l.2.1.1).mpr
  intro C hc
  by_cases hi : C ⊆ S
  · obtain ⟨B,hb,hcb,hbs⟩ := intermediate h k hs ht hS hc hi
    obtain ⟨m,hm⟩ := hf S hS B hb hbs
    obtain ⟨p,hp⟩ := hg B hb C hc hcb
    have ev : ∀ᶠ n : ℕ in atTop, ∀ D ∈ Λ, D ⊆ S → ∀ x ∈ D,
        (n : ℝ) * f x + g x ≤ n * extendCharacter N m x + extendCharacter N p x ∧
        ((n : ℝ) * f x + g x = n * extendCharacter N m x + extendCharacter N p x ↔ x ∈ C) := by
      apply (eventually_all_finite l.2.1.1).mpr
      intro D hd
      by_cases hj : D ⊆ S
      · exact (supportOn l hs ht hf hg hc hcb hd hj _ _ hm hp).mono fun _ he _ => he
      exact Eventually.of_forall fun _ ha => (hj ha).elim
    filter_upwards [ev] with n hn _
    refine ⟨n • m + p,fun x hx => ?_⟩
    obtain ⟨D,hd,hj,hx'⟩ := (transSub ht hs).2 S hS x hx
    rw [map_add,LinearMap.add_apply,evalScale]
    exact hn D hd hj x hx'
  exact Eventually.of_forall fun _ ha => (hi ha).elim

lemma identitySupport (h : IsFan Δ) : IntegralSupport Δ Δ (fun _ => 0) := by
  intro S hs C hc hi
  obtain ⟨_,m,hm,hz,hp⟩ := expose h.1 (h.2.1.2.1 S hs).1 (nested h hc hs hi)
  refine ⟨m,fun x hx => ⟨hm x hx,fun he => ?_,fun hh => (hz x hh).symm⟩⟩
  by_contra hn
  exact (hp x ⟨hx,hn⟩).ne he

theorem sequence : StarSupportSpec.sequence.{u} := by
  intro N _ Δ Γ h seq
  induction seq with
  | refl =>
    exact ⟨h,⟨fun S hs => ⟨S,hs,Set.Subset.rfl⟩,
      fun S hs _ hx => ⟨S,hs,Set.Subset.rfl,hx⟩⟩,_,identitySupport h⟩
  | @next Γ τ w _ present prim inside ih =>
    obtain ⟨k,hs,f,hf⟩ := ih
    obtain ⟨l,ht,_⟩ := single k present prim inside
    obtain ⟨d,_,hg⟩ := integral k prim
    obtain ⟨n,hn⟩ := combine h k l hs ht hf hg
    exact ⟨l,transSub ht hs,_,hn n le_rfl⟩

end GeoVolumeTwo.StarSupport
