import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Topology.UrysohnsLemma
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesPositive
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Telescope
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Connectivity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesCellDisks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesCellDegree
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.JamesCellExact

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs
namespace IndexGeometry.TOP05.JamesPositive
open TriangleSpec TelescopeSpec JamesSplittingSpec
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable [a : Preadditive CatSp] {p : ℕ} {S : Spc} {F : J.{0} ⥤ CatSp}
  {c : Cocone F}

omit [Preadditive CatSp] in
lemma sphereCompact (j : ℤ) : CompactSpec.Compact (Connectivity.D.{0} j) :=
  Compactness.sphereCompact ⟨Connectivity.S,j,rfl,⟨Iso.refl _⟩⟩
open Connectivity (D)
/-- A telescope which absorbs every denominator arbitrarily far out is local. -/
lemma localTel (hc : Tel F c)
    (div : ∀ n : ℕ, ¬ p ∣ n → ∀ i : J.{0},
      ∃ k, i ≤ k ∧ ∃ f : F.obj k ⟶ F.obj (next k), F.map (step k) = n • f) :
    Local p c.pt := by
  intro n hn
  apply Connectivity.detect
  intro j
  obtain ⟨lift,kill⟩ := Telescope.compactMaps F c hc _ (sphereCompact j)
  have ann (x : D j ⟶ c.pt) (hx : n • x = 0) : x = 0 := by
    obtain ⟨i,y,rfl⟩ := lift x
    rw [← Preadditive.nsmul_comp] at hx
    obtain ⟨l,hil,hl⟩ := kill i (n • y) hx
    obtain ⟨k,hlk,f,hf⟩ := div n hn l
    rw [← c.w (homOfLE hil),← c.w (homOfLE hlk),← c.w (step k),hf,
      ← Category.assoc,← Category.assoc,← Category.assoc,
      Preadditive.comp_nsmul,← Preadditive.nsmul_comp,← Preadditive.nsmul_comp,
      ← Preadditive.nsmul_comp,hl,zero_comp,zero_comp,zero_comp]
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    apply ann
    change x ≫ (n • 𝟙 c.pt) = y ≫ (n • 𝟙 c.pt) at hxy
    simpa only [Preadditive.comp_nsmul,Category.comp_id,smul_sub,sub_eq_zero] using hxy
  · intro x
    obtain ⟨i,y,rfl⟩ := lift x
    obtain ⟨k,hik,f,hf⟩ := div n hn i
    refine ⟨y ≫ F.map (homOfLE hik) ≫ f ≫ c.ι.app (next k),?_⟩
    dsimp only
    rw [Preadditive.comp_nsmul,Category.comp_id,← c.w (homOfLE hik),← c.w (step k),hf,
      Preadditive.nsmul_comp,Preadditive.comp_nsmul,Preadditive.comp_nsmul]

def denom (p i : ℕ) := if p ∣ i+1 then 1 else i+1

omit a in
lemma denom_unit (hp : p.Prime) (i : ℕ) : ¬ p ∣ denom p i := by
  unfold denom
  split
  · exact hp.not_dvd_one
  · assumption

omit a in
lemma denom_multiple (hp : p.Prime) (n : ℕ) (hn : ¬ p ∣ n) (i : ℕ) :
    ∃ k ≥ i, n ∣ denom p k := by
  have hnpos : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; exact hn (dvd_zero _))
  have hli := Nat.mul_le_mul_right i hp.one_lt.le
  have hl := Nat.mul_le_mul_right (p*i+1) hnpos
  refine ⟨n*(p*i+1)-1,by omega,?_⟩
  have h : ¬ p ∣ n*(p*i+1) := by
    intro hd
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p i)).mp
      ((hp.dvd_mul.mp hd).resolve_left hn))
  unfold denom
  rw [Nat.sub_add_cancel (by omega), ite_eq_right h]
  exact dvd_mul_right _ _


/-- Test maps into a local spectrum against a degree prime to p. -/
lemma divide {Z : CatSp} (hz : Local p Z) (X : CatSp) {n : ℕ} (hn : ¬ p ∣ n) :
    Function.Bijective (fun f : X ⟶ Z => (n • 𝟙 X) ≫ f) := by
  have := hz n hn
  have eq : (fun f : X ⟶ Z => (n • 𝟙 X) ≫ f) = (fun f => f ≫ (n • 𝟙 Z)) := by
    funext f
    rw [Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Category.comp_id]
  rw [eq]
  exact ⟨fun _ _ h => (cancel_mono _).mp h,
    fun f => ⟨f ≫ inv (n • 𝟙 Z), by dsimp only; rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]⟩⟩

abbrev down : J.{0} ⥤ ℕ :=
  (show Monotone (ULift.down : J.{0} → ℕ) from fun _ _ h => h).functor

def fractions (p : ℕ) (X : CatSp) : J.{0} ⥤ CatSp :=
  down ⋙ Functor.ofSequence (X := fun _ => X) (fun n => denom p n • 𝟙 X)

lemma fractions_step (X : CatSp) (i : J.{0}) :
    (fractions p X).map (step i) = denom p i.down • 𝟙 X :=
  Functor.ofSequence_map_homOfLE_succ (X := fun _ => X)
    (fun n => denom p n • 𝟙 X) i.down

lemma local_inverse {Z : CatSp} (hz : Local p Z) (T : CatSp ≌ CatSp) :
    Local p (T.inverse.obj Z) := by
  intro n hn
  have := Telescope.additiveEquiv T.symm
  have := hz n hn
  have he : T.symm.functor.map (n • 𝟙 Z) = n • 𝟙 (T.inverse.obj Z) := by
    rw [Functor.map_nsmul,T.symm.functor.map_id]; rfl
  rw [← he]
  infer_instance

/-- Surjectivity on desuspended coefficients rules out phantom maps into
the local target. -/
lemma restrict_injective {Z : CatSp} (hc : Tel F c)
    (h : ∀ Y : CatSp, Local p Y → ∀ i : J.{0},
      Function.Surjective (fun x : F.obj (next i) ⟶ Y => F.map (step i) ≫ x))
    (hz : Local p Z) {f g : c.pt ⟶ Z} (he : ∀ i, c.ι.app i ≫ f = c.ι.app i ≫ g) :
    f = g := by
  obtain ⟨T,ht,_⟩ := Triangles.suspensionEquivalence.{0}
  let E := T.inverse.obj Z
  let v := (T.counitIso.app Z).inv
  obtain ⟨l,_,ex,_,sur⟩ := Telescope.milnor T ht F c hc E
  have sd := sur (h E (local_inverse hz T))
  have inj : Function.Injective (TelescopeSpec.restrict F c (T.functor.obj E)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨z,rfl⟩ := (ex y).mp hy
    obtain ⟨w,rfl⟩ := QuotientAddGroup.mk_surjective z
    have hw : (QuotientAddGroup.mk w : _ ⧸ (delta F E).range) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (sd w)
    rw [hw,map_zero]
  apply (cancel_mono v).mp
  apply inj
  apply Subtype.ext
  funext i
  change c.ι.app i ≫ f ≫ v = c.ι.app i ≫ g ≫ v
  rw [← Category.assoc,← Category.assoc,he]

lemma fractions_localization (hp : p.Prime) (X : CatSp) {t : Cocone (fractions p X)}
    (ht : Tel (fractions p X) t) : LocalizationAt p X t.pt := by
  have bij (Y : CatSp) (hy : Local p Y) (i : J.{0}) :
      Function.Bijective (fun x : (fractions p X).obj (next i) ⟶ Y =>
        (fractions p X).map (step i) ≫ x) := by
    rw [fractions_step]
    exact divide hy X (denom_unit hp _)
  refine ⟨localTel ht ?_,t.ι.app ⟨0⟩,fun Z hz => ⟨?_,?_⟩⟩
  · intro n hn i
    obtain ⟨k,hk,m,hm⟩ := denom_multiple hp n hn i.down
    refine ⟨⟨k⟩,hk,m • 𝟙 X,?_⟩
    rw [fractions_step,← mul_smul,← hm]
  · intro f g hfg
    apply restrict_injective ht (fun Y h i => (bij Y h i).2) hz
    rintro ⟨i⟩
    induction i with
    | zero => exact hfg
    | succ i ih =>
      apply (bij Z hz ⟨i⟩).1
      exact (t.w_assoc (step ⟨i⟩) f).trans (ih.trans (t.w_assoc (step ⟨i⟩) g).symm)
  · intro f
    let b (i : J.{0}) := Equiv.ofBijective _ (bij Z hz i)
    let r : ℕ → (X ⟶ Z) := Nat.rec f (fun n x => (b ⟨n⟩).symm x)
    obtain ⟨g,hg⟩ := Telescope.factor ht (fun i => r i.down)
      (fun i => ((b i).apply_symm_apply (r i.down)).symm)
    exact ⟨g,hg ⟨0⟩⟩

lemma local_iso {X Y : CatSp} (e : X ≅ Y) (h : Local p Y) : Local p X := by
  intro n hn
  have := h n hn
  have eq : n • 𝟙 X = e.hom ≫ (n • 𝟙 Y) ≫ e.inv := by
    rw [Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Iso.hom_inv_id]
  rw [eq]
  infer_instance

lemma localization_iso {X Y X' Y' : CatSp} (s : X' ≅ X) (t : Y' ≅ Y)
    (h : LocalizationAt p X Y) : LocalizationAt p X' Y' := by
  obtain ⟨hl,f,hf⟩ := h
  refine ⟨local_iso t hl,s.hom ≫ f ≫ t.inv,fun Z hz => ?_⟩
  constructor
  · intro g k e
    simp only [Category.assoc] at e
    exact (cancel_epi t.inv).mp ((hf Z hz).1 ((cancel_epi s.hom).mp e))
  · intro g
    obtain ⟨k,hk⟩ := (hf Z hz).2 (s.inv ≫ g)
    change f ≫ k = _ at hk
    exact ⟨t.hom ≫ k,by simp only [Category.assoc,Iso.inv_hom_id_assoc,hk,Iso.hom_inv_id_assoc]⟩

lemma localization_equivalence {X Y : CatSp} (T : CatSp ≌ CatSp)
    (h : LocalizationAt p X Y) :
    LocalizationAt p (T.functor.obj X) (T.functor.obj Y) := by
  obtain ⟨hl,f,hf⟩ := h
  refine ⟨local_inverse hl T.symm,T.functor.map f,fun Z hz => ?_⟩
  let adj := T.toAdjunction
  have bij := hf _ (local_inverse hz T)
  constructor
  · intro g k he
    apply (adj.homEquiv Y Z).injective
    apply bij.1
    exact (adj.homEquiv_naturality_left f g).symm.trans
      ((congrArg (adj.homEquiv X Z) he).trans (adj.homEquiv_naturality_left f k))
  · intro g
    obtain ⟨k,hk⟩ := bij.2 (adj.homEquiv X Z g)
    refine ⟨(adj.homEquiv Y Z).symm k,?_⟩
    apply (adj.homEquiv X Z).injective
    rw [adj.homEquiv_naturality_left,Equiv.apply_symm_apply]
    exact hk

open JointGeometry.StableModels.SuspensionGeometry.Specs
lemma localization_bound {A B : CatSp} {j : ℤ} (hp : p.Prime)
    (h : LocalizationAt p A B) (hb : ∀ d < j, ∀ y : D d ⟶ A,
      ∃ n : ℕ, ¬ p ∣ n ∧ n • y = 0) :
    Connectivity.Bound B j := by
  obtain ⟨t,ht⟩ := Telescope.existence (fractions p A)
  obtain ⟨loc,f,hf⟩ := fractions_localization hp A ht
  obtain ⟨locB,g,hg⟩ := h
  obtain ⟨i,hi⟩ := (hg t.pt loc).2 f
  obtain ⟨r,hr⟩ := (hf B locB).2 g
  change g ≫ i = f at hi
  change f ≫ r = g at hr
  have eq : i ≫ r = 𝟙 B := (hg B locB).1 (by
    change g ≫ i ≫ r = g ≫ 𝟙 B
    rw [← Category.assoc,hi,hr,Category.comp_id])
  intro d hd
  have z (x : Connectivity.D d ⟶ B) : x = 0 := by
    obtain ⟨n,y,hy⟩ := (Telescope.compactMaps _ _ ht _ (sphereCompact d)).1 (x ≫ i)
    obtain ⟨m,hm,hy0⟩ := hb d hd y
    have := loc m hm
    have hy' : y ≫ t.ι.app n = 0 := by
      apply (cancel_mono (m • 𝟙 t.pt)).mp
      rw [zero_comp,Preadditive.comp_nsmul,Category.comp_id,
        ← Preadditive.nsmul_comp,hy0,zero_comp]
    rw [← Category.comp_id x,← eq,← Category.assoc,← hy,hy',zero_comp]
  exact ⟨fun x y => (z x).trans (z y).symm⟩

open Connectivity (E)
open private shiftedTargetIso from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

omit a in
lemma sphereDown {A : CatSp} (h : CompactSpec.Sphere A) :
    CompactSpec.Sphere (E.inverse.obj A) := by
  obtain ⟨S,j,hs,⟨e⟩⟩ := h
  refine ⟨S,j-1,hs,⟨?_⟩⟩
  have t := shiftedTargetIso S (j-1)
  rw [sub_add_cancel] at t
  exact E.inverse.mapIso (e ≪≫ t.symm) ≪≫ (E.unitIso.app _).symm

open JointGeometry.StableModels (backwardShiftFunctor)
lemma cellDown {A : CatSp} (h : CompactSpec.Cell A) :
    CompactSpec.Cell (E.inverse.obj A) := by
  obtain ⟨b⟩ := JointGeometry.StableModels.stableShiftEquivalence_backward.{0}
  obtain ⟨u⟩ := JointGeometry.StableModels.stableShiftEquivalence_forward.{0}
  induction h with
  | zero h => exact .zero (E.inverse.map_isZero h)
  | sphere h => exact .sphere (sphereDown h)
  | iso _ e ih => exact .iso ih (E.inverse.mapIso e)
  | @attach X Y f s _ ih =>
    have sx : CompactSpec.Sphere (L.obj (backwardShiftFunctor.obj X)) := by
      obtain ⟨S,j,hs,⟨e⟩⟩ := sphereDown s
      exact ⟨S,j,hs,⟨b.app X ≪≫ e⟩⟩
    let g := backwardShiftFunctor.map f
    have cy : CompactSpec.Cell (L.obj (backwardShiftFunctor.obj Y)) :=
      .iso ih (b.app Y).symm
    refine .iso (.attach g sx cy) ?_
    have e : L.obj (forwardShiftFunctor.obj (convenientMappingCofiber g)) ≅
        L.obj (convenientMappingCofiber f) := Iso.refl _
    exact E.unitIso.app _ ≪≫ E.inverse.mapIso ((u.app _).symm ≪≫ e)


/-- Cancel positive shifts from a localization of a finite cell object. -/
lemma finite_of_shift {A : CatSp} {X : Spc} (n : ℕ) (h : CompactSpec.Cell A)
    (l : LocalizationAt p A (susp n X)) :
    ∃ B : CatSp, CompactSpec.Cell B ∧ LocalizationAt p B (L.obj X) := by
  induction n generalizing A with
  | zero => exact ⟨A,h,l⟩
  | succ n ih =>
    have e := shiftedTargetIso X n
    rw [← Nat.cast_succ] at e
    refine ih (cellDown h) ?_
    exact localization_iso (Iso.refl _)
      (E.unitIso.app _ ≪≫ E.inverse.mapIso e) (localization_equivalence E.symm l)

omit a in
lemma lower_of_shift {X : Spc} (n : ℕ) (h : Connectivity.Bound (susp n X) n) :
    ConnectivitySpec.lower X 0 := by
  induction n with
  | zero => exact (Connectivity.bound_iff _ 0).mp h
  | succ n ih =>
    apply ih
    apply (Connectivity.boundShift _ _).mpr
    rw [Nat.cast_succ] at h
    unfold susp at h
    rw [Nat.cast_succ] at h
    exact h.iso (shiftedTargetIso X n).symm

/-- The integral power is used before any normalization. -/
abbrev circlePower (n : ℕ) (h : IsCGWH (power n 1)) : CatSp :=
  L.obj (Sequential.suspensionSpectrumOf ⟨power n 1,h⟩)

namespace Core
omit a
open Set Topology
open scoped unitInterval
variable {n : ℕ}
abbrev Config (n : ℕ) := {z : Fin n → ℝ × ℝ // Function.Injective z}
def perm (tau : Equiv.Perm (Fin n)) (z : Config n) : Config n :=
  ⟨z.val ∘ tau,z.property.comp tau.injective⟩

/-- The scale dominates the inverse of every pair separation. -/
def scale (z : Config n) : ℝ := 1 + ∑ i, ∑ j, (dist (z.val i) (z.val j))⁻¹

lemma scale_cont : Continuous (scale (n := n)) := by
  unfold scale
  refine continuous_const.add (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_)
  by_cases e : i = j
  · subst j
    simp
    exact continuous_const
  · exact ((continuous_apply i |>.comp continuous_subtype_val).dist
      (continuous_apply j |>.comp continuous_subtype_val)).inv₀
        (fun z => dist_ne_zero.mpr (z.property.ne e))

lemma scale_perm (tau : Equiv.Perm (Fin n)) (z : Config n) : scale (perm tau z) = scale z := by
  unfold scale
  congr 1
  refine Fintype.sum_equiv tau _ _ fun i => ?_
  exact Fintype.sum_equiv tau _ _ fun j => rfl

lemma scale_ge (z : Config n) {i j : Fin n} (h : i ≠ j) :
    1 ≤ dist (z.val i) (z.val j) * scale z := by
  rw [mul_comm, ← div_le_iff₀ (dist_pos.mpr (z.property.ne h))]
  simp only [one_div]
  unfold scale
  have h₁ : (dist (z.val i) (z.val j))⁻¹ ≤ ∑ k, (dist (z.val i) (z.val k))⁻¹ :=
    Finset.single_le_sum (f := fun k => (dist (z.val i) (z.val k))⁻¹)
      (fun _ _ => by positivity) (Finset.mem_univ _)
  exact h₁.trans ((Finset.single_le_sum
    (f := fun l => ∑ k, (dist (z.val l) (z.val k))⁻¹)
    (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

abbrev proj (n : ℕ) := @Quot.mk _ (Identify n (Spaces.sphere 1))
abbrev PowerQuot (n : ℕ) := Quot (Identify n (Spaces.sphere 1))

end Core
open IndexGeometry.TOP05.JamesPositive.Core

namespace Compositions
omit a
/- In type A, compositions encode cells by consecutive parabolic blocks.
The sign system makes the coefficient for splitting b into 1 and b-1
equal to ±b. The matching below uses only these coefficients. -/

inductive Prefix (p : ℕ) : List ℕ → Prop
  | nil : Prefix p []
  | one {b : ℕ} {w} : 0 < b → p ∣ b → Prefix p w → Prefix p (b :: w)
  | two {b : ℕ} {w} : 0 < b → p ∣ b+1 → Prefix p w → Prefix p (1 :: b :: w)

lemma accounting {w : List ℕ} (h : Prefix p w) :
    p ∣ w.sum ∧ p*w.length ≤ 2*w.sum := by
  induction h with
  | nil => simp
  | @one b w hb hd _ ih =>
    simp only [List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    have := Nat.le_of_dvd hb hd
    exact ⟨dvd_add hd ih.1,by omega⟩
  | @two b w hb hd _ ih =>
    simp only [List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    have := Nat.le_of_dvd (Nat.succ_pos b) hd
    exact ⟨by rw [← add_assoc,add_comm 1]; exact dvd_add hd ih.1,by omega⟩

/-- The chosen split or merge, with the upper cell first. -/
def Pair (p : ℕ) (upper lower : List ℕ) : Prop :=
  ∃ (u : List ℕ) (b : ℕ) (v : List ℕ), Prefix p u ∧ 0 < b ∧ ¬ p ∣ b+1 ∧
    upper = u ++ (b+1) :: v ∧ lower = u ++ 1 :: b :: v

lemma pivot {x y : List ℕ} (h : Pair p x y) :
    x.sum = y.sum ∧ x.length+1 = y.length ∧
    ∃ u b v, x = u ++ (b+1) :: v ∧ y = u ++ 1 :: b :: v ∧ ¬ p ∣ Nat.choose (b+1) 1 := by
  obtain ⟨u,b,v,_,_,hd,rfl,rfl⟩ := h
  refine ⟨by simp; omega,by simp; omega,u,b,v,rfl,rfl,?_⟩
  simpa using hd

def Covered (p : ℕ) (x : List ℕ) :=
  Prefix p x ∨ (∃ u, Prefix p u ∧ x = u ++ [1]) ∨ ∃ y, Pair p x y ∨ Pair p y x

lemma prepend {x w : List ℕ} (h : Covered p x)
    (hw : ∀ u, Prefix p u → Prefix p (w ++ u)) : Covered p (w ++ x) := by
  have lift {a b} (e : Pair p a b) : Pair p (w ++ a) (w ++ b) := by
    obtain ⟨u,k,v,hu,hk,hd,rfl,rfl⟩ := e
    exact ⟨w ++ u,k,v,hw u hu,hk,hd,by simp,by simp⟩
  rcases h with h|⟨u,h,rfl⟩|⟨y,h|h⟩
  · exact .inl (hw _ h)
  · exact .inr (.inl ⟨w ++ u,hw _ h,by simp⟩)
  · exact .inr (.inr ⟨w ++ y,.inl (lift h)⟩)
  · exact .inr (.inr ⟨w ++ y,.inr (lift h)⟩)

lemma covered (p : ℕ) (x : List ℕ) (pos : ∀ k ∈ x, 0 < k) : Covered p x := by
  match x with
  | [] => exact .inl .nil
  | 0 :: _ => exact absurd (pos 0 (by simp)) (by decide)
  | [1] => exact .inr (.inl ⟨[],.nil,rfl⟩)
  | 1 :: b :: v =>
    have hb := pos b (by simp)
    by_cases hd : p ∣ b+1
    · exact prepend (w := [1,b]) (covered p v (fun k h => pos k (by simp [h])))
        (fun _ h => .two hb hd h)
    · exact .inr (.inr ⟨(b+1)::v,.inr ⟨[],b,v,.nil,hb,hd,rfl,rfl⟩⟩)
  | (b+2) :: v =>
    by_cases hd : p ∣ b+2
    · exact prepend (w := [b+2]) (covered p v (fun k h => pos k (by simp [h])))
        (fun _ h => .one (by omega) hd h)
    · exact .inr (.inr ⟨1::(b+1)::v,.inl ⟨[],b+1,v,.nil,by omega,hd,rfl,rfl⟩⟩)

/-- Every cell below the normalization degree is in a unit pair. -/
theorem low_paired (hp : p.Prime) {i : ℕ} {x : List ℕ} (pos : ∀ k ∈ x, 0 < k)
    (weight : x.sum = p*i) (low : 2*(p*i)-x.length < i*(p*2-2)) :
    ∃ y, Pair p x y ∨ Pair p y x := by
  rcases covered p x pos with h|⟨u,h,rfl⟩|h
  · have le := (accounting h).2
    rw [weight,← mul_assoc, mul_comm 2, mul_assoc] at le
    have := Nat.le_of_mul_le_mul_left le hp.pos
    rw [Nat.mul_sub,← mul_assoc i p,mul_comm i p,mul_comm (p*i) 2] at low
    omega
  · simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero] at weight
    have hw : p ∣ u.sum + 1 := weight.symm ▸ dvd_mul_right p i
    exact (hp.not_dvd_one ((Nat.dvd_add_right (accounting h).1).mp hw)).elim
  · exact h


def mate (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | [1] => [1]
  | 1 :: b :: v => if p ∣ b+1 then 1 :: b :: mate p v else (b+1) :: v
  | b :: v => if p ∣ b then b :: mate p v else 1 :: (b-1) :: v

lemma mate_prefix (hp : p.Prime) {w : List ℕ} (h : Prefix p w) (v : List ℕ) :
    mate p (w ++ v) = w ++ mate p v := by
  induction h with
  | nil => rfl
  | @one b w hb hd _ ih =>
    have : 2 ≤ b := hp.two_le.trans (Nat.le_of_dvd hb hd)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' this
    simp [mate,hd,ih]
  | two hb hd _ ih => simp [mate,hd,ih]

lemma partners (hp : p.Prime) {x y : List ℕ} (h : Pair p x y) :
    mate p x = y ∧ mate p y = x := by
  obtain ⟨u,b,v,hu,hb,hd,rfl,rfl⟩ := h
  rw [mate_prefix hp hu,mate_prefix hp hu]
  cases b with
  | zero => omega
  | succ b => simp [mate,hd]

/-- A split with nonzero binomial incidence modulo p. -/
inductive Face (p : ℕ) : List ℕ → List ℕ → Prop
  | split {b k l : ℕ} {v : List ℕ} : 0 < k → 0 < l → b = k+l →
      ¬ p ∣ b.choose k → Face p (b :: v) (k :: l :: v)
  | tail {b : ℕ} {x y : List ℕ} : Face p x y → Face p (b :: x) (b :: y)

/-- Read a single part as (0,b), and read 1 followed by b as (1,b). -/
def key : List ℕ → List ℕ
  | [] => []
  | [1] => [1]
  | 1 :: b :: v => 1 :: b :: key v
  | b :: v => 0 :: b :: key v

lemma key_single {k : ℕ} (hk : 1 < k) (v : List ℕ) : key (k :: v) = 0 :: k :: key v := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k from hk)
  simp [key]

lemma face_aux (hp : p.Prime) {u : List ℕ} (hu : Prefix p u)
    {b : ℕ} (hb : 0 < b) (hd : ¬ p ∣ b+1) (v : List ℕ) {z : List ℕ}
    (f : Face p (u ++ (b+1)::v) z) :
    z = u ++ 1::b::v ∨ (mate p z).length > z.length ∨
      List.Lex (· < ·) (key z) (key (u ++ 1::b::v)) := by
  induction hu generalizing z with
  | nil =>
    simp only [List.nil_append] at *
    cases f with
    | @split _ k l _ hk hl e _ =>
      by_cases h : k = 1
      · have : l = b := by omega
        subst k l
        exact .inl rfl
      · right; right
        rw [key_single (show 1 < k by omega),key]
        exact .rel (by decide)
    | tail f =>
      right; left
      cases b with
      | zero => omega
      | succ b => simp [mate,hd]
  | @one c w hc hpc _ ih =>
    have hc2 := hp.two_le.trans (Nat.le_of_dvd hc hpc)
    simp only [List.cons_append] at f ⊢
    cases f with
    | @split _ k l _ hk hl e h =>
      have hne : k ≠ 1 := by
        intro he
        subst k
        exact h (by simpa using hpc)
      right; right
      rw [key_single (show 1 < k by omega),key_single hc2]
      exact .cons (.rel (by omega))
    | @tail _ _ y g =>
      rcases ih g with rfl|h|h
      · exact .inl rfl
      · right; left
        have he := mate_prefix hp (show Prefix p [c] from .one hc hpc .nil) y
        simp only [List.cons_append,List.nil_append] at he
        rw [he]
        simpa using h
      · right; right
        rw [key_single hc2,key_single hc2]
        exact .cons (.cons h)
  | @two c w hc hpc _ ih =>
    simp only [List.cons_append] at f ⊢
    cases f with
    | split hk hl e _ => omega
    | tail g =>
      cases g with
      | split hk hl e _ =>
        right; right
        rw [key,key]
        exact .cons (.rel (by omega))
      | @tail _ _ y g =>
        rcases ih g with rfl|h|h
        · exact .inl rfl
        · right; left
          simpa [mate,hpc] using h
        · right; right
          rw [key,key]
          exact .cons (.cons h)

/-- Among paired lower cells the incidence matrix is triangular.
This excludes closed alternating paths. -/
theorem triangular (hp : p.Prime) {x y w z : List ℕ}
    (h : Pair p x y) (h' : Pair p w z) (f : Face p x z) (hne : z ≠ y) :
    List.Lex (· < ·) (key z) (key y) := by
  obtain ⟨u,b,v,hu,hb,hd,rfl,rfl⟩ := h
  rcases face_aux hp hu hb hd v f with e|e|e
  · exact (hne e).elim
  · rw [(partners hp h').2] at e
    have := (pivot h').2.1
    omega
  · exact e

end Compositions

namespace Skeleton

omit a in
/-- A cycle can be cleared up to an allowed denominator by first clearing
its lower coordinates and then using injectivity on the upper ones. -/
theorem clear {G H K M : Type*} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup K] [AddCommGroup M] (hp : p.Prime)
    (incoming : G →+ H) (outgoing : H →+ K) (lower : H →+ M)
    (chain : ∀ x, outgoing (incoming x) = 0)
    (onto : ∀ x : M, ∃ n : ℕ, ¬ p ∣ n ∧ ∃ y, lower (incoming y) = n • x)
    (inj : ∀ x, lower x = 0 → outgoing x = 0 → ∃ n : ℕ, ¬ p ∣ n ∧ n • x = 0)
    (x : H) (hx : outgoing x = 0) :
    ∃ n : ℕ, ¬ p ∣ n ∧ ∃ y, incoming y = n • x := by
  obtain ⟨m,hm,y,hy⟩ := onto (lower x)
  obtain ⟨n,hn,h⟩ := inj (m • x - incoming y)
    (by rw [map_sub,map_nsmul,hy,sub_self])
    (by rw [map_sub,map_nsmul,hx,chain,smul_zero,sub_self])
  rw [smul_sub,sub_eq_zero] at h
  exact ⟨n*m,fun e => (hp.dvd_mul.mp e).elim hn hm,n • y,by rw [map_nsmul, mul_smul,h]⟩

end Skeleton

namespace Incidence
omit a
open Compositions
variable {ι κ τ : Type} {A : Type*} [AddCommGroup A]

/-- The only sign information needed from a cellular incidence number. -/
def Pattern (p : ℕ) (row : ι → List ℕ) (col : κ → List ℕ)
    (M : Matrix ι κ ℤ) : Prop :=
  (∀ i j, Pair p (col j) (row i) → (M i j : ZMod p) ≠ 0) ∧
  (∀ i j, (M i j : ZMod p) ≠ 0 → Face p (col j) (row i))

lemma det_unit [Fintype ι] [DecidableEq ι] (hp : p.Prime)
    {row col : ι → List ℕ} (inj : Function.Injective row)
    (matchings : ∀ i, Pair p (col i) (row i)) {M : Matrix ι ι ℤ}
    (shape : Pattern p row col M) : ¬ p ∣ M.det.natAbs := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (M.det : ZMod p) ≠ 0 := by
    rw [Int.cast_det,Matrix.det_apply',Finset.sum_eq_single (1 : Equiv.Perm ι)]
    · simpa using Finset.prod_ne_zero_iff.mpr
        (fun (i : ι) (_ : i ∈ Finset.univ) => shape.1 i i (matchings i))
    · intro e _ he
      let s := Finset.univ.filter (fun i => e i ≠ i)
      have hs : s.Nonempty := by
        by_contra h
        exact he (Equiv.ext fun i => by
          change e i = i
          by_contra ne
          exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩)
      obtain ⟨i,hi,hmin⟩ := s.exists_min_image (fun i => key (row i)) hs
      have ne := (Finset.mem_filter.mp hi).2
      have hmem : e i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.injective.ne ne⟩
      have hz : (M (e i) i : ZMod p) = 0 := by
        by_contra nz
        exact (not_lt_of_ge (hmin _ hmem)) (triangular hp (matchings i)
          (matchings (e i)) (shape.2 _ _ nz) (inj.ne ne))
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,mul_zero]
    · simp
  intro h
  apply hn
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.natCast_dvd.mpr h

def act [Fintype κ] (M : Matrix ι κ ℤ) : (κ → A) →+ (ι → A) where
  toFun x i := ∑ j, M i j • x j
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [smul_add,Finset.sum_add_distrib]

lemma act_mul [Fintype κ] [Fintype τ] (M : Matrix ι κ ℤ) (N : Matrix κ τ ℤ)
    (x : τ → A) : act M (act N x) = act (M*N) x := by
  funext i
  simp only [act,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Matrix.mul_apply,Finset.smul_sum,
    Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]

lemma act_scalar [Fintype ι] [DecidableEq ι] (d : ℤ) (x : ι → A) :
    act (d • (1 : Matrix ι ι ℤ)) x = d • x := by
  funext i
  simp [act,Matrix.one_apply,ite_smul]

lemma preimage [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (x : ι → A) :
    ∃ y, act M y = M.det.natAbs • x := by
  have h := act_mul M M.adjugate x
  rw [Matrix.mul_adjugate,act_scalar] at h
  by_cases e : 0 ≤ M.det
  · exact ⟨_,h.trans (by rw [← natCast_zsmul,Int.natCast_natAbs,abs_of_nonneg e])⟩
  · refine ⟨-(act M.adjugate x),?_⟩
    rw [map_neg,h,← natCast_zsmul,Int.natCast_natAbs,abs_of_neg (not_le.mp e),neg_smul]

lemma kernel [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (x : ι → A)
    (h : act M x = 0) : M.det.natAbs • x = 0 := by
  have e := act_mul M.adjugate M x
  rw [Matrix.adjugate_mul,act_scalar,h,map_zero] at e
  exact natAbs_nsmul_eq_zero.mpr e.symm

lemma sub_action [Fintype κ] [Fintype τ] (M : Matrix ι κ ℤ)
    (r : τ → ι) (c : τ → κ) (hc : Function.Injective c)
    (x : κ → A) (hx : ∀ i ∉ Set.range c, x i = 0) :
    act (M.submatrix r c) (x ∘ c) = act M x ∘ r := by
  funext i
  exact Fintype.sum_of_injective c hc (fun j => M (r i) (c j) • x (c j))
    (fun j => M (r i) j • x j) (fun j hj => by rw [hx j hj,smul_zero]) (fun _ => rfl)

lemma sub_det [Fintype τ] [DecidableEq τ] (hp : p.Prime)
    {row : ι → List ℕ} {col : κ → List ℕ} {M : Matrix ι κ ℤ}
    (shape : Pattern p row col M) (r : τ → ι) (c : τ → κ)
    (hr : Function.Injective (row ∘ r))
    (pairs : ∀ i, Pair p (col (c i)) (row (r i))) :
    ¬ p ∣ (M.submatrix r c).det.natAbs :=
  det_unit (col := col ∘ c) hp hr pairs
    ⟨fun _ _ => shape.1 _ _,fun _ _ => shape.2 _ _⟩

/-- Exactness up to a denominator on arbitrary abelian coefficients.
Only the middle cells have to be matched. -/
theorem matched_exact [Fintype κ] [Fintype ι] (hp : p.Prime)
    {lo : τ → List ℕ} {mid : ι → List ℕ} {hi : κ → List ℕ}
    (hm : Function.Injective mid)
    (cover : ∀ i, (∃ j, Pair p (hi j) (mid i)) ∨ ∃ j, Pair p (mid i) (lo j))
    {M : Matrix ι κ ℤ} {N : Matrix τ ι ℤ}
    (inShape : Pattern p mid hi M) (outShape : Pattern p lo mid N)
    (chain : ∀ x : κ → A, act N (act M x) = 0)
    (x : ι → A) (hx : act N x = 0) :
    ∃ n : ℕ, ¬ p ∣ n ∧ ∃ y, act M y = n • x := by
  classical
  let lower (i : ι) := ∃ j, Pair p (hi j) (mid i)
  let L := {i // lower i}
  let U := {i // ¬ lower i}
  let l : L → ι := Subtype.val
  let u : U → ι := Subtype.val
  let b : L → κ := fun i => i.property.choose
  have hb (i : L) : Pair p (hi (b i)) (mid (l i)) := i.property.choose_spec
  have bi : Function.Injective b := by
    intro i j e
    exact Subtype.ext (hm (((partners hp (hb i)).1.symm.trans
      (congrArg (fun k => mate p (hi k)) e)).trans (partners hp (hb j)).1))
  have ex (i : U) := (cover (u i)).resolve_left i.property
  let c : U → τ := fun i => (ex i).choose
  have hc (i : U) : Pair p (mid (u i)) (lo (c i)) := (ex i).choose_spec
  have ci : Function.Injective (lo ∘ c) := by
    intro i j e
    exact Subtype.ext (hm (((partners hp (hc i)).2.symm.trans
      (congrArg (mate p) e)).trans (partners hp (hc j)).2))
  let proj : (ι → A) →+ (L → A) := ⟨⟨fun x => x ∘ l,rfl⟩,fun _ _ => rfl⟩
  refine Skeleton.clear hp (act M) (act N) proj chain ?_ ?_ x hx
  · intro z
    obtain ⟨v,hv⟩ := preimage (M.submatrix l b) z
    let y := Function.extend b v (0 : κ → A)
    refine ⟨_,sub_det hp inShape l b (hm.comp Subtype.val_injective) hb,y,?_⟩
    have hy : y ∘ b = v := funext fun i => bi.extend_apply _ _ _
    have e := sub_action M l b bi y (fun j hj => Function.extend_apply' _ _ _ hj)
    rw [hy,hv] at e
    exact e.symm
  · intro z hz he
    have zero (i : ι) (hi : i ∉ Set.range u) : z i = 0 := by
      by_cases h : lower i
      · exact congrFun hz ⟨i,h⟩
      · exact (hi ⟨⟨i,h⟩,rfl⟩).elim
    have e := sub_action N c u Subtype.val_injective z zero
    rw [he] at e
    have ek := kernel (N.submatrix c u) (z ∘ u) e
    refine ⟨_,sub_det hp outShape c u ci hc,?_⟩
    funext i
    by_cases h : i ∈ Set.range u
    · obtain ⟨j,rfl⟩ := h
      exact congrFun ek j
    · simp [zero i h]


/-- A cell of the sign Thom space has dimension n plus the number of
internal edges of the composition. -/
abbrev Index := JamesCellDisksSpec.CellIndex

variable {n k : ℕ}
abbrev word (x : Index n k) := x.val.blocks

lemma word_inj : Function.Injective (word (n := n) (k := k)) :=
  fun _ _ e => Subtype.ext (Composition.ext e)

lemma pair_pos {x y : List ℕ} (h : Pair p x y) :
    (∀ i ∈ x, 0 < i) ↔ (∀ i ∈ y, 0 < i) := by
  obtain ⟨u,b,v,_,hb,_,rfl,rfl⟩ := h
  simp only [List.mem_append,List.mem_cons]
  constructor
  · intro h i hi
    rcases hi with e|rfl|rfl|e
    · exact h i (.inl e)
    · decide
    · exact hb
    · exact h i (.inr (.inr e))
  · intro h i hi
    rcases hi with e|rfl|e
    · exact h i (.inl e)
    · omega
    · exact h i (.inr (.inr (.inr e)))

lemma neighbors (hp : p.Prime) {i : ℕ} (low : k+1 < i*(p*2-2))
    (x : Index (p*i) (k+1)) :
    (∃ y : Index (p*i) (k+2), Pair p (word y) (word x)) ∨
      ∃ y : Index (p*i) k, Pair p (word x) (word y) := by
  have pos : ∀ j ∈ word x, 0 < j := fun _ h => x.val.blocks_pos h
  have wt : (word x).sum = p*i := x.val.blocks_sum
  have le : (word x).length + (k+1) = 2*(p*i) := x.property
  obtain ⟨v,h|h⟩ := low_paired hp pos wt (by omega)
  · have hv := (pair_pos h).mp pos
    have len := (pivot h).2.1
    exact .inr ⟨⟨⟨v,fun {_} => hv _,(pivot h).1.symm.trans wt⟩,
      show v.length + k = 2*(p*i) by omega⟩,h⟩
  · have hv := (pair_pos h).mpr pos
    have len := (pivot h).2.1
    exact .inl ⟨⟨⟨v,fun {_} => hv _,(pivot h).1.trans wt⟩,
      show v.length + (k+2) = 2*(p*i) by omega⟩,h⟩

open JamesCellDisksSpec (Split)

lemma split_face {x y : List ℕ} {a : ℕ} (h : Split x y a) (ha : ¬ p ∣ a) :
    Face p x y := by
  obtain ⟨u,v,b,l,r,hl,hr,he,rfl,rfl,rfl⟩ := h
  induction u with
  | nil => exact .split hl hr he ha
  | cons _ _ ih => exact .tail ih

def Incidences (M : Matrix (Index n k) (Index n (k+1)) ℤ) : Prop :=
  ∀ i j, (∀ a, Split (word j) (word i) a → (M i j).natAbs = a) ∧
    (M i j ≠ 0 → Split (word j) (word i) (M i j).natAbs)

lemma pattern {M : Matrix (Index n k) (Index n (k+1)) ℤ} (h : Incidences M) :
    Pattern p word word M := by
  constructor
  · intro i j hij
    obtain ⟨u,b,v,_,hb,hd,e,f⟩ := hij
    have hs := (h i j).1 _ ⟨u,v,b+1,1,b,by decide,hb,add_comm _ _,e,f,rfl⟩
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd,hs,Nat.choose_one_right]
    exact hd
  · intro i j hne
    have ne : M i j ≠ 0 := fun e => hne (by rw [e,Int.cast_zero])
    apply split_face ((h i j).2 ne)
    rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd] at hne

theorem exact_low (hp : p.Prime) {i : ℕ} (low : k+1 < i*(p*2-2))
    {M : Matrix (Index (p*i) (k+1)) (Index (p*i) (k+2)) ℤ}
    {N : Matrix (Index (p*i) k) (Index (p*i) (k+1)) ℤ}
    (hm : Incidences M) (hn : Incidences N)
    (chain : ∀ x : Index (p*i) (k+2) → A, act N (act M x) = 0)
    (x : Index (p*i) (k+1) → A) (hx : act N x = 0) :
    ∃ m : ℕ, ¬ p ∣ m ∧ ∃ y, act M y = m • x :=
  matched_exact hp word_inj (neighbors hp low) (pattern hm) (pattern hn) chain x hx

end Incidence

/-! Horizontal chambers. A cut records the indices to the right of
one gap. Positive gaps are nested, including when some coordinates tie.
This avoids making a discontinuous choice of sorting permutation. -/
namespace Chambers
omit a
open JamesCellDisksSpec (Cut chamber Same cuts cuts_mem reindex Shuffle Label)
open JamesCellDisks (gap gap_nn nested gap_cont reconstruct coord coord_cont diff scale_gap
  recover gap_pair gap_le same_reindex chamberCompact)

variable {n : ℕ} {i j : Fin n}

lemma same_equiv (g : chamber n) : Equivalence (Same g) :=
  ⟨fun _ _ _ => Iff.rfl,fun h A e => (h A e).symm,
   fun h h' A e => (h A e).trans (h' A e)⟩

def clip (x : Fin n → ℝ) : chamber n := by
  let g (A : Cut n) := min 1 (gap x A)
  have nn (A) : 0 ≤ g A := le_min zero_le_one (gap_nn _ _)
  refine ⟨g,nn,fun A B ha hb =>
    nested _ A B (lt_of_lt_of_le ha (min_le_right _ _))
      (lt_of_lt_of_le hb (min_le_right _ _)),?_⟩
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun A => by
    rw [Real.norm_eq_abs,abs_of_nonneg (nn A)]
    exact min_le_left _ _

lemma clip_cont : Continuous (clip (n := n)) :=
  (continuous_pi fun A => continuous_const.min (gap_cont A)).subtype_mk _

lemma close {x : Fin n → ℝ} (h : Same (clip x) i j) :
    x i - x j ≤ Fintype.card (Cut n) := by
  rw [← reconstruct x i j]
  unfold coord
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _A : Cut n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro A _
      split <;> split
      · simp
      · rename_i hi hj
        rw [sub_zero]
        by_contra! hlt
        exact hj ((h A (min_eq_left hlt.le)).mp hi)
      · linarith [gap_nn x A]
      · simp
    _ = _ := by simp

def stretch (z : Config n) : ℝ := (Fintype.card (Cut n) + 1 : ℝ) * scale z

lemma stretch_ge (z : Config n) : 1 ≤ stretch z := by
  have h : 1 ≤ scale z := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  exact one_le_mul_of_one_le_of_one_le (by simp) h

lemma stretch_cont : Continuous (stretch (n := n)) := continuous_const.mul scale_cont

def project (z : Config n) : chamber n := clip fun i => stretch z * (z.val i).1

lemma project_cont : Continuous (project (n := n)) :=
  clip_cont.comp (continuous_pi fun i => stretch_cont.mul
    ((continuous_apply i).comp continuous_subtype_val).fst)

/-- Vertical coordinates strictly order each block, so a tie in the
vertical sorting is immaterial after passing to the face identifications. -/
lemma vertical_ne (z : Config n) (hs : Same (project z) i j) (h : i ≠ j) :
    (z.val i).2 ≠ (z.val j).2 := by
  intro e
  let x (k : Fin n) := stretch z * (z.val k).1
  have h₁ : x i - x j ≤ Fintype.card (Cut n) := close (x := x) hs
  have h₂ : x j - x i ≤ Fintype.card (Cut n) :=
    close (x := x) ((same_equiv _).symm hs)
  have h₃ := mul_le_mul_of_nonneg_left (scale_ge z h)
    (show (0:ℝ) ≤ Fintype.card (Cut n) + 1 by positivity)
  rw [Prod.dist_eq,e,dist_self,max_eq_left dist_nonneg,Real.dist_eq] at h₃
  unfold x stretch at h₁ h₂
  rcases le_total (z.val j).1 (z.val i).1 with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at h₃
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at h₃
    linarith


open scoped unitInterval
abbrev Wide (n : ℕ) := {q : chamber n × (Fin n → ℝ) //
  ∀ i j, Same q.1 i j → i ≠ j → q.2 i ≠ q.2 j}

def Forget (u v : Wide n) :=
  u.val.1 = v.val.1 ∧ ∀ i j, Same u.val.1 i j →
    (u.val.2 i < u.val.2 j ↔ v.val.2 i < v.val.2 j)

abbrev Thin (n : ℕ) := Quot (Forget (n := n))

def pack (z : Config n) : Wide n :=
  ⟨(project z,fun i => (z.val i).2),fun _ _ => vertical_ne z⟩

lemma pack_cont : Continuous (pack (n := n)) :=
  (project_cont.prodMk (continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).snd)).subtype_mk _

def px (w : Wide n) (i : Fin n) := (n+1 : ℝ) * coord w.val.1.val i

lemma px_cont : Continuous (px (n := n)) := by
  exact continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp
    (coord_cont.comp (continuous_subtype_val.comp (continuous_subtype_val.fst))))

lemma far {g : chamber n} (h : ¬ Same g i j) :
    1 ≤ |coord g.val i - coord g.val j| := by
  unfold Same at h
  push Not at h
  obtain ⟨A,ha,h⟩ := h
  have hp : 0 < g.val A := ha.symm ▸ zero_lt_one
  rcases h with ⟨hi,hj⟩|⟨hi,hj⟩
  · exact ha.ge.trans ((diff g.property.1 g.property.2.1 hp hi hj).trans (le_abs_self _))
  ·
    rw [abs_sub_comm]
    exact ha.ge.trans ((diff g.property.1 g.property.2.1 hp hj hi).trans (le_abs_self _))

def affinity (g : chamber n) (i j : Fin n) :=
  max 0 (1 - |coord g.val i - coord g.val j|)

lemma affinity_cont (i j : Fin n) : Continuous (fun w : Wide n => affinity w.val.1 i j) := by
  have h (i : Fin n) : Continuous (fun w : Wide n => coord w.val.1.val i) :=
    (continuous_apply i).comp (coord_cont.comp
      (continuous_subtype_val.comp continuous_subtype_val.fst))
  exact continuous_const.max (continuous_const.sub ((h i).sub (h j)).abs)

lemma affinity_zero {g : chamber n} (h : ¬ Same g i j) : affinity g i j = 0 :=
  max_eq_left (sub_nonpos.mpr (far h))

def score (w : Wide n) (i j : Fin n) :=
  if w.val.2 j < w.val.2 i then affinity w.val.1 i j else 0

lemma score_cont (i j : Fin n) : Continuous (fun w : Wide n => score w i j) := by
  have ht (i : Fin n) : Continuous (fun w : Wide n => w.val.2 i) :=
    (continuous_apply i).comp continuous_subtype_val.snd
  unfold score
  apply Continuous.if _ (affinity_cont i j) continuous_const
  intro w hw
  have e : w.val.2 j = w.val.2 i := frontier_lt_subset_eq (ht j) (ht i) hw
  by_cases h : i = j
  · subst j
    exfalso
    simp at hw
  · exact affinity_zero fun hs => w.property i j hs h e.symm

def py (w : Wide n) (i : Fin n) := ∑ j, score w i j

lemma py_cont : Continuous (py (n := n)) :=
  continuous_pi fun i => continuous_finsetSum _ fun j _ => score_cont i j

lemma py_eq {w v : Wide n} (e : Forget w v) : py w = py v := by
  funext i
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : Same w.val.1 i j
  · unfold score
    simp only [e.2 _ _ ((same_equiv _).symm h),e.1]
  · have h' : ¬ Same v.val.1 i j := e.1 ▸ h
    simp [score,affinity_zero h,affinity_zero h']

lemma score_bound (w : Wide n) (h : w.val.2 i < w.val.2 j) (k : Fin n) :
    score w i k - score w j k ≤ |coord w.val.1.val i - coord w.val.1.val j| := by
  unfold score
  by_cases he : w.val.2 k < w.val.2 i
  · rw [ite_eq_left he,ite_eq_left (he.trans h)]
    have t := abs_sub_le (coord w.val.1.val j) (coord w.val.1.val i) (coord w.val.1.val k)
    rw [abs_sub_comm (coord w.val.1.val j) (coord w.val.1.val i)] at t
    unfold affinity
    rw [sub_le_iff_le_add]
    exact max_le (add_nonneg (abs_nonneg _) (le_max_left _ _))
      (by linarith [le_max_right (0 : ℝ) (1 - |coord w.val.1.val j - coord w.val.1.val k|)])
  · rw [ite_eq_right he]
    have ht : 0 ≤ if w.val.2 k < w.val.2 j then affinity w.val.1 j k else 0 :=
      ite_nonneg (le_max_left _ _) le_rfl
    exact (sub_nonpos.mpr ht).trans (abs_nonneg _)

lemma py_lt (w : Wide n) (h : w.val.2 i < w.val.2 j) (close : |px w i - px w j| < 1) :
    py w i < py w j := by
  let d := |coord w.val.1.val i - coord w.val.1.val j|
  have hd : (n+1 : ℝ) * d < 1 := by
    unfold px at close
    rwa [← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ n+1)] at close
  let f := fun k => d - (score w i k - score w j k)
  have hn (k) : 0 ≤ f k := sub_nonneg.mpr (score_bound w h k)
  have one : 1 ≤ f i := by
    simp only [f,score,lt_self_iff_false,ite_false,ite_eq_left h,affinity,
      abs_sub_comm (coord w.val.1.val j) (coord w.val.1.val i)]
    unfold d
    linarith [le_max_right (0:ℝ) (1-|coord w.val.1.val i - coord w.val.1.val j|)]
  have e := one.trans (Finset.single_le_sum (f := f) (fun k _ => hn k) (Finset.mem_univ i))
  simp only [f,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at e
  unfold py
  have dd : 0 ≤ d := abs_nonneg _
  linarith

lemma same_px (w : Wide n) (e : px w i = px w j) : Same w.val.1 i j := by
  have eq := mul_left_cancel₀ (by positivity : (n+1 : ℝ) ≠ 0)
    (show (n+1 : ℝ) * coord w.val.1.val i = (n+1 : ℝ) * coord w.val.1.val j from e)
  by_contra h
  have := far h
  norm_num [eq] at this

def place (w : Wide n) : Config n :=
  ⟨fun i => (px w i,py w i),by
    intro i j he
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    by_contra ne
    rcases lt_or_gt_of_ne (w.property i j (same_px w hx) ne) with h|h
    · exact (py_lt w h (by simp [hx])).ne hy
    · exact (py_lt w h (by simp [hx])).ne hy.symm⟩

lemma place_cont : Continuous (place (n := n)) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i =>
    ((continuous_apply i).comp px_cont).prodMk ((continuous_apply i).comp py_cont)

lemma place_eq {w v : Wide n} (h : Forget w v) : place w = place v := by
  apply Subtype.ext
  change (fun i => (px w i,py w i)) = (fun i => (px v i,py v i))
  unfold px
  rw [h.1,py_eq h]

def toThin (n : ℕ) : C(Config n,Thin n) :=
  ⟨fun z => Quot.mk _ (pack z),continuous_quot_mk.comp pack_cont⟩

def toConfig (n : ℕ) : C(Thin n,Config n) :=
  ⟨Quot.lift place (fun _ _ => place_eq),continuous_quot_lift _ place_cont⟩

lemma clip_strict (x : Fin n → ℝ) (h : x i < x j) :
    coord (clip x).val i < coord (clip x).val j := by
  have ex : ∃ A : Cut n, 0 < gap x A ∧ j ∈ A.val ∧ i ∉ A.val := by
    by_contra! he
    have b : coord (gap x) j ≤ coord (gap x) i := by
      apply Finset.sum_le_sum
      intro A _
      split <;> split
      · exact le_rfl
      · exact le_of_not_gt fun hp => by solve_by_elim
      · exact gap_nn _ _
      · exact le_rfl
    linarith [reconstruct x i j]
  obtain ⟨A,ha,hj,hi⟩ := ex
  have p : 0 < (clip x).val A := lt_min zero_lt_one ha
  exact sub_pos.mp (p.trans_le (diff (clip x).property.1 (clip x).property.2.1 p hj hi))

lemma place_strict (z : Config n) (h : (z.val i).1 < (z.val j).1) :
    px (pack z) i < px (pack z) j := by
  have hpos := zero_lt_one.trans_le (stretch_ge z)
  exact mul_lt_mul_of_pos_left (clip_strict (fun k => stretch z * (z.val k).1)
    (mul_lt_mul_of_pos_left h hpos)) (by positivity)

def interpolate (t : I) (z : Config n) (i : Fin n) :=
  (1-t.val) • z.val i + t.val • (place (pack z)).val i

lemma interpolate_inj (t : I) (z : Config n) : Function.Injective (interpolate t z) := by
  have strict {a b c d : ℝ} (h : a < b) (k : c < d) :
      (1-t.val)*a + t.val*c < (1-t.val)*b + t.val*d := by
    have u := mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr t.property.2)
    rcases t.property.1.eq_or_lt with e|e
    · simpa [← e] using h
    · exact add_lt_add_of_le_of_lt u (mul_lt_mul_of_pos_left k e)
  intro i j e
  have hx := congrArg Prod.fst e
  have hy := congrArg Prod.snd e
  have first : (z.val i).1 = (z.val j).1 := by
    rcases lt_trichotomy (z.val i).1 (z.val j).1 with h|h|h
    · exact ((strict h (place_strict z h)).ne hx).elim
    · exact h
    · exact ((strict h (place_strict z h)).ne hx.symm).elim
  rcases t.property.1.eq_or_lt with ee|ee
  · have z0 : t = 0 := Subtype.ext ee.symm
    subst t
    exact z.property (by simpa [interpolate] using e)
  have hpx : px (pack z) i = px (pack z) j := by
    change (1-t.val)*(z.val i).1 + t.val * px (pack z) i =
      (1-t.val)*(z.val j).1 + t.val * px (pack z) j at hx
    rw [first] at hx
    exact mul_left_cancel₀ ee.ne' (add_left_cancel hx)
  apply z.property
  apply Prod.ext first
  rcases lt_trichotomy (z.val i).2 (z.val j).2 with h|h|h
  · exact ((strict h (py_lt (pack z) (i := i) (j := j) h (by simp [hpx]))).ne hy).elim
  · exact h
  · exact ((strict h (py_lt (pack z) (i := j) (j := i) h (by simp [hpx]))).ne hy.symm).elim


def slide (t : I) (z : Config n) : Config n := ⟨interpolate t z,interpolate_inj t z⟩

lemma slide_cont : Continuous (fun p : I × Config n => slide p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have ht : Continuous (fun p : I × Config n => p.1.val) := continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub ht).smul ((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_snd))).add
      (ht.smul ((continuous_apply i).comp (continuous_subtype_val.comp
        ((place_cont.comp pack_cont).comp continuous_snd))))

def slideHom (n : ℕ) :
    (ContinuousMap.id (Config n)).Homotopy ((toConfig n).comp (toThin n)) := by
  refine ⟨⟨_,slide_cont⟩,?_,?_⟩
  · intro z
    apply Subtype.ext
    funext i
    change interpolate 0 z i = z.val i
    simp [interpolate]
  · intro z
    apply Subtype.ext
    funext i
    change interpolate 1 z i = (place (pack z)).val i
    simp [interpolate]

def factor (t : I) (w : Wide n) :=
  1 + t.val * (stretch (place w) * (n+1 : ℝ) - 1)

lemma factor_ge (t : I) (w : Wide n) : 1 ≤ factor t w :=
  le_add_of_nonneg_right (mul_nonneg t.property.1
    (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (stretch_ge _) (by simp))))

def grow (t : I) (w : Wide n) := clip fun i => factor t w * coord w.val.1.val i

lemma grow_val (t : I) (w : Wide n) (A : Cut n) :
    (grow t w).val A = min 1 (factor t w * w.val.1.val A) := by
  change min 1 (gap (fun i => factor t w * coord w.val.1.val i) A) = _
  rw [scale_gap _ _ (zero_le_one.trans (factor_ge _ _)),
    recover w.val.1.property.1 w.val.1.property.2.1]

lemma grows (t : I) (w : Wide n) (h : Same (grow t w) i j) : Same w.val.1 i j := by
  intro A ha
  exact h A (by rw [grow_val,ha,mul_one,min_eq_left (factor_ge _ _)])

def widen (t : I) (w : Wide n) : Wide n :=
  ⟨(grow t w,w.val.2),fun _ _ h => w.property _ _ (grows t w h)⟩

lemma widen_cont : Continuous (fun p : I × Wide n => widen p.1 p.2) := by
  have ht : Continuous (fun p : I × Wide n => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hf : Continuous (fun p : I × Wide n => factor p.1 p.2) :=
    continuous_const.add (ht.mul
      ((((stretch_cont.comp place_cont).comp continuous_snd).mul continuous_const).sub
        continuous_const))
  have hg : Continuous (fun p : I × Wide n => grow p.1 p.2) :=
    clip_cont.comp (continuous_pi fun i => hf.mul ((continuous_apply i).comp
      (coord_cont.comp (continuous_subtype_val.comp
        ((continuous_subtype_val.comp continuous_snd).fst)))))
  exact (hg.prodMk (continuous_subtype_val.comp continuous_snd).snd).subtype_mk _

lemma widen_rel (t : I) {w v : Wide n} (h : Forget w v) :
    Forget (widen t w) (widen t v) := by
  refine ⟨?_,fun i j he => h.2 _ _ (grows _ _ he)⟩
  change grow t w = grow t v
  unfold grow factor
  rw [h.1,place_eq h]

lemma grow_start (w : Wide n) : grow 0 w = w.val.1 := by
  apply Subtype.ext
  funext A
  rw [grow_val]
  have h := (norm_le_pi_norm w.val.1.val A).trans w.val.1.property.2.2
  rw [Real.norm_eq_abs,abs_of_nonneg (w.val.1.property.1 A)] at h
  simp [factor,min_eq_right h]

lemma grow_end (w : Wide n) : grow 1 w = project (place w) := by
  have e : factor 1 w = stretch (place w) * (n+1 : ℝ) := by simp [factor]
  unfold grow project
  rw [e]
  simp only [place,px,mul_assoc]

lemma near {z : Config n} (h : Same (project z) i j) :
    |(z.val i).1 - (z.val j).1| < 1 := by
  have u := close (x := fun i => stretch z * (z.val i).1) h
  have v := close (x := fun i => stretch z * (z.val i).1) ((same_equiv _).symm h)
  have ht : (Fintype.card (Cut n) : ℝ) < stretch z := by
    have hs : 1 ≤ scale z := le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    unfold stretch
    nlinarith [(Nat.cast_nonneg (α := ℝ) (Fintype.card (Cut n)))]
  rw [← mul_sub] at u v
  have pos := zero_lt_one.trans_le (stretch_ge z)
  have h₁ := (mul_lt_mul_iff_right₀ pos).mp
    (show stretch z * ((z.val i).1 - (z.val j).1) < stretch z * 1 by simpa using u.trans_lt ht)
  have h₂ := (mul_lt_mul_iff_right₀ pos).mp
    (show stretch z * ((z.val j).1 - (z.val i).1) < stretch z * 1 by simpa using v.trans_lt ht)
  exact abs_lt.mpr ⟨by linarith,h₁⟩

lemma widen_end (w : Wide n) : Forget (widen 1 w) (pack (place w)) := by
  refine ⟨grow_end w,?_⟩
  intro i j h
  have hs := grows 1 w h
  change Same (grow 1 w) i j at h
  rw [grow_end] at h
  have e : |px w i - px w j| < 1 := near (z := place w) h
  change w.val.2 i < w.val.2 j ↔ py w i < py w j
  constructor
  · exact fun he => py_lt w he e
  · intro he
    have hij : i ≠ j := fun eq => he.ne (congrArg _ eq)
    rcases lt_or_gt_of_ne (w.property _ _ hs hij) with h'|h'
    · exact h'
    · exact (he.asymm (py_lt w h' (by rwa [abs_sub_comm]))).elim

lemma gap_perm (s : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (A : Cut n) :
    gap (x ∘ s) A = gap x (cuts s A) := by
  apply le_antisymm
  · rcases (gap_nn (x ∘ s) A).eq_or_lt with e|e
    · exact e.ge.trans (gap_nn _ _)
    obtain ⟨i,hi,j,hj,h⟩ := gap_pair x (cuts s A)
    obtain ⟨i,rfl⟩ := s.surjective i
    obtain ⟨j,rfl⟩ := s.surjective j
    rw [h]
    exact (gap_le e ((cuts_mem _ _ _).mp hi) (mt (cuts_mem _ _ _).mpr hj)).trans
      (le_max_right _ _)
  · rcases (gap_nn x (cuts s A)).eq_or_lt with e|e
    · exact e.ge.trans (gap_nn _ _)
    obtain ⟨i,hi,j,hj,h⟩ := gap_pair (x ∘ s) A
    rw [h]
    exact (gap_le e ((cuts_mem s A i).mpr hi) (mt (cuts_mem s A j).mp hj)).trans
      (le_max_right _ _)

def Relabel (s : Equiv.Perm (Fin n)) (w v : Wide n) :=
  (∀ A, v.val.1.val A = w.val.1.val (cuts s A)) ∧ v.val.2 = w.val.2 ∘ s

lemma pack_perm (s : Equiv.Perm (Fin n)) (z : Config n) :
    Relabel s (pack z) (pack (perm s z)) := by
  refine ⟨fun A => ?_,rfl⟩
  have e : stretch (perm s z) = stretch z := by unfold stretch; rw [scale_perm]
  change min 1 (gap (fun i => stretch (perm s z) * (z.val (s i)).1) A) = _
  rw [e]
  exact congrArg (min 1) (gap_perm s (fun i => stretch z * (z.val i).1) A)

lemma coord_perm {s : Equiv.Perm (Fin n)} {w v : Wide n} (e : Relabel s w v) (i : Fin n) :
    coord v.val.1.val i = coord w.val.1.val (s i) := by
  refine Fintype.sum_equiv (cuts s) _ _ fun A => ?_
  simp only [cuts_mem,e.1]

lemma place_perm {s : Equiv.Perm (Fin n)} {w v : Wide n} (e : Relabel s w v) :
    place v = perm s (place w) := by
  apply Subtype.ext
  funext i
  change (px v i,py v i) = (px w (s i),py w (s i))
  refine Prod.ext (congrArg ((n+1:ℝ) * ·) (coord_perm e i)) ?_
  change py v i = py w (s i)
  exact Fintype.sum_equiv s _ _ fun j => by
    simp only [score,e.2,Function.comp_apply,affinity,coord_perm e]

lemma slide_perm (s : Equiv.Perm (Fin n)) (t : I) (z : Config n) :
    slide t (perm s z) = perm s (slide t z) := by
  apply Subtype.ext
  funext i
  change interpolate t (perm s z) i = interpolate t z (s i)
  unfold interpolate
  rw [place_perm (pack_perm s z)]
  rfl

lemma widen_perm {s : Equiv.Perm (Fin n)} {w v : Wide n} (e : Relabel s w v) (t : I) :
    Relabel s (widen t w) (widen t v) := by
  refine ⟨fun A => ?_,e.2⟩
  change (grow t v).val A = (grow t w).val (cuts s A)
  rw [grow_val,grow_val,e.1]
  unfold factor stretch
  rw [place_perm e,scale_perm]


abbrev Domain (n : ℕ) := (Wide n × Label n) ⊕ Unit

inductive Glue (n : ℕ) : Domain n → Domain n → Prop
  | order {w v} (x : Label n) (e : Forget w v) : Glue n (.inl (w,x)) (.inl (v,x))
  | relabel {w v} (s : Equiv.Perm (Fin n)) (x : Label n) (e : Relabel s w v) :
      Glue n (.inl (w,x)) (.inl (v,x ∘ s))
  | base (w : Wide n) (x : Label n) (j : Fin n) (e : x j = (Spaces.sphere 1).point) :
      Glue n (.inl (w,x)) (.inr ())

abbrev q (n : ℕ) := @Quot.mk _ (Glue n)
def quotientSpace (n : ℕ) := based (Quot (Glue n)) (q n (.inr ()))

def push (n : ℕ) : BasedMap (power n 1) (quotientSpace n) := by
  let f : Raw n (Spaces.sphere 1) → Quot (Glue n) :=
    Sum.elim (fun p => q n (.inl (pack p.1,p.2))) (fun _ => q n (.inr ()))
  have e : ∀ x y, Identify n (Spaces.sphere 1) x y → f x = f y := by
    intro x y he
    cases he with
    | perm z x s => exact Quot.sound (.relabel s x (pack_perm s z))
    | collapse z x j e => exact Quot.sound (.base (pack z) x j e)
  exact ⟨⟨Quot.lift f e,continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨continuous_quot_mk.comp (continuous_inl.comp
      ((pack_cont.comp continuous_fst).prodMk continuous_snd)),continuous_const⟩)⟩,rfl⟩

def pull (n : ℕ) : BasedMap (quotientSpace n) (power n 1) := by
  let f : Domain n → PowerQuot n :=
    Sum.elim (fun p => proj n (.inl (place p.1,p.2))) (fun _ => proj n (.inr ()))
  have e : ∀ x y, Glue n x y → f x = f y := by
    intro x y he
    cases he with
    | @order w v x e =>
      change proj n (.inl (place w,x)) = proj n (.inl (place v,x))
      rw [place_eq e]
    | @relabel w v s x e =>
      change proj n (.inl (place w,x)) = proj n (.inl (place v,x ∘ s))
      rw [place_perm e]
      exact Quot.sound (.perm _ _ _)
    | base w x j e => exact Quot.sound (.collapse _ _ j e)
  exact ⟨⟨Quot.lift f e,continuous_quot_lift _ (continuous_sum_dom.mpr
    ⟨continuous_quot_mk.comp (continuous_inl.comp
      ((place_cont.comp continuous_fst).prodMk continuous_snd)),continuous_const⟩)⟩,rfl⟩

def pathMap {X : Type} [TopologicalSpace X] (r : (X × Label n ⊕ Unit) →
    (X × Label n ⊕ Unit) → Prop) (H : C(I × X,X)) :
    C(X × Label n ⊕ Unit,C(I,Quot r)) := by
  let f : X × Label n ⊕ Unit → C(I,Quot r) :=
    Sum.elim (fun p => ⟨fun t => Quot.mk r (.inl (H (t,p.1),p.2)),
      continuous_quot_mk.comp (continuous_inl.comp
        ((H.continuous.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const))⟩)
        (fun _ => ContinuousMap.const _ (Quot.mk r (.inr ())))
  refine ⟨f,continuous_sum_dom.mpr ⟨?_,continuous_const⟩⟩
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_quot_mk.comp (continuous_inl.comp
      ((H.continuous.comp (continuous_snd.prodMk continuous_fst.fst)).prodMk continuous_fst.snd))

def pathDesc {X : Type} [TopologicalSpace X] (r : (X × Label n ⊕ Unit) →
    (X × Label n ⊕ Unit) → Prop) (H : C(I × X,X))
    (he : ∀ x y, r x y → ∀ t, pathMap r H x t = pathMap r H y t) : C(I × Quot r,Quot r) :=
  let G : C(Quot r,C(I,Quot r)) :=
    ⟨Quot.lift (pathMap r H) (fun x y e => ContinuousMap.ext (he x y e)),
      continuous_quot_lift _ (pathMap r H).continuous⟩
  ⟨fun p => G p.2 p.1,(G.continuous.comp continuous_snd).eval continuous_fst⟩

lemma pull_push (n : ℕ) : (BasedMap.id (power n 1)).hom.HomotopicRel
    ((pull n).comp (push n)).hom {(power n 1).point} := by
  let H : C(I × Config n,Config n) := ⟨_,slide_cont⟩
  let r := Identify n (Spaces.sphere 1)
  have e : ∀ x y, r x y → ∀ t, pathMap (n := n) r H x t = pathMap r H y t := by
    intro x y h t
    cases h with
    | perm z x s =>
      change proj n (.inl (slide t z,x)) = proj n (.inl (slide t (perm s z),x ∘ s))
      rw [slide_perm]
      exact Quot.sound (.perm _ _ _)
    | collapse z x j h => exact Quot.sound (.collapse _ _ j h)
  refine ⟨⟨⟨pathDesc (n := n) r H e,?_,?_⟩,?_⟩⟩
  · intro x
    obtain ⟨x,rfl⟩ := Quot.exists_rep (r := r) x
    rcases x with ⟨z,x⟩|⟨⟩
    · exact congrArg (fun w => proj n (.inl (w,x))) ((slideHom n).apply_zero z)
    · rfl
  · intro x
    obtain ⟨x,rfl⟩ := Quot.exists_rep (r := r) x
    rcases x with ⟨z,x⟩|⟨⟩
    · exact congrArg (fun w => proj n (.inl (w,x))) ((slideHom n).apply_one z)
    · rfl
  · rintro t x (hx : x = _)
    subst x
    rfl

lemma push_pull (n : ℕ) : (BasedMap.id (quotientSpace n)).hom.HomotopicRel
    ((push n).comp (pull n)).hom {(quotientSpace n).point} := by
  let H : C(I × Wide n,Wide n) := ⟨_,widen_cont⟩
  have e : ∀ x y, Glue n x y → ∀ t, pathMap (n := n) (Glue n) H x t =
      pathMap (Glue n) H y t := by
    intro x y h t
    cases h with
    | order x h => exact Quot.sound (.order x (widen_rel t h))
    | relabel s x h => exact Quot.sound (.relabel s x (widen_perm h t))
    | base w x j h => exact Quot.sound (.base (widen t w) x j h)
  refine ⟨⟨⟨pathDesc (n := n) (Glue n) H e,?_,?_⟩,?_⟩⟩
  · intro x
    obtain ⟨x,rfl⟩ := Quot.exists_rep (r := Glue n) x
    rcases x with ⟨w,x⟩|⟨⟩
    · exact Quot.sound (Glue.order x (show Forget (widen 0 w) w from
        ⟨grow_start _,fun _ _ _ => Iff.rfl⟩))
    · rfl
  · intro x
    obtain ⟨x,rfl⟩ := Quot.exists_rep (r := Glue n) x
    rcases x with ⟨w,x⟩|⟨⟩
    · exact Quot.sound (Glue.order x (widen_end w))
    · rfl
  · rintro t x (hx : x = _)
    subst x
    rfl

def weight (g : chamber n) (i j : Fin n) : ℝ :=
  ∏ A : Cut n, if i ∈ A.val ↔ j ∈ A.val then 1 else 1 - g.val A

lemma weight_ne (g : chamber n) : weight g i j ≠ 0 ↔ Same g i j := by
  rw [weight,Finset.prod_ne_zero_iff]
  constructor
  · intro h A ha
    by_contra he
    simpa [he,ha] using h A (Finset.mem_univ _)
  · intro h A _
    split
    · exact one_ne_zero
    · next he => exact sub_ne_zero.mpr fun e => he (h A e.symm)

def tag (w : Wide n) (i j : Fin n) :=
  if w.val.2 i < w.val.2 j then weight w.val.1 i j else 0

lemma tag_cont (i j : Fin n) : Continuous (fun w : Wide n => tag w i j) := by
  have ht (i : Fin n) : Continuous (fun w : Wide n => w.val.2 i) :=
    (continuous_apply i).comp continuous_subtype_val.snd
  have hw : Continuous (fun w : Wide n => weight w.val.1 i j) := by
    apply continuous_finsetProd
    intro A _
    by_cases h : i ∈ A.val ↔ j ∈ A.val
    · simp only [ite_eq_left h]; exact continuous_const
    · simp only [ite_eq_right h]
      exact continuous_const.sub ((continuous_apply A).comp
        (continuous_subtype_val.comp continuous_subtype_val.fst))
  unfold tag
  apply Continuous.if _ hw continuous_const
  intro w hm
  have e : w.val.2 i = w.val.2 j := frontier_lt_subset_eq (ht i) (ht j) hm
  by_cases h : i = j
  · subst j
    exfalso
    simp at hm
  · by_contra ne
    exact w.property i j ((weight_ne _).mp ne) h e

lemma tag_ne (w : Wide n) (h : Same w.val.1 i j) :
    tag w i j ≠ 0 ↔ w.val.2 i < w.val.2 j := by
  unfold tag
  split <;> simp_all only [weight_ne,ne_eq,not_true_eq_false,
    iff_self]

lemma tag_order {w v : Wide n} (e : Forget w v) : tag w = tag v := by
  funext i j
  unfold tag
  rw [← e.1]
  by_cases h : Same w.val.1 i j
  · simp only [e.2 i j h]
  · have hz : weight w.val.1 i j = 0 := by contrapose! h; exact (weight_ne _).mp h
    simp [hz]

lemma tag_perm {s : Equiv.Perm (Fin n)} {w v : Wide n} (e : Relabel s w v) (i j : Fin n) :
    tag v i j = tag w (s i) (s j) := by
  unfold tag
  rw [e.2]
  simp only [Function.comp_apply]
  split
  · exact Fintype.prod_equiv (cuts s) _ _ fun A => by simp only [cuts_mem,e.1]
  · rfl

abbrev Code (n : ℕ) := (Cut n → ℝ) × (Fin n → Fin n → ℝ) × Label n

def code (s : Equiv.Perm (Fin n)) (a : Wide n × Label n) : Code n :=
  (a.1.val.1.val ∘ cuts s,fun i j => tag a.1 (s i) (s j),a.2 ∘ s)

lemma code_cont (s : Equiv.Perm (Fin n)) : Continuous (code s) := by
  exact (continuous_pi fun A => (continuous_apply (cuts s A)).comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst).fst)).prodMk
    ((continuous_pi fun i => continuous_pi fun j =>
      (tag_cont (s i) (s j)).comp continuous_fst).prodMk
      (continuous_pi fun i => (continuous_apply (s i)).comp continuous_snd))

lemma cuts_mul (s t : Equiv.Perm (Fin n)) (A : Cut n) :
    cuts (s*t) A = cuts s (cuts t A) := by
  apply Subtype.ext
  ext i
  obtain ⟨i,rfl⟩ := (s*t).surjective i
  rw [cuts_mem,Equiv.Perm.mul_apply,cuts_mem,cuts_mem]

lemma code_one (a : Wide n × Label n) :
    code 1 a = (a.1.val.1.val,tag a.1,a.2) := by
  have e : cuts (1 : Equiv.Perm (Fin n)) = 1 := by
    ext A : 1
    apply Subtype.ext
    ext i
    exact cuts_mem 1 A i
  simp [code,e]

lemma code_eq (s : Equiv.Perm (Fin n)) (a b : Wide n × Label n)
    (he : code s a = code 1 b) : q n (.inl a) = q n (.inl b) := by
  rw [code_one] at he
  obtain ⟨eg,et,ex⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  have hs (i j) (h : Same b.1.val.1 i j) : Same a.1.val.1 (s i) (s j) := by
    intro A ha
    obtain ⟨A,rfl⟩ := (cuts s).surjective A
    rw [cuts_mem,cuts_mem]
    exact h A (by rw [← eg]; exact ha)
  let v : Wide n := ⟨(b.1.val.1,a.1.val.2 ∘ s),fun i j h ne =>
    a.1.property _ _ (hs i j h) (s.injective.ne ne)⟩
  have r : Relabel s a.1 v := ⟨fun A => congrFun eg.symm A,rfl⟩
  have f : Forget v b.1 := by
    refine ⟨rfl,fun i j h => ?_⟩
    rw [← tag_ne v h,← tag_ne b.1 h,tag_perm r]
    rw [show tag a.1 (s i) (s j) = tag b.1 i j from
      congrFun (congrFun et i) j]
  refine (Quot.sound (Glue.relabel s a.2 r)).trans ?_
  rw [ex]
  exact Quot.sound (Glue.order b.2 f)

lemma distinguish (x : Wide n × Label n) (y : Domain n)
    (hx : ∀ i, x.2 i ≠ (Spaces.sphere 1).point)
    (hxy : ∀ b, y = .inl b → ∀ s, code s x ≠ code 1 b) :
    ∃ g : C(Quot (Glue n),ℝ), g (q n (.inl x)) ≠ g (q n y) := by
  let : MetricSpace (Spaces.sphere 1) := inferInstanceAs (MetricSpace (P202.Cellular.Sphere (1+1)))
  let O := Set.range (fun s : Equiv.Perm (Fin n) => code s x)
  let B := ⋃ i : Fin n, {c : Code n | c.2.2 i = (Spaces.sphere 1).point}
  have hb : IsClosed B := isClosed_iUnion_of_finite fun i =>
    isClosed_eq ((continuous_apply i).comp continuous_snd.snd) continuous_const
  let Y : Set (Code n) := Sum.elim (fun a => {code 1 a}) (fun _ => ∅) y
  have hy : IsClosed Y := by cases y; exact isClosed_singleton; exact isClosed_empty
  have hd : Disjoint (B ∪ Y) O := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨s,rfl⟩
    rcases h with h|h
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact hx (s i) hi
    · cases y with
      | inl a => exact hxy a rfl s h
      | inr => exact (show False from h)
  obtain ⟨f,hf,h1,_⟩ := exists_continuous_zero_one_of_isClosed
    (hb.union hy) (Set.finite_range _).isClosed hd
  let a (z : Wide n × Label n) := ∏ s : Equiv.Perm (Fin n), f (code s z)
  let b : Domain n → ℝ := Sum.elim a (fun _ => 0)
  have hc : Continuous b := continuous_sum_dom.mpr
    ⟨continuous_finsetProd _ fun s _ => f.continuous.comp (code_cont s),continuous_const⟩
  have inv : ∀ u v, Glue n u v → b u = b v := by
    intro u v h
    cases h with
    | @order w v z e =>
      change a (w,z) = a (v,z)
      simp only [a,code,e.1,tag_order e]
    | @relabel w v s z e =>
      change a (w,z) = a (v,z ∘ s)
      refine (Equiv.prod_comp (Equiv.mulLeft s) (fun t => f (code t (w,z)))).symm.trans ?_
      apply Finset.prod_congr rfl
      intro t _
      change f (code (s*t) (w,z)) = f (code t (v,z ∘ s))
      simp only [code,Function.comp_def,cuts_mul,Equiv.Perm.mul_apply,e.1,tag_perm e]
    | base w z i hi =>
      change a (w,z) = 0
      apply Finset.prod_eq_zero (Finset.mem_univ (1 : Equiv.Perm (Fin n)))
      exact hf (Or.inl (Set.mem_iUnion.mpr ⟨i,hi⟩))
  refine ⟨⟨Quot.lift b inv,continuous_quot_lift _ hc⟩,?_⟩
  have one : b (.inl x) = 1 := Finset.prod_eq_one fun s _ =>
    h1 (show code s x ∈ O from ⟨s,rfl⟩)
  have zero : b y = 0 := by
    cases y with
    | inl z =>
      change a z = 0
      apply Finset.prod_eq_zero (Finset.mem_univ (1 : Equiv.Perm (Fin n)))
      exact hf (Or.inr (show code 1 z ∈ ({code 1 z} : Set (Code n)) from rfl))
    | inr => rfl
  exact show b (.inl x) ≠ b y by rw [one,zero]; exact one_ne_zero

lemma separate (x y : Domain n) (hxy : q n x ≠ q n y) (hx : q n x ≠ q n (.inr ())) :
    ∃ g : C(Quot (Glue n),ℝ), g (q n x) ≠ g (q n y) := by
  rcases x with x|⟨⟩
  case inr => exact (hx rfl).elim
  apply distinguish
  · exact fun i hi => hx (Quot.sound (Glue.base x.1 x.2 i hi))
  · rintro b rfl s he
    exact hxy (code_eq s x b he)

lemma orbit (x : Wide n × Label n) (y : Domain n)
    (hx : ∀ i, x.2 i ≠ (Spaces.sphere 1).point) (e : q n (.inl x) = q n y) :
    ∃ b, y = .inl b ∧ ∃ s, code s x = code 1 b := by
  by_contra! h
  obtain ⟨f,hf⟩ := distinguish x y hx h
  exact hf (congrArg f e)

lemma hausdorff (n : ℕ) : T2Space (Quot (Glue n)) := by
  constructor
  intro x y h
  obtain ⟨x,rfl⟩ := Quot.exists_rep x
  obtain ⟨y,rfl⟩ := Quot.exists_rep y
  have sep : ∃ g : C(Quot (Glue n),ℝ), g (q n x) ≠ g (q n y) := by
    by_cases hx : q n x = q n (.inr ())
    · obtain ⟨g,hg⟩ := separate y x (Ne.symm h) (fun hy => h (hx.trans hy.symm))
      exact ⟨g,hg.symm⟩
    · exact separate x y h hx
  obtain ⟨g,hg⟩ := sep
  obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := t2_separation hg
  exact ⟨g ⁻¹' u,g ⁻¹' v,hu.preimage g.continuous,hv.preimage g.continuous,hx,hy,
    hd.preimage g⟩

def sorted (g : chamber n) : Wide n :=
  ⟨(g,fun i => (i.val : ℝ)),by
    intro i j _ h
    change (i.val : ℝ) ≠ j.val
    exact_mod_cast (show i.val ≠ j.val from mt Fin.ext h)⟩

def chart (n : ℕ) : C(chamber n × Label n,Quot (Glue n)) :=
  ⟨fun a => q n (.inl (sorted a.1,a.2)),continuous_quot_mk.comp
    (continuous_inl.comp (((continuous_fst.prodMk continuous_const).subtype_mk _).prodMk
      continuous_snd))⟩

lemma chart_sort (w : Wide n) (z : Label n) (s : Equiv.Perm (Fin n))
    (hs : Monotone (w.val.2 ∘ s)) :
    q n (.inl (w,z)) = chart n (reindex s w.val.1,z ∘ s) := by
  let v : Wide n := ⟨(reindex s w.val.1,w.val.2 ∘ s),fun i j h ne =>
    w.property _ _ ((same_reindex _ _).mp h) (s.injective.ne ne)⟩
  refine (Quot.sound (Glue.relabel s z (show Relabel s w v from ⟨fun _ => rfl,rfl⟩))).trans ?_
  apply Quot.sound
  apply Glue.order
  refine ⟨rfl,fun i j h => ?_⟩
  change (w.val.2 ∘ s) i < (w.val.2 ∘ s) j ↔ (i.val : ℝ) < j.val
  rw [Nat.cast_lt,← Fin.lt_def]
  exact ⟨fun e => lt_of_not_ge fun he => e.not_ge (hs he),
    fun e => lt_of_le_of_ne (hs e.le) (v.property _ _ h e.ne)⟩

lemma chart_base (g : chamber n) (x : Label n) :
    chart n (g,x) = q n (.inr ()) ↔ ∃ i, x i = (Spaces.sphere 1).point := by
  constructor
  · intro e
    by_contra! h
    obtain ⟨b,hb,_⟩ := orbit (sorted g,x) (.inr ()) h e
    cases hb
  · rintro ⟨i,h⟩
    exact Quot.sound (Glue.base _ _ i h)

lemma chart_eq (g h : chamber n) (x y : Label n)
    (hx : ∀ i, x i ≠ (Spaces.sphere 1).point) :
    chart n (g,x) = chart n (h,y) ↔
      ∃ s, h = reindex s g ∧ y = x ∘ s ∧ Shuffle g s := by
  constructor
  · intro e
    obtain ⟨b,hb,s,he⟩ := orbit (sorted g,x) (.inl (sorted h,y)) hx e
    cases Sum.inl.inj hb
    rw [code_one] at he
    obtain ⟨eg,et,ex⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    have eh : h = reindex s g := Subtype.ext eg.symm
    refine ⟨s,eh,ex.symm,?_⟩
    subst h
    intro i j hs
    have t := tag_ne (sorted g) ((same_reindex s g).mp hs)
    rw [show tag (sorted g) (s i) (s j) = tag (sorted (reindex s g)) i j from
      congrFun (congrFun et i) j] at t
    have u := t.symm.trans (tag_ne (sorted (reindex s g)) hs)
    change ((s i).val : ℝ) < (s j).val ↔ (i.val : ℝ) < j.val at u
    simpa only [Nat.cast_lt,Fin.lt_def] using u
  · rintro ⟨s,rfl,rfl,hs⟩
    let v : Wide n := ⟨(reindex s g,(sorted g).val.2 ∘ s),fun i j h ne =>
      (sorted g).property _ _ ((same_reindex _ _).mp h) (s.injective.ne ne)⟩
    refine (Quot.sound (Glue.relabel s x (show Relabel s (sorted g) v from
      ⟨fun _ => rfl,rfl⟩))).trans ?_
    apply Quot.sound
    apply Glue.order
    refine ⟨rfl,fun i j h => ?_⟩
    change ((s i).val : ℝ) < (s j).val ↔ (i.val : ℝ) < j.val
    simpa only [Nat.cast_lt,Fin.lt_def] using hs i j h

lemma compact (n : ℕ) : CompactSpace (Quot (Glue (n+1))) := by
  have : CompactSpace (Spaces.sphere 1) :=
    inferInstanceAs (CompactSpace (P202.Cellular.Sphere (1+1)))
  have := chamberCompact n
  have eq : Set.univ = insert (q (n+1) (.inr ())) (Set.range (chart (n+1))) := by
    apply Set.eq_of_subset_of_subset _ (Set.subset_univ _)
    intro x _
    obtain ⟨x,rfl⟩ := Quot.exists_rep x
    rcases x with ⟨w,z⟩|⟨⟩
    · exact Or.inr ⟨_,(chart_sort w z _ (Tuple.monotone_sort _)).symm⟩
    · exact Or.inl rfl
  exact ⟨eq.symm ▸ (isCompact_range (chart (n+1)).continuous).insert (q (n+1) (.inr ()))⟩

lemma chart_quotient (n : ℕ) : Topology.IsQuotientMap (chart (n+1)) := by
  have := chamberCompact n
  have := hausdorff (n+1)
  have : CompactSpace (Spaces.sphere 1) :=
    inferInstanceAs (CompactSpace (P202.Cellular.Sphere (1+1)))
  apply Topology.IsQuotientMap.of_surjective_continuous _ (chart (n+1)).continuous
  intro x
  obtain ⟨x,rfl⟩ := Quot.exists_rep x
  rcases x with ⟨w,z⟩|⟨⟩
  · exact ⟨_,(chart_sort w z _ (Tuple.monotone_sort _)).symm⟩
  · let g := clip (fun _ : Fin (n+1) => 0)
    exact ⟨(g,fun _ => (Spaces.sphere 1).point),(chart_base _ _).mpr ⟨0,rfl⟩⟩


lemma diagram (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (JamesCellDisksSpec.Diagram n (quotientSpace n)) := by
  cases n with
  | zero => omega
  | succ n =>
    exact JamesCellDisks.result (n+1) hn (quotientSpace (n+1)) (compact n) (hausdorff _)
      ⟨chart _,chart_quotient n,chart_base,chart_eq⟩

lemma quotientIso {n : ℕ} (h : IsCGWH (quotientSpace n)) (hc : IsCGWH (power n 1)) :
    Nonempty (JamesCellExactSpec.spectrum ⟨quotientSpace n,h⟩ ≅ circlePower n hc) :=
  JamesCellExact.equivalent_iso (X:=⟨quotientSpace n,h⟩) (Y:=⟨power n 1,hc⟩)
    ⟨pull _,push _,push_pull _,pull_push _⟩

end Chambers


namespace Cellular
open Incidence
open JamesCellDisksSpec (Diagram Split)
open JamesCellExactSpec (A P X v u rim ball layer spectrum stable)

variable {n : ℕ} {Q : BasedSpace.{0}}

/-- In each positive dimension the degree is computed using exactly the
sphere isomorphisms used by the stable attaching and projection maps. -/
lemma entry (hn : 2 ≤ n) (G : Diagram n Q) (k : ℕ)
    (α : spectrum (rim G (k+1)) ≅ D ((k+1 : ℕ) : ℤ))
    (β : spectrum (ball G k) ≅ D ((k+1 : ℕ) : ℤ))
    (i : Index n (k+1)) (j : Index n (k+2)) :
    ∃ z : ℤ, (∀ b, Split (word j) (word i) b → z.natAbs = b) ∧
      (z ≠ 0 → Split (word j) (word i) z.natAbs) ∧
      A (S := Connectivity.S) G (k+1) α j ≫ P (S := Connectivity.S) G k β i = z • 𝟙 _ := by
  have hd : 2 ≤ k+1 := by
    have := i.property
    have := i.val.length_le
    omega
  obtain ⟨m,hm,hs,hz⟩ := G.incidence k i j
  obtain ⟨z,hz',he⟩ := JamesCellDegree.result (k+1) hd m _ hm
    (G.rimCG (k+1)) (G.sphereCG k) Connectivity.S rfl α β
  refine ⟨z,fun b h => hz'.trans (hs b h),?_,?_⟩
  · intro h
    rw [hz']
    apply hz
    rw [← hz']
    exact Int.natAbs_ne_zero.mpr h
  · unfold A P
    rw [Category.assoc,← Category.assoc (stable (X := rim G (k+1)) (Y := layer G (k+1)) _),
      JamesCellExact.compose (U := rim G (k+1)) (V := layer G (k+1)) (W := ball G k)]
    exact he

/-- A stable filtration with the maps in the exactness and degree
computations kept together. Its degree-zero matrix has no rows. -/
structure Filtration (n : ℕ) (T : CatSp) where
  obj : ℕ → CatSp
  inc : ∀ k, obj k ⟶ obj (k+1)
  toTotal : ∀ k, obj k ⟶ T
  start : IsZero (obj 0)
  comm : ∀ k, inc k ≫ toTotal (k+1) = toTotal k
  top : IsIso (toTotal (2*n-1))
  attach : ∀ k, Index n (k+1) → (D k ⟶ obj k)
  proj : ∀ k, Index n (k+1) → (obj (k+1) ⟶ D ((k+1 : ℕ) : ℤ))
  zero : ∀ k i, attach k i ≫ inc k = 0
  lift : ∀ k (B : CatSp) (x : B ⟶ obj (k+1)), (∀ i, x ≫ proj k i = 0) →
    ∃ y : B ⟶ obj k, y ≫ inc k = x
  M : ∀ k, Matrix (Index n k) (Index n (k+1)) ℤ
  entries : ∀ k, Incidences (M k)
  degree : ∀ k i j, attach (k+1) j ≫ proj k i = M (k+1) i j • 𝟙 _
  cycle : ∀ k (B : CatSp) (x : B ⟶ obj (k+1)) (i : Index n k),
    ∑ j, M k i j • (x ≫ proj k j) = 0

lemma noZeroIndex (hn : 2 ≤ n) (i : Index n 0) : False := by
  have := i.property
  have := i.val.length_le
  omega

lemma filtration (hn : 2 ≤ n) (G : Diagram n Q) :
    ∃ h : IsCGWH Q, CompactSpec.Cell (spectrum ⟨Q,h⟩) ∧
      Nonempty (Filtration n (spectrum ⟨Q,h⟩)) := by
  obtain ⟨h,hc,h0,hcomm,ht,α,β,hs⟩ :=
    JamesCellExact.result Connectivity.S rfl n hn Q G
  choose z hz hnz he using fun k => entry hn G k (α (k+1)) (β k)
  let M : ∀ k, Matrix (Index n k) (Index n (k+1)) ℤ
    | 0 => 0
    | k+1 => Matrix.of (z k)
  refine ⟨h,hc,⟨⟨X G,u G,v G h,h0,hcomm,ht,fun k => A G k (α k),
    fun k => P G k (β k),fun k => (hs k).1,fun k B x => ((hs k).2 B x).1,
    M,?_,he,?_⟩⟩⟩
  · rintro (_|k) i j
    · exact (noZeroIndex hn i).elim
    · exact ⟨hz k i j,hnz k i j⟩
  · rintro (_|k) B x i
    · exact (noZeroIndex hn i).elim
    · exact ((hs (k+1)).2 B x).2 (Nat.succ_pos k) (P G k (β k) i) (z k i) (he k i)

namespace Filtration
variable {T B : CatSp} (F : Filtration n T)

def coordinates (k : ℕ) (x : B ⟶ F.obj (k+1)) (j : Index n (k+1)) :=
  x ≫ F.proj k j

lemma is_cycle (k : ℕ) (x : B ⟶ F.obj (k+1)) :
    act (F.M k) (F.coordinates k x) = 0 :=
  funext (F.cycle k B x)

def boundary (k : ℕ) (y : Index n (k+2) → (B ⟶ D ((k+1 : ℕ) : ℤ))) :
    B ⟶ F.obj (k+1) :=
  ∑ j, y j ≫ F.attach (k+1) j

lemma coordinates_boundary (k : ℕ) (y : Index n (k+2) → (B ⟶ D ((k+1 : ℕ) : ℤ))) :
    F.coordinates k (F.boundary k y) = act (F.M (k+1)) y := by
  funext i
  simp only [coordinates,boundary,Preadditive.sum_comp,Category.assoc,F.degree,
    Preadditive.comp_zsmul,Category.comp_id]
  rfl

lemma chain (k : ℕ) (y : Index n (k+2) → (B ⟶ D ((k+1 : ℕ) : ℤ))) :
    act (F.M k) (act (F.M (k+1)) y) = 0 := by
  rw [← F.coordinates_boundary k y]
  exact F.is_cycle k _

lemma dies (k : ℕ) (y : Index n (k+2) → (B ⟶ D ((k+1 : ℕ) : ℤ))) :
    F.boundary k y ≫ F.toTotal (k+1) = 0 := by
  rw [← F.comm (k+1)]
  rw [← Category.assoc,boundary,Preadditive.sum_comp]
  simp [Category.assoc,F.zero]

variable {i : ℕ}

/-- Clearing a cycle uses the integral minors only below the specified
bound. Above the stem degree each target sphere group is already zero. -/
lemma clear_stage (hp : p.Prime) (hi : 0 < i) (G : Filtration (p*i) T)
    (d : ℤ) (hd : d < (↑(i*(p*2-2) : ℕ) : ℤ)) (k : ℕ)
    (x : D d ⟶ G.obj (k+1)) :
    ∃ m : ℕ, ¬ p ∣ m ∧ ∃ b : D d ⟶ G.obj (k+1), b ≫ G.toTotal (k+1) = 0 ∧
      G.coordinates k b = m • G.coordinates k x := by
  by_cases h : k+1 < i*(p*2-2)
  · obtain ⟨m,hm,y,hy⟩ := exact_low hp h (G.entries (k+1)) (G.entries k)
      (G.chain k) _ (G.is_cycle k x)
    exact ⟨m,hm,_,G.dies k y,(G.coordinates_boundary k y).trans hy⟩
  · have := Connectivity.vanishSphere.{0} ((k+1 : ℕ) : ℤ) d (by omega)
    exact ⟨1,hp.not_dvd_one,0,zero_comp,funext fun _ => Subsingleton.elim _ _⟩

theorem descend (hp : p.Prime) (hi : 0 < i) (G : Filtration (p*i) T)
    (d : ℤ) (hd : d < (↑(i*(p*2-2) : ℕ) : ℤ)) (k : ℕ) (x : D d ⟶ G.obj k) :
    ∃ m : ℕ, ¬ p ∣ m ∧ m • (x ≫ G.toTotal k) = 0 := by
  induction k with
  | zero =>
    refine ⟨1,hp.not_dvd_one,?_⟩
    rw [G.start.eq_of_tgt x 0,zero_comp,smul_zero]
  | succ k ih =>
    obtain ⟨m,hm,b,hb,he⟩ := clear_stage hp hi G d hd k x
    obtain ⟨z,hz⟩ := G.lift k _ (m • x - b) (by
      intro j
      have e : b ≫ G.proj k j = m • (x ≫ G.proj k j) := congrFun he j
      rw [Preadditive.sub_comp,Preadditive.nsmul_comp,e,sub_self])
    obtain ⟨l,hl,h⟩ := ih z
    rw [← G.comm k,← Category.assoc,hz,Preadditive.sub_comp,Preadditive.nsmul_comp,
      hb,sub_zero,← mul_smul] at h
    exact ⟨l*m,fun e => (hp.dvd_mul.mp e).elim hl hm,h⟩

theorem annihilate (hp : p.Prime) (hi : 0 < i) (G : Filtration (p*i) T)
    (d : ℤ) (hd : d < (↑(i*(p*2-2) : ℕ) : ℤ)) (x : D d ⟶ T) :
    ∃ m : ℕ, ¬ p ∣ m ∧ m • x = 0 := by
  have := G.top
  simpa using descend hp hi G d hd (2*(p*i)-1) (x ≫ inv (G.toTotal (2*(p*i)-1)))

end Filtration
end Cellular

omit a in
theorem result : JamesPositiveSpec.result := by
  intro b p hp i hi X _ h
  have hn : 2 ≤ p*i := hp.two_le.trans (Nat.le_mul_of_pos_right p hi)
  obtain ⟨G⟩ := Chambers.diagram _ hn
  obtain ⟨hQ,hfin,⟨F⟩⟩ := Cellular.filtration hn G
  obtain ⟨hc,l⟩ := h
  obtain ⟨e⟩ := Chambers.quotientIso hQ hc
  have loc := localization_iso e (Iso.refl _) l
  exact ⟨lower_of_shift _ (localization_bound hp loc
    (Cellular.Filtration.annihilate hp hi F)),finite_of_shift _ hfin loc⟩

end IndexGeometry.TOP05.JamesPositive
