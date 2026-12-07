import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SectionDenominators
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry TensorProduct

universe u

namespace SchemeFoundations.SectionDenominators

open LineBundleSpecs Specs.SchemeFoundations.SectionDenominators
open LineBundles (restrictSection_comp restrictSection_self restrictSection_tensorSection
  restrictFrame sectionEquiv tensorIso tensorMap tensorMap_section tensorUnitRight tensorRestrictIso
  nonvanishingTrivializes nonvanishing_tensor powerIsLineBundle ampleOpenCoverQuasiSeparated
  tensorPowerAddIso tensorIsLineBundle unitIsLineBundle tensorAssociator)
open Scheme.Modules

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

variable {X : Scheme.{u}} {F L : X.Modules} {U V W : X.Opens}

open private sectionMap_top sectionOnOpen_tensor isIso_sectionMap_iff
  nonvanishing_criterion tensorSection_smul sheafifyAdj extendPresheaf extendPresheaf_fac
  tensor_frame nonvanishing_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private lemma restrict_advance (i : V ⟶ U) (t : Section L U) {m n : ℕ} (h : m ≤ n)
    (v : Section (twist F L m) U) :
    restrictSection i (advance t m n h v) =
      advance (restrictSection i t) m n h (restrictSection i v) := by
  induction h with
  | refl => simp
  | @step n h ih =>
    rw [advance_succ t h, advance_succ _ h]
    change restrictSection (M := tensor (twist F L n) L) i (multiply t (advance t m n h v)) =
      multiply (restrictSection i t) (advance (restrictSection i t) m n h (restrictSection i v))
    rw [multiply_apply, multiply_apply]
    exact (restrictSection_tensorSection i (advance t m n h v) t).trans
      (congrArg (fun y ↦ tensorSection (twist F L n) L V y (restrictSection i t)) ih)

private lemma advance_trans (t : Section L U) {m n k : ℕ} (h : m ≤ n) (j : n ≤ k)
    (v : Section (twist F L m) U) :
    advance t n k j (advance t m n h v) = advance t m k (h.trans j) v :=
  DirectedSystem.map_map' (advance t) h j v

private lemma advance_smul_section (t : Section L U) (r : Γ(X, U))
    {m n : ℕ} (h : m ≤ n) (v : Section (twist F L m) U) :
    advance (r • t) m n h v = r ^ (n - m) • advance t m n h v := by
  induction h with
  | refl => simp
  | @step n h ih =>
    rw [advance_succ _ h, advance_succ _ h, ih]
    change multiply (r • t) (r ^ (n - m) • advance t m n h v) =
      (r ^ (n + 1 - m) • multiply t (advance t m n h v) : Section (tensor (twist F L n) L) U)
    rw [multiply_apply, multiply_apply, Nat.succ_sub h, pow_succ]
    exact tensorSection_smul U (r ^ (n - m)) r (advance t m n h v) t

private lemma sectionOnOpen_bijective (M : X.Modules) (U : X.Opens) :
    Function.Bijective (sectionOnOpen (M := M) (U := U)) := by
  let i : U.ι ''ᵁ (⊤ : U.toScheme.Opens) ⟶ U := homOfLE (by simp)
  have hi : IsIso i := by
    let e : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by simp
    rw [show i = eqToHom e from Subsingleton.elim _ _]
    infer_instance
  exact (ConcreteCategory.bijective_of_isIso (M.restrictAppIso U.ι ⊤).inv).comp
    (ConcreteCategory.bijective_of_isIso (M.presheaf.map i.op))

private lemma tensorUnitRight_section (M : X.Modules) (U : X.Opens) (z : Section M U)
    (r : Γ(X, U)) :
    (tensorUnitRight M).hom.app U (tensorSection M (unit X) U z r) = r • z := by
  letI : MonoidalCategory X.PresheafOfModules :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
  let a : tensorPresheaf M (unit X) ⟶ M.val :=
    (MonoidalCategory.rightUnitor (show X.PresheafOfModules from M.val)).hom
  have h : (tensorUnitRight M).hom = extendPresheaf a :=
    (Adjunction.homEquiv_counit (sheafifyAdj X) (tensorPresheaf M (unit X)) M a).symm
  rw [h]
  exact congr($(extendPresheaf_fac a).app (op U) (z ⊗ₜ[Γ(X, U)] r))

private lemma multiply_frame (M : X.Modules) (t : Section L U) (ht : IsIso (sectionMap t)) :
    Function.Bijective (multiply (M := M) t) := by
  let e := asIso (sectionMap t)
  let a := (tensorUnitRight (M.restrict U.ι)).symm ≪≫ tensorIso (Iso.refl _) e ≪≫
    (tensorRestrictIso U.ι M L).symm
  have ha (z : Section M U) :
      a.hom.app ⊤ (sectionOnOpen z) = sectionOnOpen (multiply t z) := by
    have h₁ : (tensorUnitRight (M.restrict U.ι)).inv.app ⊤ (sectionOnOpen z) =
        tensorSection (M.restrict U.ι) (unit U.toScheme) ⊤ (sectionOnOpen z) (1 : Γ(U.toScheme, ⊤)) := by
      apply (ConcreteCategory.bijective_of_isIso
        ((tensorUnitRight (M.restrict U.ι)).hom.app ⊤)).injective
      exact congr($((tensorUnitRight (M.restrict U.ι)).inv_hom_id).app ⊤ (sectionOnOpen z)).trans
        ((tensorUnitRight_section (M.restrict U.ι) ⊤ (sectionOnOpen z) 1).trans (one_smul _ _)).symm
    change (tensorRestrictIso U.ι M L).inv.app ⊤
      ((tensorMap (𝟙 (M.restrict U.ι)) (sectionMap t)).app ⊤
        ((tensorUnitRight (M.restrict U.ι)).inv.app ⊤ (sectionOnOpen z))) = _
    rw [h₁, tensorMap_section, sectionMap_top, multiply_apply]
    exact sectionOnOpen_tensor z t
  exact ((sectionOnOpen_bijective (tensor M L) U).of_comp_iff' _).mp
    (show Function.Bijective (sectionOnOpen (M := tensor M L) ∘ multiply t) from
      (show sectionOnOpen (M := tensor M L) ∘ multiply t =
        (fun y ↦ a.hom.app ⊤ y) ∘ sectionOnOpen (M := M) from funext fun z ↦ (ha z).symm) ▸
        (ConcreteCategory.bijective_of_isIso (a.hom.app ⊤)).comp (sectionOnOpen_bijective M U))

private lemma advance_frame (t : Section L U) (ht : IsIso (sectionMap t))
    {m n : ℕ} (h : m ≤ n) :
    Function.Bijective (advance (F := F) t m n h) := by
  induction h with
  | refl =>
    simpa only [show (fun v ↦ advance (F := F) t m m le_rfl v) = id from
      funext (advance_self t m)] using Function.bijective_id
  | @step n h ih =>
    change Function.Bijective (fun v ↦ advance (F := F) t m (n + 1) (Nat.le.step h) v)
    let g : Section (twist F L m) U → Section (twist F L (n + 1)) U :=
      fun v ↦ multiply t (advance t m n h v)
    have hg : Function.Bijective g := (multiply_frame (twist F L n) t ht).comp ih
    exact (funext (advance_succ t h) : _ = g).symm ▸ hg

private lemma frame_restrict (i : V ⟶ U) (t : Section L U) (ht : IsIso (sectionMap t)) :
    IsIso (sectionMap (restrictSection i t)) := by
  apply (isIso_sectionMap_iff _).2
  intro W h
  rw [restrictSection_comp, show homOfLE h ≫ i = homOfLE (h.trans i.le) from Subsingleton.elim _ _]
  exact (isIso_sectionMap_iff t).1 ht W (h.trans i.le)

private lemma affine_denominators (hF : F.IsQuasicoherent)
    (hU : IsAffineOpen U) (r : Γ(X, U)) (eV : V = X.basicOpen r) (hVU : V ≤ U) :
    (∀ z : Section F V, ∃ (k : ℕ) (y : Section F U),
      restrictSection (homOfLE hVU) y =
        (X.presheaf.map (homOfLE hVU).op r) ^ k • z) ∧
    (∀ y : Section F U, restrictSection (homOfLE hVU) y = 0 → ∃ k : ℕ, r ^ k • y = 0) := by
  letI := hF
  let R := Γ(X, U)
  let f := hU.fromSpec
  let M := F.restrict f
  have : M.IsQuasicoherent := inferInstanceAs (((restrictFunctor f).obj F).IsQuasicoherent)
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen r
  have hTop : f ''ᵁ (⊤ : (Spec R).Opens) = U :=
    f.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  have hD : f ''ᵁ D = V := eV ▸ hU.fromSpec_image_basicOpen r
  let e (T : (Spec R).Opens) (Z : X.Opens) (h : f ''ᵁ T = Z) :
      Γ(M, T) ≅ Γ(F, Z) :=
    F.restrictAppIso f T ≪≫ F.presheaf.mapIso (eqToIso h.symm).op
  have naturality :
      M.presheaf.map D.leTop.op ≫ (e D V hD).hom =
        (e ⊤ U hTop).hom ≫ F.presheaf.map (homOfLE hVU).op := by
    simp only [M, e, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, Category.assoc,
      map_restrictAppIso_hom_assoc, ← Functor.map_comp]
    congr 2
  have scalar (T : (Spec R).Opens) (Z : X.Opens) (h : f ''ᵁ T = Z)
      (hZU : Z ≤ U) (a : R) (x : Γ(M, T)) :
      (e T Z h).hom (a • x) = (X.presheaf.map (homOfLE hZU).op a) • (e T Z h).hom x := by
    have ht : T ≤ f ⁻¹ᵁ U := le_top.trans_eq hU.fromSpec_preimage_self.symm
    have happ : f.appLE U T ht =
        (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map T.leTop.op := by
      rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
      rfl
    have h' : (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map T.leTop.op ≫
          (f.appIso T).inv ≫ X.presheaf.map (eqToHom h.symm).op =
        X.presheaf.map (homOfLE hZU).op := by
      rw [← Category.assoc (Scheme.ΓSpecIso R).inv, ← happ, Scheme.Hom.appLE_appIso_inv_assoc,
        ← Functor.map_comp]
      rfl
    change (F.presheaf.map (eqToHom h.symm).op)
      ((F.restrictAppIso f T).hom (a • x)) = _
    rw [smul_Spec_def]
    let b : Γ(Spec R, T) := (Spec R).presheaf.map T.leTop.op ((Scheme.ΓSpecIso R).inv a)
    have hs := F.smul_restrictAppIso_hom_apply f T b x
    change (F.presheaf.map (eqToHom h.symm).op) ((F.restrictAppIso f T).hom (b • x)) = _
    refine (congrArg (fun v : Γ(F, f ''ᵁ T) ↦ F.presheaf.map (eqToHom h.symm).op v) hs).trans ?_
    refine (F.val.map_smul (eqToHom h.symm).op ((f.appIso T).inv b)
      ((F.restrictAppIso f T).hom x)).trans ?_
    exact congrArg (fun c : Γ(X, Z) ↦ c • (e T Z h).hom x)
      (congrArg (fun l : R ⟶ Γ(X, Z) ↦ l a) h')
  let l : (moduleSpecΓFunctor.obj M) →ₗ[R] Γ(M, D) :=
    ((modulesSpecToSheaf.obj M).obj.map D.leTop.op).hom
  have hloc : IsLocalizedModule.Away r l :=
    (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance r
  have comm (z : Γ(M, ⊤)) :
      (e D V hD).hom (l z) = restrictSection (homOfLE hVU) ((e ⊤ U hTop).hom z) :=
    congrArg (fun φ : Γ(M, ⊤) ⟶ Γ(F, V) ↦ φ z) naturality
  constructor
  · intro z
    obtain ⟨k, y, hy⟩ := IsLocalizedModule.Away.surj l r ((e D V hD).inv z)
    refine ⟨k, (e ⊤ U hTop).hom y, ?_⟩
    have hy' := congrArg (fun x : Γ(M, D) ↦ (e D V hD).hom x) hy
    rw [scalar D V hD hVU, Iso.inv_hom_id_apply, map_pow, comm] at hy'
    exact hy'.symm
  · intro y hy
    have hy' : l ((e ⊤ U hTop).inv y) = 0 := by
      apply (ConcreteCategory.bijective_of_isIso (e D V hD).hom).injective
      rw [comm, Iso.inv_hom_id_apply, hy, map_zero]
    obtain ⟨k, hk⟩ := IsLocalizedModule.Away.exists_of_eq (r := r) (f := l)
      (hy'.trans (map_zero l).symm)
    refine ⟨k, ?_⟩
    have hk' := congrArg (fun z : Γ(M, ⊤) ↦ (e ⊤ U hTop).hom z) hk
    rw [smul_zero, map_zero, scalar ⊤ U hTop le_rfl, Iso.inv_hom_id_apply] at hk'
    have hid : X.presheaf.map (homOfLE (le_refl U)).op = 𝟙 _ := X.presheaf.map_id (op U)
    rw [hid] at hk'
    exact hk'

private abbrev res (h : V ≤ U) (v : Section F U) : Section F V :=
  restrictSection (homOfLE h) v

@[simp]
private lemma res_res (h : W ≤ V) (j : V ≤ U) (v : Section F U) :
    res h (res j v) = res (h.trans j) v := restrictSection_comp _ _ _

private lemma res_smul (h : V ≤ U) (r : Γ(X, U)) (v : Section F U) :
    res h (r • v) = X.presheaf.map (homOfLE h).op r • res h v :=
  F.map_smul _ r v

private lemma res_zero (h : V ≤ U) : res h (0 : Section F U) = 0 := map_zero (F.presheaf.map (homOfLE h).op).hom

private lemma res_sub (h : V ≤ U) (x y : Section F U) : res h (x - y) = res h x - res h y :=
  map_sub (F.presheaf.map (homOfLE h).op).hom x y

private lemma res_advance (i : V ≤ U) (t : Section L U) {m n : ℕ} (h : m ≤ n)
    (v : Section (twist F L m) U) :
    res i (advance t m n h v) = advance (res i t) m n h (res i v) :=
  restrict_advance (homOfLE i) t h v

private lemma frame_coefficient (hL : IsLineBundle L) (s : Section L ⊤)
    (q : Section L U) (hq : IsIso (sectionMap q)) :
    ∃ r : Γ(X, U), res le_top s = r • q ∧ U ⊓ nonvanishing s = X.basicOpen r := by
  obtain ⟨r, hr⟩ := ((isIso_sectionMap_iff q).1 hq U le_rfl).2 (res le_top s)
  have hc : res le_top s = r • q := by
    simpa only [restrictSection_self] using hr.symm
  refine ⟨r, hc, ?_⟩
  apply SetLike.ext
  intro x
  constructor
  · intro hx
    exact (nonvanishing_criterion hL s q hq le_top le_rfl r hr.symm x hx.1).1 hx.2
  · intro hx
    exact ⟨X.basicOpen_le r hx,
      (nonvanishing_criterion hL s q hq le_top le_rfl r hr.symm x (X.basicOpen_le r hx)).2 hx⟩

private lemma local_extend (hF : F.IsQuasicoherent) (hL : IsLineBundle L)
    (s : Section L ⊤) (hU : IsAffineOpen U) (q : Section L U) (hq : IsIso (sectionMap q))
    (v : Section F (nonvanishing s)) :
    ∃ (n : ℕ) (w : Section (twist F L n) U),
      res inf_le_left w = advance (F := F) (res le_top s) 0 n n.zero_le (res inf_le_right v) := by
  let B := U ⊓ nonvanishing s
  let j : B ≤ U := inf_le_left
  let k : B ≤ nonvanishing s := inf_le_right
  obtain ⟨r, hr, hB⟩ := frame_coefficient hL s q hq
  -- Localization is applied to the untwisted module.
  obtain ⟨n, y, hy⟩ := (affine_denominators hF hU r hB j).1 (res k v)
  refine ⟨n, advance (F := F) q 0 n n.zero_le y, ?_⟩
  have hs : res (le_top : B ≤ ⊤) s = X.presheaf.map (homOfLE j).op r • res j q :=
    (res_res j (le_top : U ≤ ⊤) s).symm.trans
      ((congrArg (res j) hr).trans (res_smul j r q))
  change res j (advance q 0 n n.zero_le y) = advance (res (le_top : B ≤ ⊤) s) 0 n n.zero_le (res k v)
  rw [res_advance j q n.zero_le y, hs, show res j y = _ from hy, LinearMap.map_smul,
    advance_smul_section, Nat.sub_zero]

private lemma local_kill (hF : F.IsQuasicoherent) (hL : IsLineBundle L)
    (s : Section L ⊤) (hU : IsAffineOpen U) (q : Section L U) (hq : IsIso (sectionMap q))
    {m : ℕ} (v : Section (twist F L m) U) (hv : res (inf_le_left : U ⊓ nonvanishing s ≤ U) v = 0) :
    ∃ (n : ℕ) (hm : m ≤ n), advance (res U.leTop.le s) m n hm v = 0 := by
  let B := U ⊓ nonvanishing s
  let j : B ≤ U := inf_le_left
  obtain ⟨r, hr, hB⟩ := frame_coefficient hL s q hq
  obtain ⟨y, rfl⟩ := (advance_frame (F := F) q hq m.zero_le).2 v
  have hqB := frame_restrict (homOfLE j) q hq
  have hy : res j y = 0 := by
    apply (advance_frame (F := F) (res j q) hqB m.zero_le).1
    rw [map_zero, ← restrict_advance (homOfLE j)]
    exact hv
  obtain ⟨k, hk⟩ := (affine_denominators hF hU r hB j).2 y hy
  have h : m ≤ m + k := Nat.le_add_right m k
  refine ⟨m + k, h, ?_⟩
  rw [hr, advance_smul_section, advance_trans, Nat.add_sub_cancel_left, ← LinearMap.map_smul,
    hk, map_zero]

private lemma finite_affine_frame_cover (hL : IsLineBundle L) (hc : IsCompact (V : Set X)) :
    ∃ (ι : Type u) (_ : Fintype ι) (A : ι → X.Opens) (q : ∀ i, Section L (A i)),
      (⨆ i, A i) = V ∧ (∀ i, IsAffineOpen (A i)) ∧ ∀ i, IsIso (sectionMap (q i)) := by
  classical
  have charts (x : V) : ∃ (A : X.Opens) (q : Section L A),
      x.val ∈ A ∧ A ≤ V ∧ IsAffineOpen A ∧ IsIso (sectionMap q) := by
    obtain ⟨T, hxT, ⟨e⟩⟩ := hL x.val
    obtain ⟨A, hA, hxA, hAT⟩ :=
      Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
        (show x.val ∈ V ⊓ T from ⟨x.property, hxT⟩)
    have hAVT : A ≤ V ⊓ T := hAT
    let d := restrictFrame (U := T) (V := A) (hAVT.trans inf_le_right) e
    let q := (sectionEquiv L A).symm d.inv
    have hq : IsIso (sectionMap q) := by
      change IsIso ((sectionEquiv L A) q)
      rw [Equiv.apply_symm_apply]
      infer_instance
    exact ⟨A, q, hxA, hAVT.trans inf_le_left, hA, hq⟩
  choose A q hxA hAV hA hq using charts
  obtain ⟨I, hI⟩ := hc.elim_finite_subcover (fun x ↦ (A x : Set X))
    (fun x ↦ (A x).isOpen) (fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxA ⟨x, hx⟩⟩)
  refine ⟨I, inferInstance, fun i ↦ A i, fun i ↦ q i, ?_, fun i ↦ hA i, fun i ↦ hq i⟩
  apply le_antisymm (iSup_le fun i : I ↦ hAV i)
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hI hx)
  obtain ⟨hiI, hxi⟩ := Set.mem_iUnion.mp hi
  exact Opens.mem_iSup.mpr ⟨⟨i, hiI⟩, hxi⟩

private lemma sections_ext {ι : Type u} (A : ι → X.Opens) (hA : (⨆ i, A i) = V)
    (x y : Section F V) (h : ∀ i, res ((le_iSup A i).trans_eq hA) x =
      res ((le_iSup A i).trans_eq hA) y) : x = y :=
  (show TopCat.Sheaf Ab X from (SheafOfModules.toSheaf X.ringCatSheaf).obj F).eq_of_locally_eq' A V
    (fun i ↦ homOfLE ((le_iSup A i).trans_eq hA)) hA.ge x y h

private lemma kill_on_compact (hF : F.IsQuasicoherent) (hL : IsLineBundle L)
    (s : Section L ⊤) (hc : IsCompact (V : Set X)) {m : ℕ}
    (v : Section (twist F L m) V) (hv : res (inf_le_left : V ⊓ nonvanishing s ≤ V) v = 0) :
    ∃ (n : ℕ) (h : m ≤ n), advance (res (le_top : V ≤ ⊤) s) m n h v = 0 := by
  classical
  obtain ⟨ι, _, A, q, hA, haff, hq⟩ := finite_affine_frame_cover hL hc
  let j (i : ι) : A i ≤ V := (le_iSup A i).trans_eq hA
  have hk i := local_kill (U := A i) hF hL s (haff i) (q i) (hq i) (res (j i) v)
    (by simpa only [res_res, res_zero] using
      congrArg (res (inf_le_inf_right (nonvanishing s) (j i))) hv)
  choose n hm hn using hk
  let N := max m (Finset.univ.sup n)
  have hN : m ≤ N := le_max_left _ _
  have hNi (i : ι) : n i ≤ N :=
    (Finset.le_sup (f := n) (Finset.mem_univ i)).trans (le_max_right _ _)
  refine ⟨N, hN, sections_ext A hA _ _ ?_⟩
  intro i
  rw [res_advance, res_res, res_zero, ← advance_trans _ (hm i) (hNi i),
    hn i, map_zero]

private lemma restrict_local_numerator {s : Section L ⊤} {v : Section F (nonvanishing s)}
    {n : ℕ} {w : Section (twist F L n) U}
    (hw : res (inf_le_left : U ⊓ nonvanishing s ≤ U) w =
      advance (res (le_top : U ⊓ nonvanishing s ≤ ⊤) s) 0 n n.zero_le (res inf_le_right v))
    (j : V ≤ U) :
    res (inf_le_left : V ⊓ nonvanishing s ≤ V) (res j w) =
      advance (res (le_top : V ⊓ nonvanishing s ≤ ⊤) s) 0 n n.zero_le (res inf_le_right v) := by
  have h := congrArg (res (inf_le_inf_right (nonvanishing s) j)) hw
  simpa only [res_res, res_advance] using h

private lemma global_extend [CompactSpace X] [QuasiSeparatedSpace X]
    (hF : F.IsQuasicoherent) (hL : IsLineBundle L) (s : Section L ⊤)
    (v : Section F (nonvanishing s)) :
    ∃ (n : ℕ) (w : Section (twist F L n) ⊤),
      res le_top w = advance (F := F) (res le_top s) 0 n n.zero_le v := by
  classical
  let D := nonvanishing s
  obtain ⟨ι, _, A, q, hA, haff, hq⟩ :=
    finite_affine_frame_cover (V := ⊤) hL (by simpa using isCompact_univ (X := X))
  let t (i : ι) := res (le_top : A i ≤ ⊤) s
  choose n w hw using fun i ↦ local_extend hF hL s (haff i) (q i) (hq i) v
  -- Move the chart numerators to a common degree.
  let N := Finset.univ.sup n
  have hN (i : ι) : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
  let y (i : ι) : Section (twist F L N) (A i) := advance (t i) (n i) N (hN i) (w i)
  have hy (i : ι) : res (inf_le_left : A i ⊓ D ≤ A i) (y i) =
      advance (res (le_top : A i ⊓ D ≤ ⊤) s) 0 N N.zero_le (res inf_le_right v) := by
    dsimp only [y, t]
    rw [res_advance, hw, res_res, advance_trans]
  let B (p : ι × ι) := A p.1 ⊓ A p.2
  let d (p : ι × ι) : Section (twist F L N) (B p) :=
    res inf_le_left (y p.1) - res inf_le_right (y p.2)
  have hd (p : ι × ι) : res (inf_le_left : B p ⊓ D ≤ B p) (d p) = 0 := by
    dsimp only [d]
    rw [res_sub, restrict_local_numerator (hy p.1) inf_le_left,
      restrict_local_numerator (hy p.2) inf_le_right, sub_self]
  have hB (p : ι × ι) : IsCompact (B p : Set X) :=
    (haff p.1).isCompact.inter_of_isOpen (haff p.2).isCompact (A p.1).isOpen (A p.2).isOpen
  -- On each compact overlap the difference vanishes after another power.
  choose k hk heq using fun p ↦ kill_on_compact hF hL s (hB p) (d p) (hd p)
  let K := max N (Finset.univ.sup k)
  have hK : N ≤ K := le_max_left _ _
  have hKi (p : ι × ι) : k p ≤ K :=
    (Finset.le_sup (f := k) (Finset.mem_univ p)).trans (le_max_right _ _)
  let z (i : ι) := advance (t i) N K hK (y i)
  have compat (i j : ι) :
      res inf_le_left (z i) = res inf_le_right (z j) := by
    have hkill : advance (res (le_top : B (i, j) ≤ ⊤) s) N K hK (d (i, j)) = 0 := by
      rw [← advance_trans _ (hk (i, j)) (hKi (i, j)), heq, map_zero]
    change res (inf_le_left : B (i, j) ≤ A i) (z i) =
      res (inf_le_right : B (i, j) ≤ A j) (z j)
    dsimp only [z, t]
    simp only [res_advance, res_res]
    rw [← sub_eq_zero, ← map_sub]
    exact hkill
  let G : TopCat.Sheaf Ab X := (SheafOfModules.toSheaf X.ringCatSheaf).obj (twist F L K)
  obtain ⟨w', hw', _⟩ := G.existsUnique_gluing' A ⊤ (fun i ↦ (A i).leTop) hA.ge z compat
  refine ⟨K, w', ?_⟩
  have hAD : (⨆ i, A i ⊓ D) = D := by rw [← iSup_inf_eq, hA]; simp
  apply sections_ext (fun i ↦ A i ⊓ D) hAD
  intro i
  have hwi : res (le_top : A i ≤ ⊤) w' = z i := hw' i
  rw [res_res, ← res_res (inf_le_left : A i ⊓ D ≤ A i) (le_top : A i ≤ ⊤), hwi]
  dsimp only [z, t]
  rw [res_advance (inf_le_left : A i ⊓ D ≤ A i) _ hK (y i)]
  rw [res_advance (inf_le_right : A i ⊓ D ≤ D) _ K.zero_le
    (show Section (twist F L 0) D from v)]
  rw [res_res, res_res, hy, advance_trans]

private def divideOnOpen (s : Section L ⊤) (n : ℕ) :
    Section (twist F L n) ⊤ →ₗ[Γ(X, ⊤)] sectionsOverGlobal F (nonvanishing s) := by
  let D := nonvanishing s
  let t : Section L D := res D.leTop.le s
  have ht := nonvanishingTrivializes X L ⊤ s D.leTop.le
  let E := LinearEquiv.ofBijective (advance (F := F) t 0 n n.zero_le) (advance_frame t ht n.zero_le)
  exact
    { toFun := fun v ↦ E.symm (res D.leTop.le v)
      map_add' := fun x y ↦ by
        change E.symm ((twist F L n).presheaf.map D.leTop.op (x + y)) =
          E.symm (res D.leTop.le x) + E.symm (res D.leTop.le y)
        rw [map_add ((twist F L n).presheaf.map D.leTop.op).hom]
        exact E.symm.map_add _ _
      map_smul' := fun r v ↦ by
        change E.symm (res D.leTop.le (r • v)) =
          X.presheaf.map D.leTop.op r • E.symm (res D.leTop.le v)
        rw [res_smul, LinearEquiv.map_smul]
        rfl }

private lemma advance_divide (s : Section L ⊤) (n : ℕ) (v : Section (twist F L n) ⊤) :
    advance (F := F) (res (nonvanishing s).leTop.le s) 0 n n.zero_le (divideOnOpen s n v) =
      res (nonvanishing s).leTop.le v := by
  let D := nonvanishing s
  let t : Section L D := res D.leTop.le s
  have ht := nonvanishingTrivializes X L ⊤ s D.leTop.le
  let E := LinearEquiv.ofBijective (advance (F := F) t 0 n n.zero_le) (advance_frame t ht n.zero_le)
  exact E.apply_symm_apply (res D.leTop.le v)

private lemma divide_advance (s : Section L ⊤) {m n : ℕ} (h : m ≤ n)
    (v : Section (twist F L m) ⊤) :
    divideOnOpen s n (advance s m n h v) = divideOnOpen s m v := by
  let t := res (nonvanishing s).leTop.le s
  have ht := nonvanishingTrivializes X L ⊤ s (nonvanishing s).leTop.le
  apply (advance_frame (F := F) t ht n.zero_le).1
  change advance t 0 n n.zero_le (divideOnOpen s n (advance s m n h v)) =
    advance t 0 n n.zero_le (divideOnOpen s m v)
  rw [advance_divide, res_advance, ← advance_trans t m.zero_le h, advance_divide]
  rfl

private def limitComparison (F : X.Modules) (s : Section L ⊤) :
    globalTwistLimit F s →ₗ[Γ(X, ⊤)] sectionsOverGlobal F (nonvanishing s) :=
  DirectLimit.Module.lift _ _ _ (advance s) (divideOnOpen s)
    (fun _ _ h v ↦ divide_advance s h v)

private lemma limitComparison_numerator (s : Section L ⊤) (n : ℕ) (v : Section (twist F L n) ⊤) :
    limitComparison F s (numerator F s n v) = divideOnOpen s n v := rfl

private lemma limitComparison_injective [CompactSpace X] (hF : F.IsQuasicoherent)
    (hL : IsLineBundle L) (s : Section L ⊤) : Function.Injective (limitComparison F s) := by
  intro x y
  refine DirectLimit.induction₂ (advance (F := F) s) ?_ x y
  intro n v w h
  change limitComparison F s (numerator F s n v) =
    limitComparison F s (numerator F s n w) at h
  rw [limitComparison_numerator, limitComparison_numerator] at h
  have hr : res (nonvanishing s).leTop.le v = res (nonvanishing s).leTop.le w :=
    (advance_divide s n v).symm.trans ((congrArg (advance (res (nonvanishing s).leTop.le s)
      0 n n.zero_le) h).trans (advance_divide s n w))
  have hz : res (inf_le_left : ⊤ ⊓ nonvanishing s ≤ (⊤ : X.Opens)) (v - w) = 0 := by
    rw [← res_res (inf_le_right : ⊤ ⊓ nonvanishing s ≤ nonvanishing s) (nonvanishing s).leTop.le,
      res_sub, hr, sub_self, res_zero]
  obtain ⟨k, hk, he⟩ := kill_on_compact hF hL s
    (by simpa using isCompact_univ (X := X)) (v - w) hz
  apply Quotient.sound
  refine ⟨k, hk, hk, ?_⟩
  have hs : res (le_top : (⊤ : X.Opens) ≤ ⊤) s = s := restrictSection_self s
  rw [hs, map_sub] at he
  exact sub_eq_zero.mp he

/-- Common denominators for sections of a quasi-coherent module. -/
theorem denominators_conditional : Denominators.{u} := by
  intro X _ _ L s F hF
  let D := nonvanishing s
  let t := res (le_top : D ≤ ⊤) s
  have ht := nonvanishingTrivializes X L.val ⊤ s (le_top : D ≤ ⊤)
  have extn := global_extend hF L.property s
  have hsurj : Function.Surjective (limitComparison F s) := by
    intro v
    obtain ⟨n, w, hw⟩ := extn v
    refine ⟨numerator F s n w, ?_⟩
    apply (advance_frame (F := F) t ht n.zero_le).1
    rw [limitComparison_numerator]
    exact (advance_divide s n w).trans hw
  let e := LinearEquiv.ofBijective (limitComparison F s)
    ⟨limitComparison_injective hF L.property s, hsurj⟩
  refine ⟨⟨e, fun n v ↦ advance_divide s n v⟩, extn, ?_⟩
  intro m n v w
  have compare (k : ℕ) (z : Section (twist F L.val k) ⊤) (a : Section F D) :
      advance t 0 k k.zero_le a = res le_top z ↔ a = divideOnOpen s k z := by
    have h := advance_divide (F := F) s k z
    change advance t 0 k k.zero_le (divideOnOpen s k z) = res le_top z at h
    rw [← h]
    exact (advance_frame (F := F) t ht k.zero_le).1.eq_iff
  constructor
  · rintro ⟨a, b, rfl, ha, hb⟩
    have h := ((compare m v a).1 ha).symm.trans ((compare n w a).1 hb)
    have h' : numerator F s m v = numerator F s n w :=
      e.injective h
    exact Quotient.exact h'
  · intro h
    have h' : numerator F s m v = numerator F s n w := Quotient.sound h
    have hd := congrArg e h'
    change divideOnOpen s m v = divideOnOpen s n w at hd
    exact ⟨divideOnOpen s m v, divideOnOpen s n w, hd, advance_divide s m v, advance_divide s n w⟩

private lemma unit_isQuasicoherent (X : Scheme.{u}) : (unit X).IsQuasicoherent := by
  let R := X.ringCatSheaf
  let M : X.Modules := unit X
  let T := SheafOfModules.free (R := R) PUnit.{u+1}
  let e : T ≅ M := coproductUniqueIso (fun _ : PUnit.{u+1} ↦ M)
  let f : T ⟶ T := 0
  have h : f ≫ e.hom = 0 := by simp [f]
  have hc : IsColimit (CokernelCofork.ofπ e.hom h) :=
    IsColimit.ofIsoColimit (CokernelCofork.IsColimit.ofId f rfl)
      (Cofork.ext e (by simp))
  exact (SheafOfModules.presentationOfIsCokernelFree f e.hom h hc).isQuasicoherent

private lemma unit_section_frame (U : X.Opens) :
    IsIso (sectionMap (M := unit X) (U := U) (1 : Γ(X, U))) := by
  apply (isIso_sectionMap_iff _).2
  intro V h
  have h1 : res h (show Section (unit X) U from (1 : Γ(X, U))) = (1 : Γ(X, V)) :=
    map_one (X.presheaf.map (homOfLE h).op).hom
  change Function.Bijective (fun r : Γ(X, V) ↦
    r • res h (show Section (unit X) U from (1 : Γ(X, U))))
  rw [h1]
  change Function.Bijective (fun r : Γ(X, V) ↦ r * 1)
  simpa only [mul_one] using
    (show Function.Bijective (fun r : Γ(X, V) ↦ r) from Function.bijective_id)

private lemma advance_one_frame (t : Section L U) (ht : IsIso (sectionMap t)) (n : ℕ) :
    IsIso (sectionMap (advance (F := unit X) t 0 n n.zero_le (1 : Γ(X, U)))) := by
  induction n with
  | zero =>
    rw [advance_self]
    exact unit_section_frame U
  | succ n ih =>
    rw [advance_succ t n.zero_le]
    exact tensor_frame ih ht

private lemma unit_twist_line (hL : IsLineBundle L) (n : ℕ) :
    IsLineBundle (twist (unit X) L n) := by
  induction n with
  | zero => exact unitIsLineBundle X
  | succ n ih => exact tensorIsLineBundle X _ _ ih hL

/-- Reassociate the successive twists as the tensor product with the shared tensor power. -/
def twistTensorPowerIso (F L : X.Modules) (n : ℕ) : twist F L n ≅ tensor F (tensorPower L n) :=
  match n with
  | 0 => (tensorUnitRight F).symm
  | n + 1 => tensorIso (twistTensorPowerIso F L n) (Iso.refl L) ≪≫
      tensorAssociator F (tensorPower L n) L

private def twistPowerIso (L : X.Modules) (r : ℕ) (n : ℕ) :
    twist (unit X) (tensorPower L r) n ≅ tensorPower L (n * r) :=
  match n with
  | 0 => eqToIso (congrArg (tensorPower L) (Nat.zero_mul r).symm)
  | n + 1 => tensorIso (twistPowerIso L r n) (Iso.refl _) ≪≫
      tensorPowerAddIso L (n * r) r ≪≫ eqToIso (congrArg (tensorPower L) (Nat.succ_mul n r).symm)

/-- A covering by affine loci of positive-degree sections implies the basis condition. -/
theorem ampleBasis_conditional : AmpleBasis.{u} := by
  intro X _ L hcover
  letI := ampleOpenCoverQuasiSeparated X L hcover
  apply Opens.isBasis_iff_nbhd.mpr
  intro V x hxV
  obtain ⟨U, ⟨hU, r, hr, s, rfl⟩, hxU⟩ := hcover x
  let U := nonvanishing s
  let P := tensorPower L.val r
  have hP : IsLineBundle P := powerIsLineBundle X L.val L.property (Int.ofNat r)
  obtain ⟨a, haV, hxa⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hxU
  obtain ⟨m, w, hw⟩ :=
    global_extend (unit_isQuasicoherent X) hP s (show Section (unit X) U from a)
  let t : Section P U := res U.leTop.le s
  have ht : IsIso (sectionMap t) := nonvanishingTrivializes X P ⊤ s U.leTop.le
  let z : Section (twist (unit X) P (m + 1)) ⊤ := multiply s w
  let q : Section (twist (unit X) P (m + 1)) U :=
    advance t 0 (m + 1) m.succ.zero_le (1 : Γ(X, U))
  have hq : IsIso (sectionMap q) := advance_one_frame t ht (m + 1)
  have hM : IsLineBundle (twist (unit X) P (m + 1)) := unit_twist_line hP _
  have hzU : nonvanishing z ≤ U := by
    change nonvanishing (tensorSection (twist (unit X) P m) P ⊤ w s) ≤ U
    exact (nonvanishing_tensor (unit_twist_line hP m) hP w s).le.trans inf_le_right
  have hza : res U.leTop.le z = a • q := by
    have hz : res U.leTop.le z =
        advance t 0 (m + 1) m.succ.zero_le (show Section (unit X) U from a) := by
      change res U.leTop.le (multiply s w) = _
      rw [multiply_apply]
      refine (restrictSection_tensorSection U.leTop w s).trans ?_
      change multiply t (res U.leTop.le w) = _
      rw [hw, advance_succ t m.zero_le]
      rfl
    refine hz.trans ?_
    change advance (F := unit X) t 0 (m + 1) m.succ.zero_le
      (show Section (unit X) U from a) =
      a • advance (F := unit X) t 0 (m + 1) m.succ.zero_le (1 : Γ(X, U))
    rw [← LinearMap.map_smul]
    exact congrArg (advance (F := unit X) t 0 (m + 1) m.succ.zero_le) (mul_one a).symm
  have hza' : res U.leTop.le z = a • res (le_refl U) q :=
    hza.trans (congrArg (fun v : Section (twist (unit X) P (m + 1)) U ↦ a • v)
      (restrictSection_self q).symm)
  have hD : nonvanishing z = X.basicOpen a := by
    apply SetLike.ext
    intro y
    have h (hy : y ∈ U) :=
      nonvanishing_criterion hM z q hq U.leTop.le le_rfl a hza' y hy
    exact ⟨fun hy ↦ (h (hzU hy)).1 hy, fun hy ↦ (h (X.basicOpen_le a hy)).2 hy⟩
  let e := twistPowerIso L.val r (m + 1)
  let z' := e.hom.app ⊤ z
  have hz' : nonvanishing z' = X.basicOpen a :=
    (nonvanishing_iso hM (powerIsLineBundle X L.val L.property
      (Int.ofNat ((m + 1) * r))) e z).trans hD
  exact ⟨X.basicOpen a, ⟨hU.basicOpen a, (m + 1) * r, Nat.mul_pos m.succ_pos hr, z', hz'⟩,
    hxa, haV⟩

end

end SchemeFoundations.SectionDenominators

universe v8_closure_a61578f8dbe6f715_u0
theorem _root_.«SchemeFoundations».«SectionDenominators».«ampleBasis» : _root_.«Specs».«SchemeFoundations».«SectionDenominators».«AmpleBasis».{v8_closure_a61578f8dbe6f715_u0} :=
  @_root_.«SchemeFoundations».«SectionDenominators».«ampleBasis_conditional».{v8_closure_a61578f8dbe6f715_u0}
theorem _root_.«SchemeFoundations».«SectionDenominators».«denominators» : _root_.«Specs».«SchemeFoundations».«SectionDenominators».«Denominators».{v8_closure_a61578f8dbe6f715_u0} :=
  @_root_.«SchemeFoundations».«SectionDenominators».«denominators_conditional».{v8_closure_a61578f8dbe6f715_u0}
