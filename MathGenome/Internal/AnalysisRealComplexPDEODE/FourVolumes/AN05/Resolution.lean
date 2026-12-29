import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Resolution
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.LongExact
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Algebra.Homology.HomologySequenceLemmas

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05.Godement
variable {X : TopCat.{u}}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

lemma flasque {A : AbSheaf X} (h : flabby A) : TopCat.Sheaf.IsFlasque A :=
  ⟨fun {_U _V} i => (AddCommGrpCat.epi_iff_surjective _).mpr (h (leOfHom i.unop))⟩

theorem liftSections : liftSectionsType.{u} := by
  intro X S hs h U
  have := flasque h
  exact (AddCommGrpCat.epi_iff_surjective _).mp
    (TopCat.Sheaf.IsFlasque.epi_of_shortExact hs)

theorem quotientFlabby : quotientFlabbyType.{u} := by
  intro X S hs h k U V i
  have := flasque h
  have := flasque k
  exact (AddCommGrpCat.epi_iff_surjective _).mp
    ((TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hs).epi _)

namespace ExactResolution
variable (R T : ExactResolution X)
abbrev L := (Γ X).obj R.K
abbrev row (n : ℕ) := ShortComplex.mk _ _ (R.w n)

lemma cycles (n : ℕ) :
    ∃ e : (globalSections X).obj (R.Z n) ≅ R.L.cycles n,
      e.hom ≫ R.L.iCycles n = (globalSections X).map (R.i n) := by
  let F := globalSections X
  have mi : ∀ j, Mono (R.i j) := fun j => (R.short j).mono_f
  have w : R.i n ≫ R.K.d n (n+1) = 0 := by
    rw [R.d, ← Category.assoc, R.w, zero_comp]
  let S := ShortComplex.mk _ _ w
  let a : R.row n ⟶ S := ShortComplex.homMk (𝟙 _) (𝟙 _) (R.i (n+1))
    (by simp [row,S]) (by simp [row,S,R.d])
  have : Epi a.τ₁ := by change Epi (𝟙 _); infer_instance
  have : IsIso a.τ₂ := by change IsIso (𝟙 _); infer_instance
  have : Mono a.τ₃ := mi _
  have he := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mp (R.short n).exact
  have hm : Mono S.f := mi n
  have : Mono (S.map F).f := F.map_mono S.f
  let l := (he.map_of_mono_of_preservesKernel F hm (by infer_instance)).fIsKernel
  let r := R.L.cyclesIsKernel n (n+1) (by simp)
  exact ⟨l.conePointUniqueUpToIso r, l.conePointUniqueUpToIso_hom_comp r .zero⟩

def c (n : ℕ) := (R.cycles n).choose
lemma ci (n : ℕ) : (R.c n).hom ≫ R.L.iCycles n = (globalSections X).map (R.i n) :=
  (R.cycles n).choose_spec

lemma boundary (n : ℕ) :
    (globalSections X).map (R.p n) ≫ (R.c (n+1)).hom = R.L.toCycles n (n+1) := by
  apply (cancel_mono (R.L.iCycles (n+1))).mp
  rw [Category.assoc, ci, ← Functor.map_comp, ← R.d, HomologicalComplex.toCycles_i]
  rfl

def godement (A : AbSheaf X) : ExactResolution X where
  K := (complex X).obj A
  Z n := (stage (germs X) n).obj A
  i n := (germs X).app ((stage (germs X) n).obj A)
  p n := cokernel.π ((germs X).app ((stage (germs X) n).obj A))
  w _ := cokernel.condition _
  short n := ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _)
    (germsMono _) (by dsimp; infer_instance)
  d := complex_d A

end ExactResolution

theorem flabbyAcyclic : flabbyAcyclicType.{u} := by
  intro X A ha n
  let R := ExactResolution.godement A
  have hz (m : ℕ) : flabby (R.Z m) := by
    induction m with
    | zero => exact ha
    | succ m ih => exact quotientFlabby (R.row m) (R.short m) ih (flabby_C (R.Z m))
  have ep : Epi ((globalSections X).map (R.p n)) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr (liftSections (R.row n) (R.short n) (hz n) ⊤)
  have : Epi (R.L.toCycles n (n+1)) := by rw [← R.boundary]; infer_instance
  change IsZero (R.L.homology (n+1))
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (R.L.homologyπ (n+1)), Category.comp_id,
    comp_zero, ← cancel_epi (R.L.toCycles n (n+1)),
    HomologicalComplex.toCycles_comp_homologyπ, comp_zero]

namespace ExactResolution
variable {R T : ExactResolution X}

lemma c_nat (n : ℕ) (a : Map R T) :
    (globalSections X).map (a.z n) ≫ (T.c n).hom =
    (R.c n).hom ≫ HomologicalComplex.cyclesMap ((Γ X).map a.f) n := by
  apply (cancel_mono (T.L.iCycles n)).mp
  rw [Category.assoc, ci, Category.assoc, HomologicalComplex.cyclesMap_i,
    ← Category.assoc, ci, ← Functor.map_comp, ← a.left, Functor.map_comp]
  rfl

variable (R)
lemma seq (n : ℕ) : ((R.row n).map (cochains X)).ShortExact :=
  by
    have hm : Mono (R.row n).f := (R.short n).mono_f
    have he : Epi (R.row n).g := (R.short n).epi_g
    exact (longExact (R.row n) (fun x => (R.short n).map (atPoint x))).choose

def delta (n q : ℕ) : (H X q).obj (R.Z (n+1)) ⟶ (H X (q+1)).obj (R.Z n) :=
  (R.seq n).δ q (q+1) rfl

lemma delta_nat (n q : ℕ) {R T : ExactResolution X} (a : Map R T) :
    R.delta n q ≫ (H X (q+1)).map (a.z n) =
    (H X q).map (a.z (n+1)) ≫ T.delta n q := by
  let b : R.row n ⟶ T.row n := ShortComplex.homMk (a.z n) (a.f.f n) (a.z (n+1))
    (a.left n).symm (a.right n).symm
  exact HomologicalComplex.HomologySequence.δ_naturality
    ((cochains X).mapShortComplex.map b) (R.seq n) (T.seq n) q (q+1) rfl

variable (e : globalSections X ≅ H X 0)
def zeroCycle (n : ℕ) := e.symm.app (R.Z n) ≪≫ R.c n

lemma zeroCycle_nat (n : ℕ) {R T : ExactResolution X} (a : Map R T) :
    (H X 0).map (a.z n) ≫ (T.zeroCycle e n).hom =
    (R.zeroCycle e n).hom ≫ HomologicalComplex.cyclesMap ((Γ X).map a.f) n := by
  change (H X 0).map _ ≫ e.inv.app _ ≫ (T.c n).hom =
    (e.inv.app _ ≫ (R.c n).hom) ≫ _
  rw [e.inv.naturality_assoc, Category.assoc, c_nat n a]

lemma base (h : R.Good) (n : ℕ) :
    ∃ b : (H X 1).obj (R.Z n) ≅ R.L.homology (n+1),
      R.delta n 0 ≫ b.hom = (R.zeroCycle e (n+1)).hom ≫ R.L.homologyπ (n+1) := by
  have ep : Epi (R.delta n 0) := (R.seq n).epi_δ 0 1 rfl (h n 0)
  have w : (H X 0).map (R.p n) ≫ R.delta n 0 = 0 := (R.seq n).comp_δ 0 1 rfl
  let S := ShortComplex.mk _ _ w
  have : Epi S.g := ep
  have hex : S.Exact := (R.seq n).homology_exact₃ 0 1 rfl
  let φ : Arrow.mk ((H X 0).map (R.p n)) ≅ Arrow.mk (R.L.toCycles n (n+1)) :=
    Arrow.isoMk (e.symm.app (R.K.X n)) (R.zeroCycle e (n+1)) (by
      change e.inv.app _ ≫ R.L.toCycles n (n+1) =
        (H X 0).map (R.p n) ≫ e.inv.app _ ≫ (R.c (n+1)).hom
      rw [← boundary, e.inv.naturality_assoc])
  let l := hex.gIsCokernel
  let r := R.L.homologyIsCokernel n (n+1) (by simp)
  exact ⟨CokernelCofork.mapIsoOfIsColimit l r φ,
    CokernelCofork.π_mapOfIsColimit l _ φ.hom⟩

def Comparison (X : TopCat.{u}) (n q j : ℕ) : Prop :=
  ∃ b : ∀ (R : ExactResolution X) (_ : R.Good),
      (H X q).obj (R.Z n) ≅ R.L.homology j,
    ∀ (R T : ExactResolution X) (h : R.Good) (k : T.Good) (a : Map R T),
      (H X q).map (a.z n) ≫ (b T k).hom =
      (b R h).hom ≫ HomologicalComplex.homologyMap ((Γ X).map a.f) j

lemma first (X : TopCat.{u}) (n : ℕ) : Comparison X n 1 (n+1) := by
  obtain ⟨e⟩ := zeroIso X
  choose b hb using fun (R : ExactResolution X) (h : R.Good) => R.base e h n
  refine ⟨b, ?_⟩
  intro R T h k a
  have : Epi (R.delta n 0) := (R.seq n).epi_δ 0 1 rfl (h n 0)
  apply (cancel_epi (R.delta n 0)).mp
  rw [← Category.assoc, delta_nat n 0 a, Category.assoc, hb T k,
    ← Category.assoc, zeroCycle_nat e _ a, Category.assoc,
    ← Category.assoc (R.delta n 0), hb R h, Category.assoc,
    HomologicalComplex.homologyπ_naturality]

def shift (h : R.Good) (n q : ℕ) :
    (H X (q+1)).obj (R.Z (n+1)) ≅ (H X (q+2)).obj (R.Z n) :=
  (R.seq n).δIso (q+1) (q+2) rfl (h n q) (h n (q+1))

lemma step {n q j : ℕ} (b : Comparison X (n+1) (q+1) j) :
    Comparison X n (q+2) j := by
  obtain ⟨b, hb⟩ := b
  refine ⟨fun R h => (R.shift h n q).symm ≪≫ b R h, ?_⟩
  intro R T h k a
  have w : (R.shift h n q).hom ≫ (H X (q+2)).map (a.z n) =
      (H X (q+1)).map (a.z (n+1)) ≫ (T.shift k n q).hom := delta_nat n (q+1) a
  apply (cancel_epi (R.shift h n q).hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, w,
    Category.assoc _ (T.shift k n q).hom, Iso.hom_inv_id, Category.comp_id,
    Category.id_comp]
  exact hb R T h k a

lemma positive (X : TopCat.{u}) (n q : ℕ) : Comparison X n (q+1) (n+(q+1)) := by
  induction q generalizing n with
  | zero => exact first X n
  | succ q ih =>
    apply step
    rw [show n + (q+2) = n+1+(q+1) by omega]
    exact ih (n+1)

theorem resolutionRule : resolutionRuleType.{u} := by
  intro X q
  change Comparison X 0 q q
  cases q with
  | zero =>
    obtain ⟨e⟩ := zeroIso X
    refine ⟨fun R _ => R.zeroCycle e 0 ≪≫ CochainComplex.isoHomologyπ₀ R.L, ?_⟩
    intro R T h k a
    change (H X 0).map (a.z 0) ≫ (T.zeroCycle e 0).hom ≫ T.L.homologyπ 0 =
      ((R.zeroCycle e 0).hom ≫ R.L.homologyπ 0) ≫ _
    rw [← Category.assoc, zeroCycle_nat e 0 a, Category.assoc, Category.assoc,
      HomologicalComplex.homologyπ_naturality]
  | succ q => simpa only [Nat.zero_add] using positive X 0 q


section Augmentation
variable {A : AbSheaf X} (K : CochainComplex (AbSheaf X) ℕ)
  (ι : A ⟶ K.X 0) [Mono ι] (w : ι ≫ K.d 0 1 = 0)

private def Zaug (A : AbSheaf X) : ℕ → AbSheaf X
  | 0 => A
  | n+1 => (K.sc' n (n+1) (n+2)).cycles

private def iaug : ∀ n, Zaug K A n ⟶ K.X n
  | 0 => ι
  | n+1 => (K.sc' n (n+1) (n+2)).iCycles

private def paug (n : ℕ) : K.X n ⟶ Zaug K A (n+1) :=
  (K.sc' n (n+1) (n+2)).toCycles

private lemma daug (n : ℕ) : paug (A := A) K n ≫ iaug K ι (n+1) = K.d n (n+1) :=
  (K.sc' n (n+1) (n+2)).toCycles_i

include w in
private lemma iaug_d (n : ℕ) : iaug K ι n ≫ K.d n (n+1) = 0 := by
  cases n with
  | zero => exact w
  | succ n => exact (K.sc' n (n+1) (n+2)).iCycles_g

include w in
private lemma waug (n : ℕ) : iaug K ι n ≫ paug (A := A) K n = 0 := by
  have : Mono (iaug K ι (n+1)) := by
    change Mono (K.sc' n (n+1) (n+2)).iCycles
    infer_instance
  rw [← cancel_mono (iaug K ι (n+1)), Category.assoc, daug, zero_comp]
  exact iaug_d K ι w n

/-- Obtain the cycle presentation from an ordinary exact augmented complex.
Its degree-zero cycle object is definitionally the original sheaf. -/
def ofAugmented (h : (ShortComplex.mk _ _ w).Exact)
    (ex : ∀ n : ℕ, (K.sc' n (n+1) (n+2)).Exact) : ExactResolution X where
  K := K
  Z := Zaug K A
  i := iaug K ι
  p := paug (A := A) K
  w := waug K ι w
  d n := (daug K ι n).symm
  short n := by
    let S := ShortComplex.mk _ _ (waug K ι w n)
    let D := ShortComplex.mk _ _ (iaug_d K ι w n)
    have hd : D.Exact := by
      dsimp only [D]
      cases n with
      | zero => exact h
      | succ n =>
        exact ShortComplex.exact_of_f_is_kernel _ (K.sc' n (n+1) (n+2)).cyclesIsKernel
    let a : S ⟶ D := ShortComplex.homMk (𝟙 _) (𝟙 _) (iaug K ι (n+1))
      (by simp [S,D]) (by simp [S,D,daug])
    have : Epi a.τ₁ := by change Epi (𝟙 _); infer_instance
    have : IsIso a.τ₂ := by change IsIso (𝟙 _); infer_instance
    have : Mono a.τ₃ := by change Mono (K.sc' n (n+1) (n+2)).iCycles; infer_instance
    refine ShortComplex.ShortExact.mk'
      ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mpr hd) ?_ (ex n).epi_toCycles
    change Mono (iaug K ι n)
    cases n with
    | zero => exact ‹Mono ι›
    | succ n => change Mono (K.sc' n (n+1) (n+2)).iCycles; infer_instance
end Augmentation

/-- Every augmentation-compatible chain map induces the cycle maps used
in the naturality statement. -/
lemma mapOfChain {R T : ExactResolution X} (f : R.K ⟶ T.K)
    (g : R.Z 0 ⟶ T.Z 0) (hg : R.i 0 ≫ f.f 0 = g ≫ T.i 0) :
    ∃ a : Map R T, a.f = f ∧ a.z 0 = g := by
  have mi (n : ℕ) : Mono (T.i n) := (T.short n).mono_f
  have lifts (n : ℕ) : ∃ z : R.Z n ⟶ T.Z n, z ≫ T.i n = R.i n ≫ f.f n := by
    have : Mono (T.row n).f := mi n
    apply (T.short n).exact.lift'
    change (R.i n ≫ f.f n) ≫ T.p n = 0
    rw [← cancel_mono (T.i (n+1)), Category.assoc, ← T.d, zero_comp,
      Category.assoc, f.comm, R.d, ← Category.assoc, ← Category.assoc, R.w,
      zero_comp, zero_comp]
  choose z hz using lifts
  have hr (n : ℕ) : R.p n ≫ z (n+1) = f.f n ≫ T.p n := by
    rw [← cancel_mono (T.i (n+1)), Category.assoc, hz, ← Category.assoc,
      ← R.d, Category.assoc, ← T.d, f.comm]
  refine ⟨⟨f, z, fun n => (hz n).symm, hr⟩, rfl, ?_⟩
  exact (cancel_mono (T.i 0)).mp ((hz 0).trans hg)

end ExactResolution
end FourVolumes.AN05.Godement
