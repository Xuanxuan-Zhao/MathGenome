import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BForms
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.SmoothMaps
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DoubleObstruction
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Group.TransferInstance

namespace JointTopology.Bundles.GaugeData
open SmoothManifolds Specs.Geo0702.Core.Principal
open private same_fiber from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.DoubleObstruction
noncomputable section
universe u
variable {n d : ℕ} {M G P Q : Type u}
  [TopologicalSpace M] [TopologicalSpace G] [Group G]
  [TopologicalSpace P] [TopologicalSpace Q]
  {X : Manifold n .euclidean M} {L : Manifold d .euclidean G} {H : LieStructure L}
  (B : SmoothData.SmoothPrincipalBundle X L H P)

/-- Permutation multiplication applies the right factor first. -/
def gaugeGroup : Subgroup (Equiv.Perm P) where
  carrier := {f | IsSmooth B.totalManifold B.totalManifold f ∧
    IsSmooth B.totalManifold B.totalManifold f.symm ∧
    (∀ p, B.proj (f p) = B.proj p) ∧
    ∀ p g, f (B.action.act p g) = B.action.act (f p) g}
  one_mem' := by
    have h : IsSmooth B.totalManifold B.totalManifold id :=
      manifoldContDiff_id _ _ B.totalManifold.smoothStructure.property.1
    exact ⟨h, h, fun _ => rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨hf, hi, hp, ha⟩ ⟨hg, hj, hq, hb⟩
    have a := B.totalManifold.smoothStructure.property.1.1
    exact ⟨manifoldContDiff_comp _ _ _ _ a g f hg hf,
      manifoldContDiff_comp _ _ _ _ a f.symm g.symm hi hj,
      fun p => (hp (g p)).trans (hq p),
      fun p t => (congrArg f (hb p t)).trans (ha (g p) t)⟩
  inv_mem' := by
    rintro f ⟨hf, hi, hp, ha⟩
    refine ⟨hi, hf, fun p => ?_, fun p t => ?_⟩
    · simpa using (hp (f.symm p)).symm
    · apply f.injective
      change f (f.symm _) = f (B.action.act (f.symm p) t)
      rw [ha, f.apply_symm_apply, f.apply_symm_apply]

abbrev Mark (x : M) := {p : P // B.proj p = x}

def basedGauge {x : M} (p : Mark B x) : Subgroup (gaugeGroup B) where
  carrier := {f | f.val p.val = p.val}
  one_mem' := rfl
  mul_mem' {f g} hf hg := (congrArg f.val (show g.val p.val = p.val from hg)).trans hf
  inv_mem' {f} hf := f.val.symm_apply_eq.mpr (Eq.symm hf)

def conjugation (G : Type u) [Group G] : G →* Equiv.Perm G where
  toFun g := (MulAut.conj g).toEquiv
  map_one' := by ext; simp
  map_mul' := by intros; ext; simp [mul_assoc]

abbrev AdP := AssociatedTotal B.toPrincipalBundle (conjugation G)
abbrev adProj : AdP B → M := associatedProj B.toPrincipalBundle (conjugation G)
def AdFiber (x : M) := {z : AdP B // adProj B z = x}

def adMk {x : M} (p : Mark B x) (a : G) : AdFiber B x :=
  ⟨associatedMk B.toPrincipalBundle (conjugation G) p.val a, p.property⟩

def frameEquiv {x : M} (p : Mark B x) : G ≃ AdFiber B x :=
  Equiv.ofBijective (adMk B p) <| by
    constructor
    · intro a b h
      obtain ⟨g, hg, hb⟩ := Quotient.exact (congrArg Subtype.val h)
      have he := same_fiber B.toPrincipalBundle p.val p.val rfl
      have eg : g = 1 := he.unique hg.symm (B.action.act_one _)
      change b = conjugation G g⁻¹ a at hb
      simpa [eg] using hb.symm
    · rintro ⟨z, hz⟩
      obtain ⟨⟨q, b⟩, rfl⟩ := Quotient.exists_rep z
      obtain ⟨g, hg, _⟩ := same_fiber B.toPrincipalBundle p.val q (p.property.trans hz.symm)
      refine ⟨conjugation G g b, Subtype.ext (Quotient.sound ⟨g, hg.symm, ?_⟩)⟩
      change b = conjugation G g⁻¹ (conjugation G g b)
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl

def frame (x : M) : Mark B x := Classical.choice (by
  obtain ⟨c, _, h⟩ := B.covers x
  exact ⟨⟨c.section ⟨x, h⟩, c.section_proj _⟩⟩)

instance adGroup (x : M) : Group (AdFiber B x) :=
  (frameEquiv B (frame B x)).symm.group

/-- A section is smooth when its representative on the principal bundle is smooth. -/
def SmoothAdSection := {s : ∀ x, AdFiber B x //
  IsSmooth B.totalManifold L (fun p =>
    (frameEquiv B (x := B.proj p) ⟨p, rfl⟩).symm (s (B.proj p)))}

def adMk_mulType : Prop := ∀ {x : M} (p : Mark B x) (a b : G),
  adMk B p a * adMk B p b = adMk B p (a * b)

def IsFlat (ω : FormData.Connection B) : Prop := FormData.curvature B ω = 0

variable (C : SmoothData.SmoothPrincipalBundle X L H Q)

def IsFlatIso (ω : FormData.Connection B) (η : FormData.Connection C)
    (f : SmoothData.SmoothPrincipalIso B C) : Prop :=
  IsFlat B ω ∧ IsFlat C η ∧
    FormData.vectorPullback f.toHomeomorph f.smooth_toFun η.form = ω.form

def IsMarkedFlatIso (ω : FormData.Connection B) (η : FormData.Connection C)
    {x : M} (p : Mark B x) (q : Mark C x) (f : SmoothData.SmoothPrincipalIso B C) : Prop :=
  IsFlatIso B C ω η f ∧ f.toHomeomorph p.val = q.val

end
end JointTopology.Bundles.GaugeData

namespace JointTopology.Bundles.GaugeExpected
noncomputable section
abbrev gaugeGroupType := type_of% @GaugeData.gaugeGroup
abbrev gaugeGroupValue : gaugeGroupType := @GaugeData.gaugeGroup
abbrev MarkType := type_of% @GaugeData.Mark
abbrev MarkValue : MarkType := @GaugeData.Mark
abbrev basedGaugeType := type_of% @GaugeData.basedGauge
abbrev basedGaugeValue : basedGaugeType := @GaugeData.basedGauge
abbrev conjugationType := type_of% @GaugeData.conjugation
abbrev conjugationValue : conjugationType := @GaugeData.conjugation
abbrev AdPType := type_of% @GaugeData.AdP
abbrev AdPValue : AdPType := @GaugeData.AdP
abbrev adProjType := type_of% @GaugeData.adProj
abbrev adProjValue : adProjType := @GaugeData.adProj
abbrev AdFiberType := type_of% @GaugeData.AdFiber
abbrev AdFiberValue : AdFiberType := @GaugeData.AdFiber
abbrev adMkType := type_of% @GaugeData.adMk
abbrev adMkValue : adMkType := @GaugeData.adMk
abbrev frameEquivType := type_of% @GaugeData.frameEquiv
abbrev frameEquivValue : frameEquivType := @GaugeData.frameEquiv
abbrev adGroupType := type_of% @GaugeData.adGroup
abbrev adGroupValue : adGroupType := @GaugeData.adGroup
abbrev SmoothAdSectionType := type_of% @GaugeData.SmoothAdSection
abbrev SmoothAdSectionValue : SmoothAdSectionType := @GaugeData.SmoothAdSection
abbrev IsFlatType := type_of% @GaugeData.IsFlat
abbrev IsFlatValue : IsFlatType := @GaugeData.IsFlat
abbrev IsFlatIsoType := type_of% @GaugeData.IsFlatIso
abbrev IsFlatIsoValue : IsFlatIsoType := @GaugeData.IsFlatIso
abbrev IsMarkedFlatIsoType := type_of% @GaugeData.IsMarkedFlatIso
abbrev IsMarkedFlatIsoValue : IsMarkedFlatIsoType := @GaugeData.IsMarkedFlatIso
def adMk_mulType.{u} : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {X : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothData.SmoothPrincipalBundle X L H P),
    GaugeData.adMk_mulType B
end
end JointTopology.Bundles.GaugeExpected
