import MathGenome.GroupTheorySupplement.Topics.ALG02GroupTheory.Extensions
import MathGenome.GroupTheorySupplement.Topics.ALG02GroupTheory.Homology

namespace KTheoryFoundations.PerfectGroupUniversalCentralExtension.Spec

open CategoryTheory
open ALG02GroupTheory.Extensions ALG02GroupTheory.IntegralBar
open ALG02GroupTheory.BarProjectionKernel ALG02GroupTheory.Transgression

universe u

/-- In normalized chains, the antisymmetrized bar of a commuting pair is a cycle. -/
noncomputable def commutingBarClass {G : Type u} [Group G] {g h : G}
    (c : g * h = h * g) : homology G 2 :=
  (normalizationHomologyIso G 2 le_rfl).inv <|
    classOf (normalizedChains G) (normalizedBar 2 ![g, h] - normalizedBar 2 ![h, g])
      (by
        calc
          _ = (normalizedChains G).d 2 1 (normalizedBar 2 ![g, h]) -
              (normalizedChains G).d 2 1 (normalizedBar 2 ![h, g]) :=
            map_sub ((normalizedChains G).d 2 1).hom _ _
          _ = 0 := by
            rw [normalizedBar_d_two, normalizedBar_d_two, c]
            abel)

/-- Every perfect group admits a universal central extension. -/
def ExistsUniversal : Prop :=
  ∀ (G : Type u) [Group G] [Group.IsPerfect G],
    ∃ (N E : Type u) (_ : Group N) (_ : Group E) (S : GroupExtension N E G),
      IsUniversalCentralExtension.{u, u, u, 0} S

/-- Base maps lift uniquely between universal central extensions. -/
def LiftsBaseMaps : Prop :=
  ∀ {N E G N' E' G' : Type u} [Group N] [Group E] [Group G]
    [Group N'] [Group E'] [Group G'] {S : GroupExtension N E G}
    {T : GroupExtension N' E' G'},
    IsUniversalCentralExtension.{u, u, u, 0} S →
    IsUniversalCentralExtension.{u, u, u, 0} T →
    ∀ f : G →* G', ∃! a : E →* E', T.rightHom.comp a = f.comp S.rightHom

/-- The actual integral second homology identifies with the projection kernel.
For a morphism of extensions the kernel map is the restriction of the middle map. -/
def SignedKernelIdentification : Prop :=
  ∃ e : ∀ {N E G : Type u} [Group N] [Group E] [Group G] (S : GroupExtension N E G),
      IsUniversalCentralExtension.{u, u, u, 0} S →
      Multiplicative (homology G 2) ≃* S.rightHom.ker,
    (∀ {N E G : Type u} [Group N] [Group E] [Group G] {S : GroupExtension N E G}
      (hS : IsUniversalCentralExtension.{u, u, u, 0} S) {g h : G}
      (hc : g * h = h * g) (a b : E) (_ : S.rightHom a = g) (_ : S.rightHom b = h),
      ((e S hS (Multiplicative.ofAdd (commutingBarClass hc)) : S.rightHom.ker) : E) =
        a * b * a⁻¹ * b⁻¹) ∧
    (∀ {N E G N' E' G' : Type u} [Group N] [Group E] [Group G]
      [Group N'] [Group E'] [Group G'] {S : GroupExtension N E G}
      {T : GroupExtension N' E' G'}
      (hS : IsUniversalCentralExtension.{u, u, u, 0} S)
      (hT : IsUniversalCentralExtension.{u, u, u, 0} T)
      (f : ExtensionHom S T) (x : homology G 2),
      ((e T hT (Multiplicative.ofAdd (homologyMap f.quotient 2 x)) : T.rightHom.ker) : E') =
        f.middle ((e S hS (Multiplicative.ofAdd x) : S.rightHom.ker) : E))

end KTheoryFoundations.PerfectGroupUniversalCentralExtension.Spec
