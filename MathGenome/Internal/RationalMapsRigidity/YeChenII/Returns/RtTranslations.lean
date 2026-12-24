import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTranslations

noncomputable section

namespace YeChenII

@[inherit_doc RtTranslationsSpec.TwoTranslationLimits]
abbrev TwoTranslationLimits : RtTranslationsSpec.TwoTranslationLimits_type :=
  @RtTranslationsSpec.TwoTranslationLimits

@[inherit_doc RtTranslationsSpec.TranslationDirectionsIndependent]
abbrev TranslationDirectionsIndependent : RtTranslationsSpec.TranslationDirectionsIndependent_type :=
  RtTranslationsSpec.TranslationDirectionsIndependent

@[inherit_doc RtTranslationsSpec.RecordedTranslation]
abbrev RecordedTranslation : RtTranslationsSpec.RecordedTranslation_type :=
  RtTranslationsSpec.RecordedTranslation

@[inherit_doc RtTranslationsSpec.translationDet]
abbrev translationDet : RtTranslationsSpec.translationDet_type :=
  RtTranslationsSpec.translationDet

@[inherit_doc RtTranslationsSpec.ShortTranslationData]
abbrev ShortTranslationData : RtTranslationsSpec.ShortTranslationData_type :=
  @RtTranslationsSpec.ShortTranslationData

end YeChenII
